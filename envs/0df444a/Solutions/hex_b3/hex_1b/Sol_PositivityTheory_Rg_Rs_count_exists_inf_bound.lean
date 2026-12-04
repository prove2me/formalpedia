-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.count.exists_inf_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:51.667645+00:00
-- url     : https://prove2.me/submissions/db78308d-ffb5-4af4-842e-a049f0e59990

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Theorems.hex_b1.hex_6e.Thm_PositivityTheory_Rg_Rs_count_norm_entry_le
import Theorems.hex_61.hex_ae.Thm_PositivityTheory_Rg_Rs_count_infAt_unip_eq_zero
import Theorems.hex_ac.hex_ff.Thm_PositivityTheory_Rg_Rs_count_infAt_unip_inv_eq_zero
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_e2.hex_4a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_infAt_entry_le
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dd.hex_31.Thm_GroundTheory_Global_norm_algebraMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.count
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.count
theorem _root_.solution (r : ℕ) {D : Set (UPos n r → 𝔸[K])} {Q : Set (AdelicGLn.AdelicGL K n)}
    (hD : IsCompact D) (hQ : IsCompact Q) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ t : ℝ, 0 ≤ t → ∀ X ∈ D, ∀ Y ∈ D, ∀ q ∈ Q, ∀ γ : GL (Fin n) K,
      AdelicGLn.diagonal K n γ = unipGL X * An.aR K n r t * q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹ →
      ∀ i j, ∀ w : InfinitePlace K, w ((γ : Matrix (Fin n) (Fin n) K) i j) ≤
        β * (if (i : ℕ) < r ∧ r ≤ (j : ℕ) then Real.exp t else 1) := by
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := exists_norm_infAt_entry_le (hD.image (continuous_unipGL (K := K) (n := n) (r := r)))
  obtain ⟨β₂, hβ₂0, hβ₂⟩ := exists_norm_infAt_entry_le hQ
  obtain ⟨β₃, hβ₃0, hβ₃⟩ :=
    exists_norm_infAt_entry_le (hD.image ((continuous_unipGL (K := K) (n := n) (r := r)).inv))
  refine ⟨(n : ℝ) ^ 2 * (β₁ * β₂ * β₃), by positivity, ?_⟩
  intro t ht X hX Y hY q hq γ hγ i j w
  have e1 : w ((γ : Matrix (Fin n) (Fin n) K) i j) =
      ‖(infAt w (unipGL X * An.aR K n r t * q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹) :
        Matrix (Fin n) (Fin n) w.Completion) i j‖ := by
    rw [infAt_apply, ← hγ, AdelicGLn.diagonal_apply, ← GroundTheory.Global.norm_algebraMap_apply]
    rfl
  rw [e1]
  set L : ℝ := if (i : ℕ) < r ∧ r ≤ (j : ℕ) then Real.exp t else 1 with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; split_ifs <;> positivity
  have key := norm_entry_le w (unipGL X) q (unipGL Y)⁻¹ (fun l : Fin n => if (l : ℕ) < r then t else 0)
    (L := L) i j (hβ₁ _ ⟨X, hX, rfl⟩ w) (hβ₂ q hq w) (hβ₃ _ ⟨Y, hY, rfl⟩ w) hβ₁0 hβ₂0 hβ₃0 hL0 ?_
  · refine le_trans key (le_of_eq ?_)
    ring
  · intro l m hl hm
    have hl' : l = i ∨ ((i : ℕ) < r ∧ r ≤ (l : ℕ)) := by
      by_contra h
      exact hl (infAt_unip_eq_zero w r X i l (fun h' => h (h'.elim (fun e => Or.inl e.symm) Or.inr)))
    have hm' : m = j ∨ ((m : ℕ) < r ∧ r ≤ (j : ℕ)) := by
      by_contra h
      exact hm (infAt_unip_inv_eq_zero w r Y m j h)
    rw [← Real.exp_sub, hLdef]
    by_cases hij : (i : ℕ) < r ∧ r ≤ (j : ℕ)
    · rw [if_pos hij]
      refine Real.exp_le_exp.2 ?_
      split_ifs <;> linarith
    · rw [if_neg hij]
      refine Real.exp_le_one_iff.2 ?_
      rcases hl' with rfl | ⟨h1, h2⟩ <;> rcases hm' with rfl | ⟨h3, h4⟩ <;> split_ifs <;>
        first | linarith | (exfalso; omega)
end PositivityTheory.Rg.Rs.count
