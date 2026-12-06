-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConcCount.exists_inf_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:47:37.932429+00:00
-- url     : https://prove2.me/submissions/e08936f5-a63c-49ce-92a9-65a43482a1e9

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_1f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsSiegel
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_e2.hex_4a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_infAt_entry_le
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_dd.hex_31.Thm_GroundTheory_Global_norm_algebraMap_apply
import Theorems.hex_b1.hex_6e.Thm_PositivityTheory_Rg_Rs_count_norm_entry_le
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
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Global GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConcCount
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConcCount
theorem _root_.solution {W Q : Set (AdelicGLn.AdelicGL K n)} (hW : IsCompact W) (hQ : IsCompact Q) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (x : Fin n → ℝ) (L : ℝ), 0 ≤ L → (∀ l m, Real.exp (x l) / Real.exp (x m) ≤ L) →
      ∀ b ∈ W, ∀ c ∈ Q, ∀ γ : GL (Fin n) K,
      AdelicGLn.diagonal K n γ = b * An.tor K x * c * (An.tor K x)⁻¹ * b⁻¹ →
      ∀ i j, ∀ w : InfinitePlace K, w ((γ : Matrix (Fin n) (Fin n) K) i j) ≤ β * L := by
  obtain ⟨β₁, hβ₁0, hβ₁⟩ := exists_norm_infAt_entry_le hW
  obtain ⟨β₂, hβ₂0, hβ₂⟩ := exists_norm_infAt_entry_le hQ
  obtain ⟨β₃, hβ₃0, hβ₃⟩ := exists_norm_infAt_entry_le (hW.image (continuous_inv (G := AdelicGLn.AdelicGL K n)))
  refine ⟨(n : ℝ) ^ 2 * (β₁ * β₂ * β₃), by positivity, ?_⟩
  intro x L hL0 hL b hb c hc γ hγ i j w
  have e1 : w ((γ : Matrix (Fin n) (Fin n) K) i j) =
      ‖(infAt w (b * An.tor K x * c * (An.tor K x)⁻¹ * b⁻¹) :
        Matrix (Fin n) (Fin n) w.Completion) i j‖ := by
    rw [infAt_apply, ← hγ, AdelicGLn.diagonal_apply, ← GroundTheory.Global.norm_algebraMap_apply]
    rfl
  rw [e1]
  have key := count.norm_entry_le w b c b⁻¹ x (L := L) i j (hβ₁ b hb w) (hβ₂ c hc w)
    (hβ₃ _ ⟨b, hb, rfl⟩ w) hβ₁0 hβ₂0 hβ₃0 hL0 (fun l m _ _ => hL l m)
  refine le_trans key (le_of_eq ?_)
  ring
end GlobalTheory.CompanionTheory.ConcCount
