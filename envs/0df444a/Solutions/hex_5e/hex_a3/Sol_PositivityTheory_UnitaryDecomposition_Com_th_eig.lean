-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.th_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:28.52068+00:00
-- url     : https://prove2.me/submissions/f2eb9f53-3479-485e-9f4c-a7405edd76bd

import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Theorems.hex_bf.hex_c8.Thm_PositivityTheory_UnitaryDecomposition_Com_th_mul
import Theorems.hex_c4.hex_83.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_Th_pol
import Theorems.hex_bd.hex_90.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_deg_prod_lin
import Theorems.hex_54.hex_b1.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_eval_prod_lin
import Theorems.hex_02.hex_c2.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_polyVanish
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {E : Fin (N + 1) → Fin (N + 1) → Module.End ℂ V}
  {m : Fin (N + 1) → ℂ}
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hE : GlRel E) (hq : ∀ u v, qdet E u v = (∏ j, (u + m j)) • v) {Y : Fin (N + 1) → V} (i : Fin (N + 1))
    (hY : EE E Y = (N + m i) • Y) (u : ℂ) : Th E u Y = (∏ j ∈ univ.erase i, (u + m j)) • Y := by
  obtain ⟨A, hA⟩ := Th_pol E
  have hQ : (∏ j ∈ univ.erase i, ((X : ℂ[X]) + C (m j))).natDegree < N + 1 :=
    lt_of_le_of_lt (deg_prod_lin _ _) (by simp [Finset.card_erase_of_mem])
  have hdiff : ∀ u : ℂ, Th E u Y - (∏ j ∈ univ.erase i, (u + m j)) • Y =
      ∑ s ∈ range (N + 1), u ^ s • (A s Y - (∏ j ∈ univ.erase i, ((X : ℂ[X]) + C (m j))).coeff s • Y) := by
    intro u
    rw [hA, ← eval_prod_lin, Polynomial.eval_eq_sum_range' hQ, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_sub, smul_smul, mul_comm]
  have hz := polyVanish (N + 1)
    (fun s => A s Y - (∏ j ∈ univ.erase i, ((X : ℂ[X]) + C (m j))).coeff s • Y) {-m i}
    (fun u hu => by
      rw [← hdiff]
      have hne : u + m i ≠ 0 := fun h => hu (by simp [eq_neg_of_add_eq_zero_left h])
      have hs := th_mul hE hq hY u
      rw [show u - N + (N + m i) = u + m i by ring] at hs
      have h0 : (u + m i) • (Th E u Y - (∏ j ∈ univ.erase i, (u + m j)) • Y) = 0 := by
        rw [smul_sub, smul_smul, Finset.mul_prod_erase univ (fun j => u + m j) (mem_univ i), hs, sub_self]
      exact (smul_eq_zero.1 h0).resolve_left hne)
  rw [← sub_eq_zero, hdiff]
  exact Finset.sum_eq_zero fun s hs => by rw [hz s hs, smul_zero]
end PositivityTheory.UnitaryDecomposition.Com
