-- Prove2me | solution 1 for GlobalTheory.Chamber.ConstEps.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:37:40.915434+00:00
-- url     : https://prove2.me/submissions/7eb1fe7f-a594-4adc-894c-4036fa658185

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZeroStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependentStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_Chamber_IsPar_wt_ne_zero
import Theorems.hex_98.hex_66.Thm_GlobalTheory_Chamber_mem_parP
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_T_parabolic_residue_sum_zero
import Theorems.hex_b0.hex_60.Thm_GlobalTheory_T_residue_sum_hyperplane_zero
import Theorems.hex_fc.hex_18.Thm_GlobalTheory_T_roots_weights_pairwise_independent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber Filter Topology
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ConstEps
variable {k : ℕ}
namespace GlobalTheory.Chamber.ConstEps
theorem _root_.solution (𝔞 : Submodule ℝ (A0 k)) (Q : Finset (SV k)) (hQ : Q ∈ parF 𝔞 ∅) :
    ∃ F : A0 k → ℂ, Continuous F ∧ ∀ x ∈ generic k, F x = ∑ P ∈ parP 𝔞 Q, eps P Q x := by
  have hc : IsGMFam 𝔞 (fun _ _ => (1 : ℂ)) := fun P _ => ⟨contDiff_const, fun _ _ _ => rfl⟩
  have hP : ∀ P ∈ parP 𝔞 Q, IsPar P := fun P hP => (mem_parP.1 hP).1
  have hmem : ∀ P : Finset (SV k), ∀ u ∈ P \ Q, u ∈ P \ P.erase u := fun P u hu => by
    simp [(Finset.mem_sdiff.1 hu).1]
  obtain ⟨F, hF, hE⟩ := GlobalTheory.T.residue_sum_hyperplane_zero (parP 𝔞 Q) (fun P => P \ Q) (fun P => rt P)
    (fun P _ => ((√(Matrix.gram ℝ fun v : ↥(P \ Q) => rt P v).det : ℝ) : ℂ) * (∏ _v ∈ P \ Q, Complex.I)⁻¹ * 1)
    (fun P h => contDiff_const)
    (fun P h u hu => (hP P h).wt_ne_zero (Finset.erase_subset u P) (hmem P u hu))
    (fun P h u hu u' hu' ne => (GlobalTheory.T.roots_weights_pairwise_independent (hP P h) subset_rfl).1 u (Finset.mem_sdiff.1 hu).1 u'
      (Finset.mem_sdiff.1 hu').1 ne)
    (fun b hb x hx _ => GlobalTheory.T.parabolic_residue_sum_zero 𝔞 _ hc Q hQ b hb x hx)
  refine ⟨F, hF.continuous, fun x hx => ?_⟩
  rw [hE x fun P h u hu => hx P (hP P h) _ (Finset.erase_subset u P) u (hmem P u hu)]
  simp only [eps, epsOf]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring
end GlobalTheory.Chamber.ConstEps
