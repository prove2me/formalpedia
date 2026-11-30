-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.pieceWThm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:34.289234+00:00
-- url     : https://prove2.me/submissions/1a099818-d193-48b4-b212-1ddbbad5dab8

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_d8.hex_9c.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_w3Vm
import Theorems.hex_f4.hex_69.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_wInter
import Theorems.hex_8e.hex_ef.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_ofFun_Mx
import Theorems.hex_13.hex_52.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matrix_map_H1_eq_onH1
import Theorems.hex_3f.hex_79.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_w_facts
import Theorems.hex_9f.hex_a5.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_htW
import Theorems.hex_91.hex_96.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_interInv
import Theorems.hex_3d.hex_ea.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_interTwist
import Theorems.hex_d2.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_sandwich_composite_on_H1
import Theorems.hex_00.hex_e2.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_slOfInter
import Theorems.hex_0a.hex_ee.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_t3W
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatPieceW := by
  intro ℓ _ R r L En M0 h0 W U A Y' F hX hA hY1 hY2 hHT i infm infX hInf hT4
  obtain ⟨hv, hm1, hm2, hw2⟩ := w_facts R F
  have hI := wInter ℓ R r L En M0 h0 W A F hA
  have hcoc := slOfInter ℓ R.Gg R.OC R.actO r (L.sl R.actO) (UmW R L W) (A.map R.ϑ) Y' F.lnzd hI hY1
  have hMx := ofFun_Mx R.actO (UmW R L W) hcoc
  have hDT : Inter (SL.ofFun R.actO (UmW R L W)) (L.sl R.actO) (A.map R.ϑ) := by
    intro g
    rw [hMx]
    exact hI g
  have hTD := interInv ℓ R.Gg R.OC R.actO r _ _ _ Y' F.lnzd hDT hY1 hY2
  have hDTi := interTwist ℓ R.Gg R.OC R.actO r _ _ _ R.χ i hDT
  have hTDi := interTwist ℓ R.Gg R.OC R.actO r _ _ _ R.χ i hTD
  have hVm := w3Vm ℓ R r L En M0 h0 W F
  have hT3 : ∀ j : ℤ, _ := fun j => t3W ℓ R.Tt r (VmW R L W) R.z R.z' R.ϖ R.ϖ₁ R.w j F.zz F.ϖϖ hX.1 hX.2
    hVm hw2
  refine ⟨?_, hInf, hT4, hT3 i, ?_, ?_⟩
  · intro x
    show matrixMapOnH1 _ _ (A.map R.ϑ) R.p (matrixMapOnH1 _ _ Y' R.p x) = _
    rw [matrix_map_H1_eq_onH1 _ _ _ _ hDTi, matrix_map_H1_eq_onH1 _ _ _ _ hTDi]
    exact sandwich_composite_on_H1 ℓ R.Gg R.G R.OC R.actO r _ _ _ _ hDTi hTDi R.p hY2 x
  · intro x hx
    funext k
    exact F.omtf _ (congrFun hx k)
  · exact htW ℓ R.Tt r (VmW R L W) R.w U F.omtf hHT (fun u _ => (hT3 u).1) i
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
