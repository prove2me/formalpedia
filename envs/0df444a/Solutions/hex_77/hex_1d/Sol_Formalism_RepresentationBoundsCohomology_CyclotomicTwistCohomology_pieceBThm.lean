-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.pieceBThm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:17:36.451557+00:00
-- url     : https://prove2.me/submissions/53075d02-1fe5-4a2b-8d1d-5a1db26514c5

import Definitions.hex_e5.hex_9d.Def_Formalism_WachLatticeTwists_SandwichH1Classes_ComparisonMatrixIntertwinesEndomorphisms
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
import Definitions.hex_ba.hex_7a.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_CyclotomicInvariantsZeroStatement
import Theorems.hex_9f.hex_a5.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_htW
import Theorems.hex_91.hex_96.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_interInv
import Theorems.hex_3d.hex_ea.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_interTwist
import Theorems.hex_13.hex_52.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matrix_map_H1_eq_onH1
import Theorems.hex_8e.hex_ef.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_ofFun_Mx
import Theorems.hex_d2.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_sandwich_composite_on_H1
import Theorems.hex_00.hex_e2.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_slOfInter
import Theorems.hex_0a.hex_ee.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_t3W
import Theorems.hex_3f.hex_79.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_w_facts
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
theorem _root_.solution : StatPieceB := by
  intro ℓ _ R r r₀ M0 h0 S Um Vm U Y Y' F hX hI hY1 hY2 hVm hHT i infm infX hInf hT4
  obtain ⟨hv, hm1, hm2, hw2⟩ := w_facts R F
  have hcoc := slOfInter ℓ R.Gg R.OC R.actO r S Um Y Y' F.lnzd hI hY1
  have hMx := ofFun_Mx R.actO Um hcoc
  have hDT : Inter (SL.ofFun R.actO Um) S Y := by
    intro g
    rw [hMx]
    exact hI g
  have hTD := interInv ℓ R.Gg R.OC R.actO r _ _ _ Y' F.lnzd hDT hY1 hY2
  have hDTi := interTwist ℓ R.Gg R.OC R.actO r _ _ _ R.χ i hDT
  have hTDi := interTwist ℓ R.Gg R.OC R.actO r _ _ _ R.χ i hTD
  have hT3 : ∀ j : ℤ, _ := fun j => t3W ℓ R.Tt r Vm R.z R.z' R.ϖ R.ϖ₁ R.w j F.zz F.ϖϖ hX.1 hX.2
    hVm hw2
  refine ⟨?_, hInf, hT4, hT3 i, ?_, ?_⟩
  · intro x
    show matrixMapOnH1 _ _ Y R.p (matrixMapOnH1 _ _ Y' R.p x) = _
    rw [matrix_map_H1_eq_onH1 _ _ _ _ hDTi, matrix_map_H1_eq_onH1 _ _ _ _ hTDi]
    exact sandwich_composite_on_H1 ℓ R.Gg R.G R.OC R.actO r _ _ _ _ hDTi hTDi R.p hY2 x
  · intro x hx
    funext k
    exact F.omtf _ (congrFun hx k)
  · exact htW ℓ R.Tt r Vm R.w U F.omtf hHT (fun u _ => (hT3 u).1) i
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
