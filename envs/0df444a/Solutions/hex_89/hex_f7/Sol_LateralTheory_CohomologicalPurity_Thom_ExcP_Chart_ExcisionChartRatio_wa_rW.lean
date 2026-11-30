-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.wa_rW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:49.139856+00:00
-- url     : https://prove2.me/submissions/597e7d06-7835-469c-aec8-546d1baaed12

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_ec.hex_60.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ofS_comp_spec
import Theorems.hex_0e.hex_81.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ratio_wvec1
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution : wa d R ≫ rW d R = 𝟙 _ := by
  ext n U f
  revert f; intro (f : U.unop ⟶ Spec (CommRingCat.of (AP d R)))
  change toS (rhom ((cW (((wa d R).app n).app U f)).obj 0) (ofS (sW (((wa d R).app n).app U f)))) = f
  have hc : cW (((wa d R).app n).app U f) = ((Wpt (wvec1 (MvPolynomial.X : Fin d → AP d R))).app n).app U f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (prod.lift_fst (Wpt (wvec1 (MvPolynomial.X : Fin d → AP d R))) (spMap (MvPolynomial.C : R →+* AP d R))) n) U) f
  have hs : sW (((wa d R).app n).app U f) = f ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* AP d R)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (prod.lift_snd (Wpt (wvec1 (MvPolynomial.X : Fin d → AP d R))) (spMap (MvPolynomial.C : R →+* AP d R))) n) U) f
  have hv : (cW (((wa d R).app n).app U f)).obj 0 =
      (WVec.map d (f : U.unop ⟶ Spec (CommRingCat.of (AP d R)))).obj (wvec1 (MvPolynomial.X : Fin d → AP d R)) :=
    congrArg (fun c : ComposableArrows (WVec d U.unop) n.unop.len => c.obj 0) hc
  rw [hv, hs, ofS_comp_spec]
  conv_rhs => rw [← toS_ofS f]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a; simp [rhom]
  · intro k
    rw [rhom, MvPolynomial.eval₂Hom_X', ratio_map, ratio_wvec1]
    rfl
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
