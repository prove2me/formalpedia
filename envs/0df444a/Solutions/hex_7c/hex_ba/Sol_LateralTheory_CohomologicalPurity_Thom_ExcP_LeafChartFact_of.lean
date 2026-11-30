-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.LeafChartFact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:28.707844+00:00
-- url     : https://prove2.me/submissions/bd2c7b6d-9b0b-4b4c-a4ef-f77d8f3a6bb9

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Theorems.hex_c8.hex_c6.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_wa_wb
import Theorems.hex_c0.hex_b8.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_opn_mono
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP
open Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP
theorem _root_.solution (hG : LeafGeo) (hC : LeafWCov) (hR : LeafWEqvR) (hL : LeafWEqvL) :
    LeafChartFact := by
  intro hH q _ d R _ I hI hq Φ hΦ
  have := hG.1 d R
  have hab : wa d R ≫ wb d R = Φ.right := by rw [hΦ, wa_wb]
  have hw : ((opn (off (MvPolynomial (Fin d) R) I)).hom ≫ wa d R) ≫ wb d R = Φ.left ≫ (pr d R).hom := by
    erw [Category.assoc, hab]; exact (Arrow.w Φ).symm
  let P : Arrow Spc := Arrow.mk (pullback.fst (wb d R) (pr d R).hom)
  let β : P ⟶ pr d R := Arrow.homMk (pullback.snd _ _) (wb d R) pullback.condition.symm
  let α : opn (off (MvPolynomial (Fin d) R) I) ⟶ P :=
    Arrow.homMk (pullback.lift _ _ hw) (wa d R) (pullback.lift_fst _ _ _)
  refine ⟨P, α, β, ?_, opn_mono _, (IsPullback.of_hasPullback (wb d R) (pr d R).hom).mono_fst_of_mono this,
    hL hH q d R I hI hq _ (pullback.lift_fst _ _ _), hR hH q d R hq, IsPullback.of_hasPullback _ _, hC hH q d R hq⟩
  exact hom_ext (hG.1 d R) (by rw [Arrow.comp_right]; exact hab)
end LateralTheory.CohomologicalPurity.Thom.ExcP
