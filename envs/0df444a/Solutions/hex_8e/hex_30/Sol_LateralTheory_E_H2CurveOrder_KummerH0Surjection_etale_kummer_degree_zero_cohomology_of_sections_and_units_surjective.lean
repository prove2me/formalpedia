-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.KummerH0Surjection.etale_kummer_degree_zero_cohomology_of_sections_and_units_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:19.759929+00:00
-- url     : https://prove2.me/submissions/b2e2695a-4522-4275-8dca-2a94dae24448

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Theorems.hex_e6.hex_87.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_post_comp
import Theorems.hex_43.hex_db.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_LeafKumBij_of
import Theorems.hex_de.hex_53.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_etale_units_degree_zero_cohomology_of_natural_iso_and_surjective
import Theorems.hex_0e.hex_bd.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_kumSC_g_kumM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
theorem _root_.solution (hS : LeafKumSecSurj) (hN : EtaleDegreeZeroCohomologyNaturallyIsoToSections) (hG : LeafGmSecSurj) :
    LateralTheory.E.H2CurveOrder.LeafKumSeqPf.KummerUnitsSurjectH0 := by
  intro hy q _ B _ hq
  obtain ⟨u, hus, hu⟩ := etale_units_degree_zero_cohomology_of_natural_iso_and_surjective hN hG hy q B
  let e := AddEquiv.ofBijective (HK.post ℤ ((chains ℤ).obj (sp B)) (kumM q) 0) (LeafKumBij_of hS hy q B hq)
  refine ⟨e.symm.toAddMonoidHom.comp u, e.symm.surjective.comp hus, ?_⟩
  intro x
  refine ⟨u x, ?_⟩
  apply e.injective
  show HK.post ℤ ((chains ℤ).obj (sp B)) (kumM q) 0 (HK.post ℤ ((chains ℤ).obj (sp B)) (kumSC q).g 0 (u x)) =
    e (e.symm (u (q • x)))
  rw [AddEquiv.apply_symm_apply, ← hu]
  have h := post_comp ℤ ((chains ℤ).obj (sp B)) (kumSC q).g (kumM q) 0 (u x)
  have h2 : HK.post ℤ ((chains ℤ).obj (sp B)) ((kumSC q).g ≫ kumM q) 0 (u x) =
      HK.post ℤ ((chains ℤ).obj (sp B)) (powGm q) 0 (u x) := by
    erw [kumSC_g_kumM]; rfl
  exact h.symm.trans h2
end LateralTheory.E.H2CurveOrder.KummerH0Surjection
