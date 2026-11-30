-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.van_rs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:47:17.045477+00:00
-- url     : https://prove2.me/submissions/ae4faf1f-a7e1-4082-9bf1-696f9b0fefc3

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_9e.hex_f5.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution {G : Shv R} {X : Scheme.{0}} {U V W : X.Opens} (h : V ≤ W) (b : Sec G W.toScheme)
    (hb : Sec.res (W.ι ⁻¹ᵁ U).ι b = 0) : Sec.res (V.ι ⁻¹ᵁ U).ι (rs h b) = 0 := by
  have e : V.ι ⁻¹ᵁ U ≤ (X.homOfLE h) ⁻¹ᵁ (W.ι ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  have hc : (V.ι ⁻¹ᵁ U).ι ≫ X.homOfLE h = (X.homOfLE h).resLE (W.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ U) e ≫ (W.ι ⁻¹ᵁ U).ι :=
    (Scheme.Hom.resLE_comp_ι _ e).symm
  show Sec.res (V.ι ⁻¹ᵁ U).ι (Sec.res (X.homOfLE h) b) = 0
  rw [← res_comp, hc, res_comp, hb]
  exact map_zero _
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
