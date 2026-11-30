-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.d_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:50:55.741803+00:00
-- url     : https://prove2.me/submissions/1bd6de6e-79fd-48a1-b3a1-320355a373f0

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_01.hex_f8.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_zero__a3640b34ee4e
import Theorems.hex_b3.hex_63.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_comp__9ee2992a11e1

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
theorem _root_.solution {K : Cx R} {n : ℤ} {A : Scheme.{0}} (x : Sec (K.X (n - 1)) A) :
    Sec.map (K.d (n - 1) (n - 1 + 1)) x = 0 ↔ Sec.map (K.d (n - 1) n) x = 0 := by
  have e : n - 1 + 1 = n := by ring
  constructor
  · intro h0; rw [← K.d_comp_XIsoOfEq_hom e, map_comp', h0, map_zero']
  · intro h0; rw [← K.d_comp_XIsoOfEq_inv e, map_comp', h0, map_zero']
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
