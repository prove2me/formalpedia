-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.bd_of_BN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:40.842195+00:00
-- url     : https://prove2.me/submissions/6df87459-a931-4231-86b8-a1ac8dff4787

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
import Theorems.hex_b1.hex_92.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_mem_BdG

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
theorem _root_.solution {K : Cx R} {X : Scheme.{0}} {U : X.Opens} {n : ℤ} {W : X.Opens} {a : Sec (K.X n) W.toScheme}
    (ha : a ∈ BN K U n W) : Bd K (W.ι ⁻¹ᵁ U) n a :=
  (mem_BdG a).1 ((AddSubgroup.closure_le _).2 (fun b hb => (mem_BdG b).2 hb) ha)
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
