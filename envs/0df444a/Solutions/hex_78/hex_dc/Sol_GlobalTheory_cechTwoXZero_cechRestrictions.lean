-- Prove2me | solution 1 for GlobalTheory.cechTwoXZero_cechRestrictions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:57:51.983584+00:00
-- url     : https://prove2.me/submissions/0193e33c-effc-4e8c-92a1-a124f0e69d91

import Mathlib
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoCechComplexMapPresheafCubeRes
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexExactAtOfIsLocalizedModuleRes
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe t v u
noncomputable section
open GlobalTheory
variable {X Y : Scheme.{u}} {ι : Type}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] (F : X.Modules) (V : X.Opens)
  (U : Fin 2 → X.Opens)
namespace GlobalTheory
theorem _root_.solution (x : sectionsOn F V) :
    cechTwoXZero R F V U (cechRestrictions R F V U x) =
      (sectionsOn.res R F inf_le_left x, sectionsOn.res R F inf_le_left x) :=
  Prod.ext (sectionsOn.res_res R F _ (cechOpen_singleton V U 0).ge x)
    (sectionsOn.res_res R F _ (cechOpen_singleton V U 1).ge x)
end GlobalTheory
