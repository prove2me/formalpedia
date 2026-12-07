-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Euler.isClosed_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:40:25.991037+00:00
-- url     : https://prove2.me/submissions/b2359e6d-e387-465b-bfb4-eb3ba165fab2

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_72.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Theorems.hex_dd.hex_bf.Thm_GlobalTheory_ThK_Dbl_Euler_t2Space_cm_host_adeles
import Theorems.hex_0e.hex_00.Thm_GlobalTheory_ThK_Dbl_Euler_isCompact_latHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl.Euler
theorem _root_.solution (hL : Y.L.IsLattice E) : IsClosed (latHat Y : Set (Fin n → AE F E)) :=
  have := t2Space_cm_host_adeles (F := F) (E := E)
  (isCompact_latHat hL).isClosed
end GlobalTheory.ThK.Dbl.Euler
