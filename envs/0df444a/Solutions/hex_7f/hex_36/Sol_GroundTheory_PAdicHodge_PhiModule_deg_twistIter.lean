-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.deg_twistIter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:55:46.476995+00:00
-- url     : https://prove2.me/submissions/b3b5f86f-5c7d-44e6-800b-989762b6a1e5

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_46.hex_21.Thm_GroundTheory_PAdicHodge_FrobeniusLift_unitOrdPow_eq
import Theorems.hex_89.hex_8d.Thm_GroundTheory_PAdicHodge_PhiModule_ord_twistUnit
import Theorems.hex_ad.hex_57.Thm_GroundTheory_PAdicHodge_PhiModule_deg_iterate
import Theorems.hex_7c.hex_ef.Thm_GroundTheory_PAdicHodge_PhiModule_deg_smul
import Theorems.hex_10.hex_3f.Thm_GroundTheory_PAdicHodge_PhiModule_isPhiModule_iterate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution {Φ : M →ₛₗ[F.phi] M} (hΦ : IsPhiModule Φ) (s : ℚ) :
    deg (F.unitOrdPow s.den) (twistIter F Φ s) =
      s.den * deg F.unitOrd Φ - finrank (Robba K) M * s.num := by
  rw [twistIter, deg_smul _ (isPhiModule_iterate hΦ _) (twistUnit s.num), F.unitOrdPow_eq,
    deg_iterate F.unitOrd hΦ s.den]
  change _ + _ * Robba.ord _ = _
  rw [ord_twistUnit]
  ring
end GroundTheory.PAdicHodge.PhiModule
