-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annEval_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:56.097153+00:00
-- url     : https://prove2.me/submissions/68582c21-d754-4dbd-a3a0-ff366a5bf9fb

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.AnnCore ρ0 σ0) :
    T.annEval hξ hr (b : T.Ann ρ0 σ0) = T.ptEvalB hξ (T.coreVal ρ0 σ0 b) :=
  Completion.extensionHom_coe _ _ b
end GroundTheory.PAdicHodge.TeichLift
