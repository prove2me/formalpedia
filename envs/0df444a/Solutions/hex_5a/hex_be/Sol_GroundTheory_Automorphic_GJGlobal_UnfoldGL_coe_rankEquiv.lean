-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.coe_rankEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:36:56.409018+00:00
-- url     : https://prove2.me/submissions/61f76cb7-230f-405b-adc8-40126a782311

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {k : ℕ} (hk : k ≤ n) (g : normOneGL K n) (x : reps k g × R (K := K) (n := n) k) :
    ((rankEquiv hk g x : {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = n - k}) : Matrix (Fin n) (Fin n) K) =
      (x.2 : Matrix (Fin n) (Fin n) K) * ((x.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
  rfl
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
