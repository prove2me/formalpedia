-- Prove2me | solution 1 for GroundTheory.Global.finite_mulSupport_localAdelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:32.195032+00:00
-- url     : https://prove2.me/submissions/e6d9b93b-69a0-4de2-a902-4a57f6a959c6

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Theorems.hex_49.hex_17.Thm_GroundTheory_Global_localAdelicChar_eq_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (x : 𝔸[K]) :
    (Function.mulSupport fun v => localAdelicChar K v (x.2 v)).Finite :=
  (Filter.eventually_cofinite.mp x.2.2).subset fun _ hv hO =>
    hv (localAdelicChar_eq_one_of_mem (mem_localInvDifferent_of_mem hO))
end GroundTheory.Global
