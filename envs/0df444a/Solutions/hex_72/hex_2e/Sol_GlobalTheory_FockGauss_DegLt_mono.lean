-- Prove2me | solution 1 for GlobalTheory.FockGauss.DegLt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:01:14.371471+00:00
-- url     : https://prove2.me/submissions/7c8a3854-e4b6-4038-b207-d616f2ace4dd

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {σ : Type} [DecidableEq σ] (F : Fock σ)
omit [DecidableEq σ]
namespace GlobalTheory.FockGauss
namespace DegLt
theorem _root_.solution {k k' : ℕ} {f : MvPolynomial σ ℂ} (h : DegLt k f) (hk : k ≤ k') : DegLt k' f :=
  fun α hα => h α (hk.trans hα)
end DegLt
end GlobalTheory.FockGauss
