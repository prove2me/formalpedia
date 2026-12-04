-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.lowT_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:53.583002+00:00
-- url     : https://prove2.me/submissions/003f2f36-0e6e-4895-9b7e-1b584413356e

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Theorems.hex_8a.hex_7b.Thm_GlobalTheory_LowTypeRestriction_exists_smoothVec_lowKSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
  Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowTypeRestriction
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau) :
    lowT M τ ≠ ⊥ := by
  obtain ⟨v, hv, h0, hs⟩ := exists_smoothVec_lowKSub (M.ds τ) (M.fr_unit τ) (M.fr_gram τ)
  exact (Submodule.ne_bot_iff _).2 ⟨⟨v, Submodule.subset_span hs⟩, hv, fun h => h0 (congrArg Subtype.val h)⟩
end GlobalTheory.LowTypeRestriction
