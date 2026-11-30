-- Prove2me | solution 1 for GlobalTheory.EX.DC.HostWW.imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:32.321892+00:00
-- url     : https://prove2.me/submissions/7111908d-bcf1-43a3-a15f-1ef53ce6a51c

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX.DC
namespace HostWW
theorem _root_.solution {la : ℝ} {P P' : HostReq} (h : HostWW la P)
    (hP : ∀ C5 s R H q0, P C5 s R H q0 → P' C5 s R H q0) : HostWW la P' := by
  obtain ⟨ε0, h0, h⟩ := h
  refine ⟨ε0, h0, fun eps h1 h2 h3 => ?_⟩
  obtain ⟨CT2, C8, C5, c6, Cb, K0, a1, a2, a3, a4, h⟩ := h eps h1 h2 h3
  refine ⟨CT2, C8, C5, c6, Cb, K0, a1, a2, a3, a4, fun C a b c d => ?_⟩
  obtain ⟨c1, h⟩ := h C a b c d
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD hcD
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨x0, S, h⟩ := h ch hch
  refine ⟨x0, S, fun s b1 b2 b3 => ?_⟩
  obtain ⟨R, H, q0, u, v, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h s b1 b2 b3
  exact ⟨R, H, q0, u, v, e1, e2, e3, e4, e5, e6, e7, hP _ _ _ _ _ e8⟩
end HostWW
end GlobalTheory.EX.DC
