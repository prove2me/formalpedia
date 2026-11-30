-- Prove2me | solution 1 for P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:38.541995+00:00
-- url     : https://prove2.me/submissions/2f6c8b70-64e9-4d73-8ddd-73d0c45939d8

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.Kill
theorem _root_.solution (N : NF H r) (a b : Fin r) (ha : a.val < N.j) (hb : b.val < N.j) :
    H.B (N.F.e a.castSucc) (N.F'.e b.castSucc) =
      Formalism.MainNotions.S.Loc.ptEntryL N.w.blocks a b * ((N.sgn ⟨b, hb⟩ : ℤ) : K) := N.pair ⟨a, ha⟩ ⟨b, hb⟩
end GlobalTheory.DegCnt.Kill
