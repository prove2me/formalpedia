-- Prove2me | solution 1 for GlobalTheory.DegCnt.Kill.Dl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:53.71206+00:00
-- url     : https://prove2.me/submissions/2cf7e6ce-2d4b-4b0a-ac18-47ab6ad768c1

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
theorem _root_.solution (N : NF H r) (l : ℕ) (hl : l ≤ N.j) : ∃ ε : ℤˣ,
    Dl N.F N.F' l ((hl.trans N.j_le).trans (Nat.le_succ r)) = ((ε : ℤ) : K) * minor N.w.blocks l := by
  refine ⟨∏ b : Fin l, N.sgn (Fin.castLE hl b), ?_⟩
  have : (Zhat N.F N.F').submatrix (Fin.castLE ((hl.trans N.j_le).trans (Nat.le_succ r)))
      (Fin.castLE ((hl.trans N.j_le).trans (Nat.le_succ r))) =
      (Matrix.of fun a b : Fin l => Formalism.MainNotions.S.Loc.ptEntryL N.w.blocks a b) *
        Matrix.diagonal fun b : Fin l => ((N.sgn (Fin.castLE hl b) : ℤ) : K) := by
    ext a b
    rw [Matrix.mul_diagonal]
    exact N.pair (Fin.castLE hl a) (Fin.castLE hl b)
  unfold Dl minor
  rw [this, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  push_cast
  rfl
end GlobalTheory.DegCnt.Kill
