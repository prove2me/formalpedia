-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.RL.trunc_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:41.353619+00:00
-- url     : https://prove2.me/submissions/2d0e123f-8791-4e4c-b8c7-f9bb6fb25133

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
import Theorems.hex_88.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_letter_phi
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.RL
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) {M X σ : ℕ} {w z : W.DD T}
    (hw : (letE c : LetA O n) • w = w) (hz : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T c 1 M X σ w z) :
    (letE (c + 1) : LetA O n) • z = z := by
  obtain ⟨cs, r, s, hser, -, rfl⟩ := hz
  have hφ : ∀ y : W.DD T, (letE c : LetA O n) • y = y →
      (letE (c + 1) : LetA O n) • ((W.φD T) ^ 1) y = ((W.φD T) ^ 1) y := by
    intro y hy
    rw [pow_one]
    exact Formalism.MainNotions.N.Pv.LocalLengthBound.letter_phi W T (c + 1) (by rw [add_sub_cancel_right]; exact hy)
  rw [smul_sub, smul_comm, hφ w hw, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_comm, hφ _ (hser.2.1 y).1.1]
end Formalism.MainNotions.N.Pv.LocalLengthBound.RL
