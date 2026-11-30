-- Prove2me | solution 1 for GlobalTheory.DegCnt.BlockMinor.minor_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:36.428123+00:00
-- url     : https://prove2.me/submissions/6cd33e4f-fd98-43fc-9615-ff26271c30a6

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_15.hex_2a.Thm_GlobalTheory_DegCnt_BlockMinor_minor_cons
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.BlockMinor
variable {K : Type} [Field K]
namespace GlobalTheory.DegCnt.BlockMinor
theorem _root_.solution (bs : List (Kˣ × ℕ+)) : minor bs (bs.map fun b => (b.2 : ℕ)).sum ≠ 0 := by
  induction bs with
  | nil =>
    show minor ([] : List (Kˣ × ℕ+)) 0 ≠ 0
    simp [minor]
  | cons p bs ih =>
    obtain ⟨t, s⟩ := p
    obtain ⟨ε, hε⟩ := minor_cons t s bs (bs.map fun b => (b.2 : ℕ)).sum
    simp only [List.map_cons, List.sum_cons]
    rw [hε]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ t.ne_zero)) ih
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
end GlobalTheory.DegCnt.BlockMinor
