-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.starSt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:28:04.995193+00:00
-- url     : https://prove2.me/submissions/f2320767-9cc1-4333-a9a8-9a87a45911d7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution {c : Ideal R} (h1 : StarSt K (⊤ : Ideal R)) (hc : StarSt K c) (n : ℕ) : StarSt K (c ^ n) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      obtain ⟨x', hx', ex⟩ := ih x hx
      obtain ⟨y', hy', ey⟩ := hc y hy
      exact ⟨x' * y', Ideal.mul_mem_mul hx' hy', by simp [ex, ey]⟩
    · rintro x y ⟨x', hx', ex⟩ ⟨y', hy', ey⟩
      exact ⟨x' + y', Ideal.add_mem _ hx' hy', by simp [ex, ey]⟩
end GlobalTheory.DegCnt.DualPos
