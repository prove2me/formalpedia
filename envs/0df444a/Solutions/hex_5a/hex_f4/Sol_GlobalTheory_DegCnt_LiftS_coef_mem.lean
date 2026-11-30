-- Prove2me | solution 1 for GlobalTheory.DegCnt.LiftS.coef_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:19:26.181394+00:00
-- url     : https://prove2.me/submissions/b0f6c64a-9ea8-419f-8765-19e25af2e976

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Theorems.hex_71.hex_7b.Thm_GlobalTheory_DegCnt_LiftS_ipow_mul
import Theorems.hex_9c.hex_9a.Thm_GlobalTheory_DegCnt_LiftS_mem_Pst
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
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.LiftS
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegCnt.LiftS
theorem _root_.solution (𝔫 : Ideal (𝓞 K)) (b : Fin r) (hb : N.j ≤ b.val) (γ : K)
    (h : ∀ u ∈ N.aa b, ∃ m ∈ 𝔫, (m : K) = γ * u) : γ • N.ist b ∈ 𝔫 • Pst N := by
  have h1 : (1 : K) ∈ N.aa b * ipow N.𝔡 ((r : ℤ) - b.val) := by
    rw [Submodule.mul_comm]
    unfold NF.aa
    rw [ipow_mul N.𝔡 N.𝔡_ne]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  have key : ∀ w ∈ N.aa b * ipow N.𝔡 ((r : ℤ) - b.val), (γ * w) • N.ist b ∈ 𝔫 • Pst N := by
    intro w hw
    refine Submodule.mul_induction_on hw (C := fun w => (γ * w) • N.ist b ∈ 𝔫 • Pst N) ?_ ?_
    · intro u hu v hv
      obtain ⟨m, hm, hme⟩ := h u hu
      have hv' := mem_Pst N b hb hv
      have e : (γ * (u * v)) • N.ist b = m • (v • N.ist b) := by
        rw [← algebraMap_smul K m, smul_smul, ← mul_assoc]
        congr 1
        rw [← hme]
      rw [e]
      exact Submodule.smul_mem_smul hm hv'
    · intro w1 w2 h1 h2
      rw [mul_add, add_smul]
      exact Submodule.add_mem _ h1 h2
  simpa using key 1 h1
end GlobalTheory.DegCnt.LiftS
