-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:44.790158+00:00
-- url     : https://prove2.me/submissions/accf751d-d266-4194-a8df-77d91d9f4240

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_ea.hex_eb.Thm_GlobalTheory_DegCnt_MidLayer_exists_gen_one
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
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution [FiniteDimensional K V] (n : ℕ) (hn : n ≠ 0) (k : ℕ) :
    ∀ W : Submodule K V, Module.finrank K W ≤ k → ∀ M : Submodule (𝓞 K) V, M.FG → (∀ x ∈ M, x ∈ W) →
      ∃ v : Fin k → V, (∀ i, v i ∈ M) ∧
        ∀ m ∈ M, ∃ a : Fin k → 𝓞 K, ∃ m' ∈ M, m = ∑ i, a i • v i + n • m' := by
  induction k with
  | zero =>
    intro W hW M _ hMW
    refine ⟨Fin.elim0, fun i => i.elim0, fun m hm => ⟨Fin.elim0, 0, M.zero_mem, ?_⟩⟩
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)
    have hm0 : m = 0 := by
      have h := hMW m hm
      rw [hW0] at h
      exact (Submodule.mem_bot K).1 h
    simp [hm0]
  | succ k ih =>
    intro W hW M hM hMW
    by_cases hM0 : ∀ m ∈ M, m = 0
    · refine ⟨0, fun i => by simp [M.zero_mem], fun m hm => ⟨0, 0, M.zero_mem, by simp [hM0 m hm]⟩⟩
    push Not at hM0
    obtain ⟨w, hwM, hw0⟩ := hM0
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ w ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 ((Module.forall_dual_apply_eq_zero_iff K w).1 h)
    let φ' : V →ₗ[𝓞 K] K := φ.restrictScalars (𝓞 K)
    obtain ⟨x0, hx0, hgen⟩ := exists_gen_one n hn (M.map φ') (hM.map φ')
    obtain ⟨m0, hm0, rfl⟩ := Submodule.mem_map.1 hx0
    have hW' : Module.finrank K ↥(W ⊓ LinearMap.ker φ) ≤ k := by
      have hlt : W ⊓ LinearMap.ker φ < W := by
        refine lt_of_le_of_ne inf_le_left (fun h => hφ ?_)
        have hw : w ∈ W ⊓ LinearMap.ker φ := by
          rw [h]
          exact hMW w hwM
        exact LinearMap.mem_ker.1 hw.2
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hM' : (M ⊓ LinearMap.ker φ').FG := by
      have := isNoetherian_of_fg_of_noetherian M hM
      exact Submodule.FG.of_le_of_isNoetherian inf_le_left
    obtain ⟨v', hv'M, hv'⟩ := ih (W ⊓ LinearMap.ker φ) hW' (M ⊓ LinearMap.ker φ') hM'
      (fun x hx => ⟨hMW x hx.1, hx.2⟩)
    refine ⟨Fin.cons m0 v', fun i => ?_, fun m hm => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hm0
      · simpa using (hv'M j).1
    · obtain ⟨a0, t', ht', he⟩ := hgen (φ' m) (Submodule.mem_map_of_mem hm)
      obtain ⟨m1, hm1, rfl⟩ := Submodule.mem_map.1 ht'
      have hr : m - a0 • m0 - n • m1 ∈ M ⊓ LinearMap.ker φ' := by
        refine ⟨M.sub_mem (M.sub_mem hm (M.smul_mem a0 hm0)) (nsmul_mem hm1 n), ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_smul, map_nsmul, he]
        abel
      obtain ⟨a', m'', hm'', he'⟩ := hv' _ hr
      refine ⟨Fin.cons a0 a', m1 + m'', M.add_mem hm1 hm''.1, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [sub_sub, sub_eq_iff_eq_add] at he'
      rw [he', smul_add]
      abel
end GlobalTheory.DegCnt.MidLayer
