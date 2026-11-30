-- Prove2me | solution 1 for GlobalTheory.PointFlag.exists_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:06.944143+00:00
-- url     : https://prove2.me/submissions/64b28a5e-6879-400b-80f8-6f66363ac236

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_f3.hex_45.Thm_GlobalTheory_PointFlag_stepLe_le_stepLt
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_PointFlag_IsJump_sizeQ_eq
import Theorems.hex_6f.hex_6a.Thm_GlobalTheory_PointFlag_exists_jump_le
import Theorems.hex_21.hex_38.Thm_GlobalTheory_PointFlag_exists_jump_lt
import Theorems.hex_1b.hex_d7.Thm_GlobalTheory_PointFlag_finite_jumps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.PointFlag
theorem _root_.solution : ∃ (a : ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (τ : Fin a → ℝ),
    HasFlag I x S τ := by
  classical
  set J := (finite_jumps I x).toFinset with hJ
  let τ : Fin J.card ↪o ℝ := J.orderEmbOfFin rfl
  have hτ : ∀ i, IsJump I x (τ i) ∧ τ i < 1 / 2 := fun i =>
    (finite_jumps I x).mem_toFinset.1 (J.orderEmbOfFin_mem rfl i)
  have hsurj : ∀ s, IsJump I x s → s < 1 / 2 → ∃ i, τ i = s := by
    intro s h1 h2
    have : s ∈ Set.range τ := by
      rw [Finset.range_orderEmbOfFin]
      exact (finite_jumps I x).mem_toFinset.2 ⟨h1, h2⟩
    exact this
  let S : Fin (J.card + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E) := Fin.cons ⊥ fun i => stepLe I x (τ i)
  have hS0 : S 0 = ⊥ := rfl
  have hSs : ∀ i, S i.succ = stepLe I x (τ i) := fun i => rfl
  have hlow : ∀ (m : Fin (J.card + 1)) (u : ℝ), (∀ k : Fin J.card, k.succ ≤ m → τ k < u) →
      S m ≤ stepLt I x u := by
    intro m u h
    induction m using Fin.cases with
    | zero => exact bot_le
    | succ k => exact stepLe_le_stepLt I x (h k le_rfl)
  have hlow' : ∀ i : Fin J.card, S i.castSucc ≤ stepLt I x (τ i) := fun i =>
    hlow _ _ fun k hk => τ.strictMono (Fin.succ_le_castSucc_iff.1 hk)
  have hmono : StrictMono S := Fin.strictMono_iff_lt_succ.2 fun i => (hlow' i).trans_lt (hτ i).1.2
  have hup : ∀ (m : Fin (J.card + 1)) (u : ℝ), 0 < u → u ≤ 1 / 2 → (∀ k : Fin J.card, τ k < u → k.succ ≤ m) →
      stepLt I x u ≤ S m := by
    intro m u hu hu' h
    by_cases h0 : stepLt I x u = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨s, hs, hj, e⟩ := exists_jump_lt I x hu h0
      obtain ⟨k, rfl⟩ := hsurj s hj (hs.trans_le hu')
      rw [← e, ← hSs]
      exact hmono.monotone (h k hs)
  refine ⟨J.card, S, τ, hS0, hmono, ?_, τ.strictMono, fun i => ⟨(hτ i).1.1, (hτ i).2, hSs i, ?_⟩, ?_⟩
  · exact le_antisymm (hlow _ _ fun k _ => (hτ k).2)
      (hup _ _ (by norm_num) le_rfl fun k _ => Fin.le_last _)
  · have e : S i.castSucc = stepLt I x (τ i) :=
      le_antisymm (hlow' i) (hup _ _ (hτ i).1.1 (hτ i).2.le fun k hk =>
        Fin.succ_le_castSucc_iff.2 (τ.lt_iff_lt.1 hk))
    rw [e, hSs]
    exact (hτ i).1.sizeQ_eq I x
  · intro t ht
    by_cases h0 : stepLe I x t = ⊥
    · exact ⟨0, h0.symm⟩
    · obtain ⟨s, hs, hj, e⟩ := exists_jump_le I x h0
      obtain ⟨k, rfl⟩ := hsurj s hj (hs.trans_lt ht)
      exact ⟨k.succ, e⟩
end GlobalTheory.PointFlag
