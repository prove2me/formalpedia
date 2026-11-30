-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_proof_2e782c352a44
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:37:41.465383+00:00
-- url     : https://prove2.me/submissions/812d9c86-5d54-42d0-89f8-ce922a3a9f67

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_e4.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0
import Theorems.hex_6c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_exists_gridPoint_bf9276db14fa
import Theorems.hex_c4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_injOn_432280fa1778
import Theorems.hex_bf.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_quarter_le_norm_d979a6541e9f
import Theorems.hex_63.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eventually_ncard_inter_lt_bf0ee8fe8ce5
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution : TorsionEquidistribution.Statement := by
  intro n hn Z c hZ hZ0 _hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  filter_upwards [eventually_ncard_inter_lt Z hZ hZ0, eventually_ge_atTop 12] with m hz hm12
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm12' : (12 : ℝ) ≤ m := by exact_mod_cast hm12
  set T := torusTorsion (k + 1) m with hT
  set i₀ : Fin (k + 1) := ⟨0, hn⟩ with hi₀
  set S := T ∩ Z with hS
  set G' := {x ∈ T \ Z | (1 / 4 : ℝ) ≤ ‖x i₀ + (c : AddCircle (1 : ℝ))‖} with hG'
  change (T \ Z).ncard ≤ 3 * G'.ncard

  have hTsub : T ⊆ gridPoint (k + 1) m ''
      (Fintype.piFinset fun _ : Fin (k + 1) => Finset.Ico (0 : ℤ) m) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := exists_gridPoint hm hx
    exact ⟨j, hj, rfl⟩
  have hTfin : T.Finite := ((Finset.finite_toSet _).image _).subset hTsub
  have hTcard : T.ncard ≤ m ^ (k + 1) := by
    refine (ncard_le_ncard hTsub ((Finset.finite_toSet _).image _)).trans ?_
    refine (ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [ncard_coe_finset, Fintype.card_piFinset]
    simp [Int.card_Ico]

  set G := {x ∈ T | (1 / 4 : ℝ) ≤ ‖x i₀ + (c : AddCircle (1 : ℝ))‖} with hG
  set a : ℤ := ⌈(m : ℝ) / 4 - m * c⌉ with ha
  set b : ℤ := ⌊3 * (m : ℝ) / 4 - m * c⌋ with hb
  have ha1 : (m : ℝ) / 4 - m * c ≤ a := Int.le_ceil _
  have ha2 : (a : ℝ) < (m : ℝ) / 4 - m * c + 1 := Int.ceil_lt_add_one _
  have hb1 : (b : ℝ) ≤ 3 * (m : ℝ) / 4 - m * c := Int.floor_le _
  have hb2 : 3 * (m : ℝ) / 4 - m * c < b + 1 := Int.lt_floor_add_one _
  set W : Fin (k + 1) → Finset ℤ := fun i => if i = i₀ then Finset.Icc a b else Finset.Ico 0 m
    with hW
  have hWwidth : ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, |u - v| < m := by
    intro i u hu v hv
    by_cases hi : i = i₀
    · simp only [hW, hi, if_true, Finset.mem_Icc] at hu hv
      have h1 : ((b - a : ℤ) : ℝ) < m := by push_cast; linarith
      have h2 : b - a < m := by exact_mod_cast h1
      rw [abs_lt]; constructor <;> omega
    · simp only [hW, hi, if_false, Finset.mem_Ico] at hu hv
      rw [abs_lt]; constructor <;> omega
  have hGsub : gridPoint (k + 1) m '' (Fintype.piFinset W) ⊆ G := by
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨gridPoint_mem hm j, ?_⟩
    have hj0 := Fintype.mem_piFinset.1 (Finset.mem_coe.1 hj) i₀
    simp only [hW, if_true, Finset.mem_Icc] at hj0
    have hlo : (a : ℝ) ≤ j i₀ := by exact_mod_cast hj0.1
    have hhi : (j i₀ : ℝ) ≤ b := by exact_mod_cast hj0.2
    have e : gridPoint (k + 1) m j i₀ + (c : AddCircle (1 : ℝ)) =
        (((j i₀ : ℝ) / m + c : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_add]; rfl
    rw [e]
    apply quarter_le_norm
    · have h1 : (1 / 4 - c) * m ≤ j i₀ := by linarith
      have := (le_div_iff₀ hm').2 h1; linarith
    · have h1 : (j i₀ : ℝ) ≤ (3 / 4 - c) * m := by linarith
      have := (div_le_iff₀ hm').2 h1; linarith
  have hGfin : G.Finite := hTfin.subset fun x hx => hx.1
  have hGcard : (b + 1 - a).toNat * m ^ k ≤ G.ncard := by
    calc (b + 1 - a).toNat * m ^ k = (Fintype.piFinset W).card := by
          have hW0 : W 0 = Finset.Icc a b := if_pos (Fin.ext (by simp [hi₀]))
          have hWs : ∀ i : Fin k, W i.succ = Finset.Ico (0 : ℤ) m := fun i =>
            if_neg (fun h => by simp [hi₀, Fin.ext_iff] at h)
          rw [Fintype.card_piFinset, Fin.prod_univ_succ, hW0]
          simp only [hWs, Int.card_Icc, Int.card_Ico, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, sub_zero, Int.toNat_natCast]
      _ = (gridPoint (k + 1) m '' (Fintype.piFinset W)).ncard := by
          rw [(gridPoint_injOn hm hWwidth).ncard_image, ncard_coe_finset]
      _ ≤ G.ncard := ncard_le_ncard hGsub hGfin

  have hSfin : S.Finite := hTfin.subset inter_subset_left
  have hG'fin : G'.Finite := hTfin.subset fun x hx => hx.1.1
  have hGG' : G.ncard ≤ G'.ncard + S.ncard := by
    refine (ncard_le_ncard_sdiff_add_ncard G S hSfin).trans (Nat.add_le_add_right ?_ _)
    refine ncard_le_ncard ?_ hG'fin
    rintro x ⟨⟨hxT, hx⟩, hxS⟩
    exact ⟨⟨hxT, fun hxZ => hxS ⟨hxT, hxZ⟩⟩, hx⟩
  have hT'card : (T \ Z).ncard ≤ T.ncard := ncard_le_ncard sdiff_subset hTfin

  have hP : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
  have hab : ((b + 1 - a : ℤ) : ℝ) ≤ (((b + 1 - a).toNat : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have h1 : ((m : ℝ) / 2 - 1) * (m : ℝ) ^ k ≤ G.ncard := by
    calc ((m : ℝ) / 2 - 1) * (m : ℝ) ^ k ≤ ((b + 1 - a : ℤ) : ℝ) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hP
      _ ≤ (((b + 1 - a).toNat : ℕ) : ℝ) * (m : ℝ) ^ k := mul_le_mul_of_nonneg_right hab hP
      _ ≤ G.ncard := by exact_mod_cast hGcard
  have h2 : 0 ≤ ((m : ℝ) - 12) * (m : ℝ) ^ k := mul_nonneg (by linarith) hP
  have h3 : ((T \ Z).ncard : ℝ) ≤ (m : ℝ) ^ k * m := by
    rw [← pow_succ]; exact_mod_cast hT'card.trans hTcard
  have h4 : (G.ncard : ℝ) ≤ G'.ncard + S.ncard := by exact_mod_cast hGG'
  rw [pow_succ] at hz
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  nlinarith
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
