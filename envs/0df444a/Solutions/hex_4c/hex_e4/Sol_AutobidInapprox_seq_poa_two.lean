-- Prove2me | solution 1 for AutobidInapprox.seq_poa_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:37:15.883484+00:00
-- url     : https://prove2.me/submissions/864e393a-369a-4b71-b54a-d9cc657f1b6f

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare ≤ 2 * I.seqWelfare T x + Fintype.card N * β := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hho0 : ∀ (mm : N → ℝ) i j, 0 ≤ I.highestOther mm i j := fun mm i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  -- (1) every allocation has welfare at most Σ_j vmax j
  have hopt : I.optAllocWelfare ≤ ∑ j, vmax j := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * vmax j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_vmax i j) (hy.1 i j).1
        _ = vmax j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- (2) per round and item: vmax j ≤ Σ_w x_wj (v_wj + p_wj)
  have hitem : ∀ t ∈ Finset.Icc 1 T, ∀ j,
      vmax j ≤ ∑ w, x t w j * (I.val w j + I.highestOther (m t) w j) := by
    intro t ht j
    obtain ⟨hm, hx, -, hfull⟩ := hauc t ht
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    have hvj : vmax j = I.val i' j := hi'
    calc vmax j = ∑ w, x t w j * vmax j := by rw [← Finset.sum_mul, hfull j, one_mul]
      _ ≤ ∑ w, x t w j * (I.val w j + I.highestOther (m t) w j) := by
        refine Finset.sum_le_sum fun w _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hx w j).1
        by_cases hw : w = i'
        · subst hw; rw [hvj]; linarith [hho0 (m t) w j]
        · have hb : I.bid (m t) i' j ≤ I.highestOther (m t) w j :=
            (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨fun h => hw h.symm,
              Finset.mem_univ _⟩, le_rfl⟩)
          have hbv : I.val i' j ≤ I.bid (m t) i' j := by
            unfold Instance.bid
            nlinarith [(hm i').1, hv i' j]
          rw [hvj]; linarith [hv w j]
  -- totals
  set W : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j with hW
  set P : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.highestOther (m t) i j with hP
  have hcardT : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  -- (3) T · Σ vmax ≤ W + P
  have hsum : (T : ℝ) * ∑ j, vmax j ≤ W + P := by
    have h1 : (T : ℝ) * ∑ j, vmax j = ∑ t ∈ Finset.Icc 1 T, ∑ j, vmax j := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardT]
    have h2 : ∑ t ∈ Finset.Icc 1 T, ∑ j, vmax j ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ w, x t w j * (I.val w j + I.highestOther (m t) w j) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j _ => hitem t ht j
    have h3 : ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ w, x t w j * (I.val w j + I.highestOther (m t) w j) =
        W + P := by
      rw [hW, hP, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  -- (4) RoS summed: P ≤ W + |N| T β
  have hrosP : P ≤ W + Fintype.card N * T * β := by
    have hi : ∀ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + T * β := by
      intro i
      have h := hros i
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, ← div_eq_inv_mul, sub_le_iff_le_add,
        div_le_iff₀ hTpos] at h
      rw [add_mul, div_mul_cancel₀ _ hTpos.ne'] at h
      linarith
    have hPW : P = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
      rw [hP, Finset.sum_comm]
    have hWW : W = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
      rw [hW, Finset.sum_comm]
    rw [hPW, hWW]
    calc ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j
        ≤ ∑ i, (∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + T * β) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + Fintype.card N * T * β := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsw : I.seqWelfare T x = W / T := by
    unfold Instance.seqWelfare; rw [hW, one_div, ← div_eq_inv_mul]
  rw [hsw]
  have key : (T : ℝ) * I.optAllocWelfare ≤ (T : ℝ) * (2 * (W / T) + Fintype.card N * β) := by
    have e : (T : ℝ) * (2 * (W / T) + Fintype.card N * β) = 2 * W + Fintype.card N * T * β := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hopt hTpos.le]
  exact le_of_mul_le_mul_left key hTpos
