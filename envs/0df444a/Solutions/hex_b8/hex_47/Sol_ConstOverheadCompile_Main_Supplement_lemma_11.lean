-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T07:56:32.037489+00:00
-- url     : https://prove2.me/submissions/f5aea1a6-10f9-4462-8736-6a92f314edcc

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

namespace Lemma11Proof

private lemma partialSum_strictMono {k : ℕ} (ℓ : Fin k → ℕ+) :
    StrictMono (partialSum ℓ) := by
  intro i j hij
  unfold partialSum
  apply Finset.sum_lt_sum
  · intro x _
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans h1 (le_of_lt hij)) h2
    · exact Nat.zero_le _
    · exact le_rfl
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    have h1 : ¬ (j ≤ i) := not_le.mpr hij
    simp [h1, (ℓ j).pos]

private lemma partialSum_pos {k : ℕ} (ℓ : Fin k → ℕ+) (i : Fin k) :
    0 < partialSum ℓ i := by
  unfold partialSum
  have hi : i ∈ Finset.univ := Finset.mem_univ i
  calc 0 < (ℓ i : ℕ) := (ℓ i).pos
    _ = (if i ≤ i then (ℓ i : ℕ) else 0) := by simp
    _ ≤ ∑ j : Fin k, if j ≤ i then (ℓ j : ℕ) else 0 :=
      Finset.single_le_sum (f := fun j : Fin k => if j ≤ i then (ℓ j : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hi

private lemma partialSum_le_tupleLen {k : ℕ} (ℓ : Fin k → ℕ+) (i : Fin k) :
    partialSum ℓ i ≤ tupleLen ℓ := by
  unfold partialSum tupleLen
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private lemma partialSum_last {k : ℕ} (hk : 0 < k) (ℓ : Fin k → ℕ+) :
    partialSum ℓ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = tupleLen ℓ := by
  unfold partialSum tupleLen
  apply Finset.sum_congr rfl
  intro j _
  have hj : j ≤ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
    change j.1 ≤ k - 1
    omega
  simp [hj]

private lemma partialSum_succ {k : ℕ} (ℓ : Fin k → ℕ+) (i : ℕ) (hi : i + 1 < k) :
    partialSum ℓ ⟨i + 1, hi⟩ = partialSum ℓ ⟨i, Nat.lt_of_succ_lt hi⟩ + (ℓ ⟨i + 1, hi⟩ : ℕ) := by
  unfold partialSum
  have h1 : (∑ j : Fin k, if j ≤ ⟨i + 1, hi⟩ then (ℓ j : ℕ) else 0) =
      (∑ j : Fin k, if j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ then (ℓ j : ℕ) else 0) +
      (∑ j : Fin k, if j = ⟨i + 1, hi⟩ then (ℓ j : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j.1 ≤ i
    · have h1 : j ≤ ⟨i + 1, hi⟩ := by change j.1 ≤ i + 1; omega
      have h2 : j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := hji
      have h3 : j ≠ ⟨i + 1, hi⟩ := by intro h; subst h; simp at hji
      simp [h1, h2, h3]
    · by_cases hjeq : j = ⟨i + 1, hi⟩
      · subst hjeq
        have h2 : ¬ (⟨i + 1, hi⟩ : Fin k) ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          change ¬ (i + 1 ≤ i); omega
        simp [h2]
      · have h1 : ¬ j ≤ ⟨i + 1, hi⟩ := by
          intro h; apply hjeq; apply Fin.ext; change j.1 = i + 1; change j.1 ≤ i + 1 at h; omega
        have h2 : ¬ j ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := hji
        simp [h1, h2, hjeq]
  rw [h1]
  simp

private lemma partialSum_zero {k : ℕ} (hk : 0 < k) (ℓ : Fin k → ℕ+) :
    partialSum ℓ ⟨0, hk⟩ = (ℓ ⟨0, hk⟩ : ℕ) := by
  unfold partialSum
  have h : ∀ j : Fin k, (if j ≤ ⟨0, hk⟩ then (ℓ j : ℕ) else 0) =
      (if j = ⟨0, hk⟩ then (ℓ j : ℕ) else 0) := by
    intro j
    by_cases hj : j = ⟨0, hk⟩
    · subst hj; simp
    · have : ¬ j ≤ ⟨0, hk⟩ := by
        intro h; apply hj; apply Fin.ext; exact Nat.eq_zero_of_le_zero h
      simp [hj, this]
  simp [h]

private def truePos {M : ℕ} (z : Qubits M) : Finset (Fin M) :=
  Finset.univ.filter fun p : Fin M => z p = true

private def matchesTuple {k M : ℕ} (z : Qubits M) (f : Fin k → Fin M) : Prop :=
  tupleLen (succTuple f) ≤ M ∧
    ∀ p : Fin M, (p : ℕ) < tupleLen (succTuple f) → z p = tupleBit (succTuple f) p

private lemma matchesTuple_imp_card_ge {k M : ℕ} (z : Qubits M) (f : Fin k → Fin M)
    (hm : matchesTuple z f) : k ≤ (truePos z).card := by
  have hle := hm.1
  let g : Fin k → Fin M := fun i =>
    ⟨partialSum (succTuple f) i - 1, by
      have h1 := partialSum_pos (succTuple f) i
      have h2 := partialSum_le_tupleLen (succTuple f) i
      omega⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hval : partialSum (succTuple f) i - 1 = partialSum (succTuple f) j - 1 :=
      congrArg Fin.val hij
    have hi := partialSum_pos (succTuple f) i
    have hj := partialSum_pos (succTuple f) j
    have heq : partialSum (succTuple f) i = partialSum (succTuple f) j := by omega
    exact (partialSum_strictMono (succTuple f)).injective heq
  have hmem : ∀ i : Fin k, g i ∈ truePos z := by
    intro i
    simp only [truePos, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := partialSum_pos (succTuple f) i
    have h2 := partialSum_le_tupleLen (succTuple f) i
    have hlt : (g i : ℕ) < tupleLen (succTuple f) := by
      change partialSum (succTuple f) i - 1 < tupleLen (succTuple f)
      omega
    rw [hm.2 (g i) hlt]
    unfold tupleBit
    simp only [decide_eq_true_eq]
    refine ⟨i, ?_⟩
    change partialSum (succTuple f) i - 1 + 1 = partialSum (succTuple f) i
    omega
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (truePos z).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hmem i)

private lemma matchesTuple_unique {k M : ℕ} (z : Qubits M) (f₁ f₂ : Fin k → Fin M)
    (h1 : matchesTuple z f₁) (h2 : matchesTuple z f₂) : f₁ = f₂ := by
  have hps : ∀ (i : ℕ) (hi : i < k),
      partialSum (succTuple f₁) ⟨i, hi⟩ = partialSum (succTuple f₂) ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp1 := partialSum_pos (succTuple f₁) ⟨0, hi⟩
        have hlen1 := partialSum_le_tupleLen (succTuple f₁) ⟨0, hi⟩
        have hlen2 := partialSum_le_tupleLen (succTuple f₂) ⟨0, hi⟩
        let p : Fin M := ⟨partialSum (succTuple f₁) ⟨0, hi⟩ - 1, by have := h1.1; omega⟩
        have hz1 : z p = true := by
          rw [h1.2 p (by change partialSum (succTuple f₁) ⟨0, hi⟩ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_true_eq]
          exact ⟨⟨0, hi⟩, by change _ - 1 + 1 = _; omega⟩
        have hz2 : z p = false := by
          rw [h2.2 p (by change partialSum (succTuple f₁) ⟨0, hi⟩ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_false_iff_not, not_exists]
          intro j hj
          have h0le : partialSum (succTuple f₂) ⟨0, hi⟩ ≤ partialSum (succTuple f₂) j :=
            (partialSum_strictMono (succTuple f₂)).monotone (by change 0 ≤ j.1; exact Nat.zero_le _)
          change partialSum (succTuple f₁) ⟨0, hi⟩ - 1 + 1 = _ at hj
          omega
        rw [hz1] at hz2; exact Bool.noConfusion hz2
      · have hp2 := partialSum_pos (succTuple f₂) ⟨0, hi⟩
        have hlen1 := partialSum_le_tupleLen (succTuple f₁) ⟨0, hi⟩
        have hlen2 := partialSum_le_tupleLen (succTuple f₂) ⟨0, hi⟩
        let p : Fin M := ⟨partialSum (succTuple f₂) ⟨0, hi⟩ - 1, by have := h2.1; omega⟩
        have hz2 : z p = true := by
          rw [h2.2 p (by change partialSum (succTuple f₂) ⟨0, hi⟩ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_true_eq]
          exact ⟨⟨0, hi⟩, by change _ - 1 + 1 = _; omega⟩
        have hz1 : z p = false := by
          rw [h1.2 p (by change partialSum (succTuple f₂) ⟨0, hi⟩ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_false_iff_not, not_exists]
          intro j hj
          have h0le : partialSum (succTuple f₁) ⟨0, hi⟩ ≤ partialSum (succTuple f₁) j :=
            (partialSum_strictMono (succTuple f₁)).monotone (by change 0 ≤ j.1; exact Nat.zero_le _)
          change partialSum (succTuple f₂) ⟨0, hi⟩ - 1 + 1 = _ at hj
          omega
        rw [hz2] at hz1; exact Bool.noConfusion hz1
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.lt_of_succ_lt hi)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp1 := partialSum_pos (succTuple f₁) ⟨i + 1, hi⟩
        have hstep1 : partialSum (succTuple f₁) ⟨i, Nat.lt_of_succ_lt hi⟩ <
            partialSum (succTuple f₁) ⟨i + 1, hi⟩ :=
          partialSum_strictMono (succTuple f₁) (by change i < i + 1; omega)
        have hlen1 := partialSum_le_tupleLen (succTuple f₁) ⟨i + 1, hi⟩
        have hlen2 := partialSum_le_tupleLen (succTuple f₂) ⟨i + 1, hi⟩
        let p : Fin M := ⟨partialSum (succTuple f₁) ⟨i + 1, hi⟩ - 1, by have := h1.1; omega⟩
        have hz1 : z p = true := by
          rw [h1.2 p (by change _ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_true_eq]
          exact ⟨⟨i + 1, hi⟩, by change _ - 1 + 1 = _; omega⟩
        have hz2 : z p = false := by
          rw [h2.2 p (by change _ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_false_iff_not, not_exists]
          intro j hj
          change partialSum (succTuple f₁) ⟨i + 1, hi⟩ - 1 + 1 = partialSum (succTuple f₂) j at hj
          by_cases hji : j.1 ≤ i
          · have hle : partialSum (succTuple f₂) j ≤
                partialSum (succTuple f₂) ⟨i, Nat.lt_of_succ_lt hi⟩ :=
              (partialSum_strictMono (succTuple f₂)).monotone hji
            omega
          · have hge : partialSum (succTuple f₂) ⟨i + 1, hi⟩ ≤ partialSum (succTuple f₂) j :=
              (partialSum_strictMono (succTuple f₂)).monotone (by change i + 1 ≤ j.1; omega)
            omega
        rw [hz1] at hz2; exact Bool.noConfusion hz2
      · have hp2 := partialSum_pos (succTuple f₂) ⟨i + 1, hi⟩
        have hstep2 : partialSum (succTuple f₂) ⟨i, Nat.lt_of_succ_lt hi⟩ <
            partialSum (succTuple f₂) ⟨i + 1, hi⟩ :=
          partialSum_strictMono (succTuple f₂) (by change i < i + 1; omega)
        have hlen1 := partialSum_le_tupleLen (succTuple f₁) ⟨i + 1, hi⟩
        have hlen2 := partialSum_le_tupleLen (succTuple f₂) ⟨i + 1, hi⟩
        let p : Fin M := ⟨partialSum (succTuple f₂) ⟨i + 1, hi⟩ - 1, by have := h2.1; omega⟩
        have hz2 : z p = true := by
          rw [h2.2 p (by change _ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_true_eq]
          exact ⟨⟨i + 1, hi⟩, by change _ - 1 + 1 = _; omega⟩
        have hz1 : z p = false := by
          rw [h1.2 p (by change _ - 1 < _; omega)]
          unfold tupleBit
          simp only [decide_eq_false_iff_not, not_exists]
          intro j hj
          change partialSum (succTuple f₂) ⟨i + 1, hi⟩ - 1 + 1 = partialSum (succTuple f₁) j at hj
          by_cases hji : j.1 ≤ i
          · have hle : partialSum (succTuple f₁) j ≤
                partialSum (succTuple f₁) ⟨i, Nat.lt_of_succ_lt hi⟩ :=
              (partialSum_strictMono (succTuple f₁)).monotone hji
            omega
          · have hge : partialSum (succTuple f₁) ⟨i + 1, hi⟩ ≤ partialSum (succTuple f₁) j :=
              (partialSum_strictMono (succTuple f₁)).monotone (by change i + 1 ≤ j.1; omega)
            omega
        rw [hz2] at hz1; exact Bool.noConfusion hz1
  funext i
  apply Fin.ext
  cases i with
  | mk n hn =>
    cases n with
    | zero =>
      have h0 := hps 0 hn
      rw [partialSum_zero (Nat.zero_lt_of_lt hn), partialSum_zero (Nat.zero_lt_of_lt hn)] at h0
      simp only [succTuple, PNat.mk_coe] at h0
      omega
    | succ m =>
      have h1 := hps (m + 1) hn
      have h0 := hps m (Nat.lt_of_succ_lt hn)
      rw [partialSum_succ _ m hn, partialSum_succ _ m hn] at h1
      simp only [succTuple, PNat.mk_coe] at h1
      omega

private lemma matchesTuple_exists {k M : ℕ} (hk : 0 < k) (z : Qubits M)
    (hcard : k ≤ (truePos z).card) : ∃ f : Fin k → Fin M, matchesTuple z f := by
  let e : Fin (truePos z).card ↪o Fin M := (truePos z).orderEmbOfFin rfl
  let pos : Fin k → ℕ := fun i => (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩ : ℕ) + 1
  have hpos_strict : StrictMono pos := by
    intro i j hij
    have hlt : e ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩ < e ⟨j.1, Nat.lt_of_lt_of_le j.2 hcard⟩ :=
      e.strictMono (by change i.1 < j.1; exact hij)
    change (e ⟨i.1, _⟩ : ℕ) + 1 < (e ⟨j.1, _⟩ : ℕ) + 1
    exact Nat.add_lt_add_right hlt 1
  have hpos_le : ∀ i : Fin k, pos i ≤ M := by
    intro i
    have := (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩).2
    dsimp [pos]
    omega
  let f : Fin k → Fin M := fun i =>
    if h : i.1 = 0 then
      ⟨pos i - 1, by have := hpos_le i; dsimp [pos] at *; omega⟩
    else
      ⟨pos i - pos ⟨i.1 - 1, by omega⟩ - 1, by
        have := hpos_le i
        have hlt := hpos_strict (a := ⟨i.1 - 1, by omega⟩) (b := i) (by change i.1 - 1 < i.1; omega)
        omega⟩
  have hps : ∀ (i : ℕ) (hi : i < k), partialSum (succTuple f) ⟨i, hi⟩ = pos ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [partialSum_zero hk]
      simp only [succTuple, f, PNat.mk_coe, ↓reduceDIte]
      have : 0 < pos ⟨0, hi⟩ := by dsimp [pos]; omega
      omega
    | succ m ih =>
      intro hi
      rw [partialSum_succ _ m hi, ih (Nat.lt_of_succ_lt hi)]
      simp only [succTuple, f, PNat.mk_coe, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hlt := hpos_strict (a := ⟨m, Nat.lt_of_succ_lt hi⟩) (b := ⟨m + 1, hi⟩) (by change m < m + 1; omega)
      omega
  refine ⟨f, ?_, ?_⟩
  · rw [← partialSum_last hk, hps (k - 1) (Nat.sub_lt hk Nat.one_pos)]
    exact hpos_le _
  · intro p hp
    rw [← partialSum_last hk, hps (k - 1) (Nat.sub_lt hk Nat.one_pos)] at hp
    unfold tupleBit
    by_cases hzp : z p = true
    · rw [hzp]
      symm
      rw [decide_eq_true_eq]
      have hpmem : p ∈ truePos z := by
        simp [truePos, hzp]
      have hprange : p ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hpmem
      rcases hprange with ⟨j, rfl⟩
      have hjlt : j.1 < k := by
        by_contra hge
        have hge' : k - 1 < j.1 := by omega
        have hle : e ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hcard⟩ < e j :=
          e.strictMono (by change k - 1 < j.1; exact hge')
        dsimp [pos] at hp
        have : (e ⟨k - 1, _⟩ : ℕ) < (e j : ℕ) := hle
        omega
      refine ⟨⟨j.1, hjlt⟩, ?_⟩
      rw [hps j.1 hjlt]
    · have hzf : z p = false := Bool.eq_false_iff.mpr hzp
      rw [hzf]
      symm
      rw [decide_eq_false_iff_not, not_exists]
      intro i hi
      rw [hps i.1 i.2] at hi
      dsimp [pos] at hi
      have hpeq : p = e ⟨i.1, Nat.lt_of_lt_of_le i.2 hcard⟩ := by
        apply Fin.ext; omega
      have hpmem : p ∈ truePos z := by
        rw [hpeq]
        exact Finset.orderEmbOfFin_mem (truePos z) rfl _
      simp only [truePos, Finset.mem_filter, Finset.mem_univ, true_and] at hpmem
      rw [hpmem] at hzf
      exact Bool.noConfusion hzf

private lemma phiState_apply {k M : ℕ} (hk : 0 < k) (z : Qubits M) :
    phiState k M z =
      if k ≤ (truePos z).card then ((((Real.sqrt 2)⁻¹) ^ M : ℝ) : ℂ) else 0 := by
  unfold phiState
  rw [if_neg (Nat.ne_of_gt hk)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin k → Fin M => tupleLen (succTuple f) ≤ M),
      ((((Real.sqrt 2)⁻¹) ^ tupleLen (succTuple f) : ℝ) : ℂ) *
        tuplePlusVec M (succTuple f) z =
      if ∀ p : Fin M, (p : ℕ) < tupleLen (succTuple f) → z p = tupleBit (succTuple f) p then
        ((((Real.sqrt 2)⁻¹) ^ M : ℝ) : ℂ)
      else 0 := by
    intro f hf
    have hle : tupleLen (succTuple f) ≤ M := (Finset.mem_filter.mp hf).2
    unfold tuplePlusVec
    simp only [WithLp.ofLp_toLp]
    split_ifs with h
    · norm_cast
      rw [← pow_add, Nat.add_sub_of_le hle]
    · simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter, Finset.filter_filter]
  by_cases hcard : k ≤ (truePos z).card
  · rw [if_pos hcard]
    rcases matchesTuple_exists hk z hcard with ⟨f₀, hf₀⟩
    have hfilt : Finset.univ.filter (fun f : Fin k → Fin M =>
        tupleLen (succTuple f) ≤ M ∧
          ∀ p : Fin M, (p : ℕ) < tupleLen (succTuple f) → z p = tupleBit (succTuple f) p) = {f₀} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hf
        exact matchesTuple_unique z f f₀ hf hf₀
      · rintro rfl
        exact hf₀
    rw [hfilt, Finset.sum_singleton]
  · rw [if_neg hcard]
    have hfilt : Finset.univ.filter (fun f : Fin k → Fin M =>
        tupleLen (succTuple f) ≤ M ∧
          ∀ p : Fin M, (p : ℕ) < tupleLen (succTuple f) → z p = tupleBit (succTuple f) p) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hf
      exact hcard (matchesTuple_imp_card_ge z f hf)
    rw [hfilt, Finset.sum_empty]

private lemma sum_pow_truePos_card (M : ℕ) (r : ℝ) :
    ∑ z : Qubits M, r ^ (truePos z).card = (1 + r) ^ M := by
  have hterm : ∀ z : Qubits M,
      r ^ (truePos z).card = ∏ p : Fin M, (if z p = true then r else 1) := by
    intro z
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hterm]
  have h := Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => if b = true then r else 1)
  rw [← h]
  simp [Fintype.sum_bool, add_comm]

end Lemma11Proof

theorem solution :
    ∀ M k : ℕ, 1 ≤ M → 4 * k ≤ M →
      ‖plusM M - phiState k M‖ ≤ (2 : ℝ) ^ (-(M : ℝ) / 12) := by
  intro M k hM h4k
  by_cases hk : k = 0
  · subst hk
    simp only [phiState, ↓reduceIte, sub_self, norm_zero]
    positivity
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hnorm_sq : ‖plusM M - phiState k M‖ ^ 2 =
        ((1 / 2 : ℝ) ^ M) *
          ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ z : Qubits M,
          ‖(plusM M - phiState k M) z‖ ^ 2 =
            if (Lemma11Proof.truePos z).card < k then (1 / 2 : ℝ) ^ M else 0 := by
        intro z
        change ‖plusM M z - phiState k M z‖ ^ 2 = _
        rw [Lemma11Proof.phiState_apply hkpos z]
        unfold plusM
        simp only [WithLp.ofLp_toLp]
        by_cases hc : k ≤ (Lemma11Proof.truePos z).card
        · have hnot : ¬ (Lemma11Proof.truePos z).card < k := not_lt.mpr hc
          simp [hc, hnot]
        · have hlt : (Lemma11Proof.truePos z).card < k := not_le.mp hc
          rw [if_neg hc, if_pos hlt, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [← pow_mul, mul_comm M 2, pow_mul]
          norm_num [inv_pow]
      simp_rw [hcoord]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    -- Chernoff bound with r = 1/3: (1/3)^k * card ≤ (4/3)^M
    have hchernoff : ((1 / 3 : ℝ) ^ k) *
        ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ) ≤
        (4 / 3 : ℝ) ^ M := by
      calc ((1 / 3 : ℝ) ^ k) *
            ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ)
          = ∑ _z ∈ Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k),
              (1 / 3 : ℝ) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k),
              (1 / 3 : ℝ) ^ (Lemma11Proof.truePos z).card := by
            apply Finset.sum_le_sum
            intro z hz
            have hlt : (Lemma11Proof.truePos z).card < k := (Finset.mem_filter.mp hz).2
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hlt)
        _ ≤ ∑ z : Qubits M, (1 / 3 : ℝ) ^ (Lemma11Proof.truePos z).card := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro z; positivity
        _ = (4 / 3 : ℝ) ^ M := by
            rw [Lemma11Proof.sum_pow_truePos_card]
            norm_num
    have hsq_le : ‖plusM M - phiState k M‖ ^ 2 ≤ (2 / 3 : ℝ) ^ M * (3 : ℝ) ^ k := by
      rw [hnorm_sq]
      have h3k : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
      have hcard_le : ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ) ≤
          (4 / 3 : ℝ) ^ M * (3 : ℝ) ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hchernoff (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
        calc ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ)
            = ((1 / 3 : ℝ) ^ k *
                ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ)) *
                (3 : ℝ) ^ k := by
              rw [mul_comm ((1 / 3 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
          _ ≤ (4 / 3 : ℝ) ^ M * (3 : ℝ) ^ k := h1
      calc ((1 / 2 : ℝ) ^ M) *
            ((Finset.univ.filter (fun z : Qubits M => (Lemma11Proof.truePos z).card < k)).card : ℝ)
          ≤ ((1 / 2 : ℝ) ^ M) * ((4 / 3 : ℝ) ^ M * (3 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = (2 / 3 : ℝ) ^ M * (3 : ℝ) ^ k := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    -- Raise both sides to the 12th power: (‖...‖^2)^12 ≤ ((2/3)^M * 3^k)^12 ≤ (1/4)^M = ((2^(-M/12))^2)^12
    have hpow24 : (‖plusM M - phiState k M‖ ^ 2) ^ 12 ≤ (((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2) ^ 12 := by
      have h1 : (‖plusM M - phiState k M‖ ^ 2) ^ 12 ≤ ((2 / 3 : ℝ) ^ M * (3 : ℝ) ^ k) ^ 12 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq_le 12
      have h2 : ((2 / 3 : ℝ) ^ M * (3 : ℝ) ^ k) ^ 12 ≤ ((1 / 4 : ℝ) ^ M) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h3pow : (3 : ℝ) ^ (k * 12) ≤ (3 : ℝ) ^ (3 * M) := by
          apply pow_le_pow_right₀ (by norm_num)
          omega
        calc (2 / 3 : ℝ) ^ (M * 12) * (3 : ℝ) ^ (k * 12)
            ≤ (2 / 3 : ℝ) ^ (M * 12) * (3 : ℝ) ^ (3 * M) :=
              mul_le_mul_of_nonneg_left h3pow (by positivity)
          _ = ((2 / 3 : ℝ) ^ 12 * (3 : ℝ) ^ 3) ^ M := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 12 M]
          _ ≤ (1 / 4 : ℝ) ^ M := by
              apply pow_le_pow_left₀ (by positivity)
              norm_num
      have h3 : ((1 / 4 : ℝ) ^ M) = (((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2) ^ 12 := by
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(M : ℝ) / 12)), ← Real.rpow_mul (by norm_num)]
        have hexp : -(M : ℝ) / 12 * ((2 * 12 : ℕ) : ℝ) = -((2 * M : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul]
        norm_num
        rw [one_div, inv_pow]
      exact le_trans h1 (h3 ▸ h2)
    have hsq_final : ‖plusM M - phiState k M‖ ^ 2 ≤ ((2 : ℝ) ^ (-(M : ℝ) / 12)) ^ 2 := by
      exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) hpow24
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_final
