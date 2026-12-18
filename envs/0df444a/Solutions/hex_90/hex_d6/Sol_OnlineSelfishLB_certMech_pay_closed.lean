-- Prove2me | solution 1 for OnlineSelfishLB.certMech_pay_closed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:24:25.977373+00:00
-- url     : https://prove2.me/submissions/224ee20b-6d84-468e-b6b5-36efef32e055

import Mathlib
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

open OnlineSelfishLB Finset

namespace CMProof

/-! ## Exponents of rounded speeds -/

theorem two_zpow_pos' (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z := zpow_pos (by norm_num) z

theorem roundSpeed_eq (s : ℝ) : roundSpeed s = (2 : ℝ) ^ Int.log 2 s := rfl

theorem roundSpeed_pos (s : ℝ) : 0 < roundSpeed s := two_zpow_pos' _

theorem roundSpeed_le {s : ℝ} (hs : 0 < s) : roundSpeed s ≤ s := by
  have := Int.zpow_log_le_self (b := 2) (by norm_num) hs
  simpa [roundSpeed] using this

theorem lt_two_roundSpeed (s : ℝ) : s < 2 * roundSpeed s := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) s
  rw [zpow_add_one₀ (by norm_num)] at this
  simp only [Nat.cast_ofNat] at this
  rw [roundSpeed]; linarith

/-- `2^x ≤ s ↔ x ≤ log₂ s`. -/
theorem zpow_le_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : (2 : ℝ) ^ x ≤ s ↔ x ≤ Int.log 2 s := by
  have := Int.zpow_le_iff_le_log (b := 2) (by norm_num) (x := x) hs
  simpa using this

/-- `s ≤ 2^x ↔ clog₂ s ≤ x`. -/
theorem le_zpow_iff {s : ℝ} (hs : 0 < s) (x : ℤ) : s ≤ (2 : ℝ) ^ x ↔ Int.clog 2 s ≤ x := by
  have := Int.le_zpow_iff_clog_le (b := 2) (by norm_num) (x := x) hs
  simpa using this

theorem zpow_le_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y ↔ x ≤ y :=
  zpow_le_zpow_iff_right₀ (by norm_num)

theorem zpow_lt_zpow_iff' (x y : ℤ) : (2 : ℝ) ^ x < (2 : ℝ) ^ y ↔ x < y :=
  zpow_lt_zpow_iff_right₀ (by norm_num)

variable {m : ℕ}

/-- Exponent of the rounded speed of machine `i`. -/
noncomputable def ex (b : Fin m → ℝ) (i : Fin m) : ℤ := Int.log 2 (b i)

/-- Exponent of the rounded top speed. -/
noncomputable def topEx (b : Fin m → ℝ) : ℤ := Int.log 2 (⨆ i, b i)

theorem roundSpeed_b (b : Fin m → ℝ) (i : Fin m) : roundSpeed (b i) = (2 : ℝ) ^ ex b i := rfl

theorem topSpeed_eq (b : Fin m → ℝ) : topSpeed b = (2 : ℝ) ^ topEx b := rfl

theorem exists_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, b i0 = ⨆ i, b i := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciSup_of_finite

theorem le_sup_b (b : Fin m → ℝ) (i : Fin m) : b i ≤ ⨆ i, b i :=
  le_ciSup (Finite.bddAbove_range b) i

theorem ex_le_top (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : ex b i ≤ topEx b :=
  Int.log_mono_right (hb i) (le_sup_b b i)

theorem exists_ex_top (hm : 0 < m) (b : Fin m → ℝ) : ∃ i0, ex b i0 = topEx b := by
  obtain ⟨i0, h⟩ := exists_top hm b
  exact ⟨i0, by simp [ex, topEx, h]⟩

theorem sup_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) : 0 < ⨆ i, b i := by
  obtain ⟨i0, h⟩ := exists_top hm b
  rw [← h]; exact hb i0

/-- `b i < 2^(ex i + 1)`. -/
theorem b_lt (b : Fin m → ℝ) (i : Fin m) : b i < (2 : ℝ) ^ (ex b i + 1) := by
  have := lt_two_roundSpeed (b i)
  rw [zpow_add_one₀ (by norm_num), roundSpeed_b] at *
  linarith

theorem two_ex_le (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) : (2 : ℝ) ^ ex b i ≤ b i :=
  roundSpeed_le (hb i)

theorem sup_lt (b : Fin m → ℝ) : (⨆ i, b i) < (2 : ℝ) ^ (topEx b + 1) := by
  have := lt_two_roundSpeed (⨆ i, b i)
  rw [zpow_add_one₀ (by norm_num)]
  simp only [roundSpeed] at this
  unfold topEx; linarith

theorem groupSpeed_eq (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k = (2 : ℝ) ^ (topEx b - ((k - 1 : ℕ) : ℤ)) := by
  rw [groupSpeed, topSpeed_eq, zpow_sub₀ (by norm_num)]
  simp

theorem groupSpeed_pos (b : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed b k := by
  rw [groupSpeed_eq]; exact two_zpow_pos' _

theorem mem_feasibleSet (b : Fin m → ℝ) (k : ℕ) (i : Fin m) :
    i ∈ feasibleSet b k ↔ topEx b - ((k - 1 : ℕ) : ℤ) ≤ ex b i := by
  unfold feasibleSet
  simp only [mem_filter, mem_univ, true_and]
  rw [groupSpeed_eq, roundSpeed_b, zpow_le_zpow_iff']

theorem levelCap_eq (b : Fin m → ℝ) (k : ℕ) :
    levelCap b k = ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i := rfl

theorem levelCap_nonneg (b : Fin m → ℝ) (k : ℕ) : 0 ≤ levelCap b k :=
  Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)

/-- The level cap contains a machine of rounded speed `2^E`, hence `r_k ≤ 2^E ≤ S_k`. -/
theorem top_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    (2 : ℝ) ^ topEx b ≤ levelCap b k := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  have hmem : i0 ∈ feasibleSet b k := by
    rw [mem_feasibleSet, h0]; omega
  rw [levelCap_eq, ← h0]
  exact Finset.single_le_sum (f := fun i => (2 : ℝ) ^ ex b i)
    (fun i _ => (two_zpow_pos' _).le) hmem

theorem groupSpeed_le_levelCap (hm : 0 < m) (b : Fin m → ℝ) (k : ℕ) :
    groupSpeed b k ≤ levelCap b k := by
  refine le_trans ?_ (top_le_levelCap hm b k)
  rw [groupSpeed_eq, zpow_le_zpow_iff']; omega

/-! ## The certificate test: monotonicity in `T`, domination, shift -/

theorem certOK_mono_T (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l < j, 0 ≤ p l)
    {T T' : ℝ} (hT : 0 ≤ T) (hTT : T ≤ T') (h : certOK b p j T) : certOK b p j T' := by
  obtain ⟨h0, hk⟩ := h
  refine ⟨fun l hl => le_trans (h0 l hl)
      (mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b 1).le), ?_⟩
  intro k hk1 hkK
  have hsub : (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l) ⊆
      (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) := by
    intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    refine ⟨hl.1, lt_of_le_of_lt ?_ hl.2⟩
    exact mul_le_mul_of_nonneg_left hTT (groupSpeed_pos b _).le
  calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T' < p l), p l
      ≤ ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro l hl _
        simp only [mem_filter, mem_range] at hl
        exact hp l hl.1
    _ ≤ T * levelCap b k := hk k hk1 hkK
    _ ≤ T' * levelCap b k := mul_le_mul_of_nonneg_right hTT (levelCap_nonneg b k)

/-- Domination: raising rounded speeds keeps the test passing. -/
theorem certOK_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (h : certOK b p j T) : certOK b' p j T := by
  obtain ⟨h0, hk⟩ := h
  have hE : topEx b ≤ topEx b' := by
    obtain ⟨i0, h0'⟩ := exists_ex_top hm b
    rw [← h0']; exact le_trans (hex i0) (ex_le_top b' hb' i0)
  have hg1 : groupSpeed b 1 ≤ groupSpeed b' 1 := by
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (h0 l hl) (mul_le_mul_of_nonneg_right hg1 hT), ?_⟩
  intro k hk1 hkK
  set d := topEx b' - topEx b with hd
  by_cases hkd : (k : ℤ) ≤ d
  · -- every earlier job is at most `r_1 T ≤ r'_{k+1} T`: the sum is empty
    have hempty : (range j).filter (fun l => groupSpeed b' (k + 1) * T < p l) = ∅ := by
      ext l
      simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hl
      refine le_trans (h0 l hl) (mul_le_mul_of_nonneg_right ?_ hT)
      rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']
      push_cast; omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg hT (levelCap_nonneg b' k)
  · push Not at hkd
    set k' := k - d.toNat with hk'
    have hk'1 : 1 ≤ k' := by omega
    have hg : groupSpeed b' (k + 1) = groupSpeed b (k' + 1) := by
      rw [groupSpeed_eq, groupSpeed_eq]; congr 1; push_cast; omega
    have hcap : levelCap b k' ≤ levelCap b' k := by
      rw [levelCap_eq, levelCap_eq]
      calc ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b i
          ≤ ∑ i ∈ feasibleSet b k', (2 : ℝ) ^ ex b' i :=
            Finset.sum_le_sum (fun i _ => (zpow_le_zpow_iff' _ _).mpr (hex i))
        _ ≤ ∑ i ∈ feasibleSet b' k, (2 : ℝ) ^ ex b' i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              rw [mem_feasibleSet] at hi ⊢
              have := hex i
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    rw [hg]
    calc ∑ l ∈ (range j).filter (fun l => groupSpeed b (k' + 1) * T < p l), p l
        ≤ T * levelCap b k' := hk k' hk'1 (by omega)
      _ ≤ T * levelCap b' k := mul_le_mul_of_nonneg_left hcap hT

/-- Shifting every exponent by `a` rescales the test by `2^a`. -/
theorem certOK_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (T : ℝ) : certOK b' p j T ↔ certOK b p j ((2 : ℝ) ^ a * T) := by
  have hE : topEx b' = topEx b + a := by
    apply le_antisymm
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b'
      rw [← h0, hex i0]; have := ex_le_top b hb i0; omega
    · obtain ⟨i0, h0⟩ := exists_ex_top hm b
      rw [← h0]; have := ex_le_top b' hb' i0; rw [hex i0] at this; omega
  have hg : ∀ k, groupSpeed b' k * T = groupSpeed b k * ((2 : ℝ) ^ a * T) := by
    intro k
    rw [groupSpeed_eq, groupSpeed_eq, ← mul_assoc, ← zpow_add₀ (by norm_num), hE]
    congr 2; ring
  have hfs : ∀ k, feasibleSet b' k = feasibleSet b k := by
    intro k; ext i
    rw [mem_feasibleSet, mem_feasibleSet, hE, hex i]; omega
  have hcap : ∀ k, T * levelCap b' k = (2 : ℝ) ^ a * T * levelCap b k := by
    intro k
    rw [levelCap_eq, levelCap_eq, hfs, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [hex i, zpow_add₀ (by norm_num)]; ring
  unfold certOK
  simp only [hg, hcap]

/-! ## The least passing exponent -/

theorem certOK_large (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hbig : ∀ l < j, p l ≤ groupSpeed b (numGroups m) * T) : certOK b p j T := by
  have hgK : ∀ k, 1 ≤ k → k ≤ numGroups m → groupSpeed b (numGroups m) ≤ groupSpeed b k := by
    intro k hk hkK
    rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega
  refine ⟨fun l hl => le_trans (hbig l hl) (mul_le_mul_of_nonneg_right
    (hgK 1 le_rfl (by unfold numGroups; omega)) hT), ?_⟩
  intro k hk1 hkK
  have hempty : (range j).filter (fun l => groupSpeed b (k + 1) * T < p l) = ∅ := by
    ext l
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro hl
    exact le_trans (hbig l hl) (mul_le_mul_of_nonneg_right (hgK (k + 1) (by omega) hkK) hT)
  rw [hempty, Finset.sum_empty]
  exact mul_nonneg hT (levelCap_nonneg b k)

/-- The set of passing exponents. -/
def zset (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : Set ℤ := {z : ℤ | certOK b p j ((2 : ℝ) ^ z)}

theorem zset_nonempty (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    (zset b p j).Nonempty := by
  set M := ∑ l ∈ range j, |p l| with hM
  have hg := groupSpeed_pos b (numGroups m)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hpos : 0 < (M + 1) / groupSpeed b (numGroups m) := div_pos (by linarith) hg
  set z := Int.clog 2 ((M + 1) / groupSpeed b (numGroups m)) with hz
  have hz' := (le_zpow_iff hpos z).mpr le_rfl
  refine ⟨z, certOK_large hm b p j _ (two_zpow_pos' z).le ?_⟩
  intro l hl
  have h1 : p l ≤ M := by
    calc p l ≤ |p l| := le_abs_self _
      _ ≤ M := Finset.single_le_sum (f := fun l => |p l|) (fun l _ => abs_nonneg _)
          (mem_range.mpr hl)
  rw [div_le_iff₀ hg] at hz'
  linarith

theorem zset_bddBelow (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) :
    BddBelow (zset b p j) := by
  refine ⟨Int.clog 2 (p 0 / groupSpeed b 1), ?_⟩
  intro z hz
  have h := hz.1 0 hj
  have hg := groupSpeed_pos b 1
  rw [← le_zpow_iff (div_pos hp0 hg), div_le_iff₀ hg]
  linarith

theorem certZ_mem (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp0 : 0 < p 0) : certOK b p j ((2 : ℝ) ^ certZ b p j) :=
  Int.csInf_mem (zset_nonempty hm b p j) (zset_bddBelow b p j hj hp0)

theorem certZ_le (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hp0 : 0 < p 0) (z : ℤ)
    (hz : certOK b p j ((2 : ℝ) ^ z)) : certZ b p j ≤ z :=
  csInf_le (zset_bddBelow b p j hj hp0) hz

theorem certOK_iff_le (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) (z : ℤ) :
    certOK b p j ((2 : ℝ) ^ z) ↔ certZ b p j ≤ z := by
  have hp0 : 0 < p 0 := hp 0 hj
  constructor
  · exact certZ_le b p j hj hp0 z
  · intro h
    exact certOK_mono_T b p j (fun l hl => (hp l hl).le) (two_zpow_pos' _).le
      ((zpow_le_zpow_iff' _ _).mpr h) (certZ_mem hm b p j hj hp0)

theorem certZ_dom (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i ≤ ex b' i) (p : ℕ → ℝ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ l < j, 0 < p l) : certZ b' p j ≤ certZ b p j := by
  apply certZ_le b' p j hj (hp 0 hj)
  exact certOK_dom hm b b' hb hb' hex p j (two_zpow_pos' _).le
    (certZ_mem hm b p j hj (hp 0 hj))

theorem certZ_shift (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (a : ℤ) (hex : ∀ i, ex b' i = ex b i + a) (p : ℕ → ℝ) (j : ℕ)
    (hj : 0 < j) (hp : ∀ l < j, 0 < p l) : certZ b' p j = certZ b p j - a := by
  have key : ∀ z : ℤ, certOK b' p j ((2 : ℝ) ^ z) ↔ certOK b p j ((2 : ℝ) ^ (z + a)) := by
    intro z
    rw [certOK_shift hm b b' hb hb' a hex p j, ← zpow_add₀ (by norm_num), add_comm a z]
  apply le_antisymm
  · rw [← certOK_iff_le hm b' p j hj hp, key, sub_add_cancel]
    exact certZ_mem hm b p j hj (hp 0 hj)
  · have h := certZ_mem hm b' p j hj (hp 0 hj)
    rw [key, certOK_iff_le hm b p j hj hp] at h
    omega

/-! ## Levels and feasible sets as exponent thresholds -/

theorem numGroups_pos (m : ℕ) : 1 ≤ numGroups m := by unfold numGroups; omega

theorem jobLevel_spec (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) :
    ((jobLevel b ((2 : ℝ) ^ z) p : ℕ) : ℤ) =
      max 1 (min (numGroups m : ℤ) (topEx b + 1 + z - Int.clog 2 p)) := by
  have hP : ∀ k : ℕ, p ≤ groupSpeed b k * (2 : ℝ) ^ z ↔
      Int.clog 2 p ≤ topEx b - ((k - 1 : ℕ) : ℤ) + z := by
    intro k
    rw [groupSpeed_eq, ← zpow_add₀ (by norm_num), le_zpow_iff hp]
  set t := topEx b + 1 + z - Int.clog 2 p with ht
  set K := numGroups m with hK
  have hK1 : 1 ≤ K := numGroups_pos m
  unfold jobLevel
  set G := Nat.findGreatest (fun k => p ≤ groupSpeed b k * (2 : ℝ) ^ z) K with hG
  have hGval : (G : ℤ) = if 1 ≤ t then min (K : ℤ) t else 0 := by
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1]
      have : G = (min (K : ℤ) t).toNat := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, ?_, ?_⟩
        · intro _
          rw [hP]; omega
        · intro n hn hnK
          rw [hP]; omega
      rw [this]; omega
    · rw [if_neg h1]
      have : G = 0 := by
        rw [hG, Nat.findGreatest_eq_iff]
        refine ⟨by omega, by simp, ?_⟩
        intro n hn hnK
        rw [hP]; omega
      rw [this]; simp
  have : ((max 1 G : ℕ) : ℤ) = max 1 (G : ℤ) := by push_cast; rfl
  rw [this, hGval]
  split_ifs with h1 <;> omega

/-- Feasible set of a job of size `p` under the guess `2^z`: the machines whose exponent is at
least `max(E + 1 − K, min(E, clog₂ p − z))`. -/
theorem mem_fs_level (b : Fin m → ℝ) (z : ℤ) (p : ℝ) (hp : 0 < p) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b ((2 : ℝ) ^ z) p) ↔
      max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 p - z)) ≤ ex b i := by
  rw [mem_feasibleSet]
  have h := jobLevel_spec b z p hp
  have hK1 := numGroups_pos m
  have hL1 : 1 ≤ jobLevel b ((2 : ℝ) ^ z) p := by
    unfold jobLevel; exact le_max_left _ _
  have : (((jobLevel b ((2 : ℝ) ^ z) p) - 1 : ℕ) : ℤ) = (jobLevel b ((2 : ℝ) ^ z) p : ℤ) - 1 := by
    omega
  rw [this, h]
  constructor <;> intro hh <;> omega

theorem jobLevel_zero (b : Fin m → ℝ) (p : ℝ) (hp : 0 < p) : jobLevel b 0 p = 1 := by
  unfold jobLevel
  have : Nat.findGreatest (fun k => p ≤ groupSpeed b k * 0) (numGroups m) = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro n _ _
    simp [hp]
  rw [this]; rfl

theorem mem_fs_one (b : Fin m → ℝ) (i : Fin m) :
    i ∈ feasibleSet b 1 ↔ topEx b ≤ ex b i := by
  rw [mem_feasibleSet]; simp

/-! ## Thresholds and shares -/

theorem log_zpow_mul (a : ℤ) {x : ℝ} (hx : 0 < x) :
    Int.log 2 ((2 : ℝ) ^ a * x) = Int.log 2 x + a := by
  have hx' : 0 < (2 : ℝ) ^ a * x := mul_pos (two_zpow_pos' a) hx
  have key : ∀ k : ℤ, k ≤ Int.log 2 ((2 : ℝ) ^ a * x) ↔ k - a ≤ Int.log 2 x := by
    intro k
    rw [← zpow_le_iff hx', ← zpow_le_iff hx, zpow_sub₀ (by norm_num),
      div_le_iff₀ (two_zpow_pos' a), mul_comm]
  apply le_antisymm
  · have := (key _).mp le_rfl; omega
  · have := (key (Int.log 2 x + a)).mpr (by omega); exact this

/-- The exponent threshold of job `j`. -/
noncomputable def thr (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 then topEx b
  else max (topEx b + 1 - numGroups m) (min (topEx b) (Int.clog 2 (p j) - certZ b p j))

theorem thr_le_top (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : thr b p j ≤ topEx b := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem mem_fs_cert (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    i ∈ feasibleSet b (jobLevel b (certLam b p j) (p j)) ↔ thr b p j ≤ ex b i := by
  unfold certLam thr
  by_cases hj : j = 0
  · simp only [hj, if_true]
    rw [jobLevel_zero b _ (hj ▸ hpj), mem_fs_one]
  · simp only [hj, if_false]
    exact mem_fs_level b _ _ hpj i

/-- The feasible machines above an exponent threshold. -/
noncomputable def fsT (b : Fin m → ℝ) (θ : ℤ) : Finset (Fin m) := univ.filter (fun i => θ ≤ ex b i)

theorem fs_cert_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    feasibleSet b (jobLevel b (certLam b p j) (p j)) = fsT b (thr b p j) := by
  ext i; rw [mem_fs_cert b p j hpj]; simp [fsT]

/-- Total rounded speed above a threshold. -/
noncomputable def capT (b : Fin m → ℝ) (θ : ℤ) : ℝ := ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i

theorem capT_pos (hm : 0 < m) (b : Fin m → ℝ) (θ : ℤ) (hθ : θ ≤ topEx b) : 0 < capT b θ := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  apply Finset.sum_pos (fun i _ => two_zpow_pos' _)
  exact ⟨i0, by simp [fsT]; omega⟩

theorem certFrac_eq (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    certFrac b p j i =
      if thr b p j ≤ ex b i then (2 : ℝ) ^ ex b i / capT b (thr b p j) else 0 := by
  unfold certFrac propShare
  rw [fs_cert_eq b p j hpj]
  simp only [fsT, mem_filter, mem_univ, true_and]
  rfl

theorem certFrac_nonneg (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) (i : Fin m) :
    0 ≤ certFrac b p j i := by
  rw [certFrac_eq b p j hpj]
  split_ifs
  · exact div_nonneg (two_zpow_pos' _).le
      (Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le))
  · exact le_rfl

theorem certFrac_sum (hm : 0 < m) (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) (hpj : 0 < p j) :
    ∑ i, certFrac b p j i = 1 := by
  simp_rw [certFrac_eq b p j hpj]
  rw [← Finset.sum_filter]
  have : univ.filter (fun i => thr b p j ≤ ex b i) = fsT b (thr b p j) := rfl
  rw [this, ← Finset.sum_div]
  exact div_self (capT_pos hm b _ (thr_le_top b p j)).ne'

/-! ## Dependence on the earlier sizes only -/

theorem certOK_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) (T : ℝ) :
    certOK b p j T ↔ certOK b q j T := by
  unfold certOK
  have hs : ∀ k, ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < p l), p l =
      ∑ l ∈ (range j).filter (fun l => groupSpeed b (k + 1) * T < q l), q l := by
    intro k
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l hl
    rw [h l (mem_range.mp hl)]
  simp only [hs]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => h l hl ▸ h0 l hl, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun l hl => (h l hl).symm ▸ h0 l hl, h1⟩

theorem certZ_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l < j, p l = q l) :
    certZ b p j = certZ b q j := by
  unfold certZ
  congr 1
  ext z
  exact certOK_congr b p q j h _

theorem thr_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    thr b p j = thr b q j := by
  unfold thr
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

theorem certFrac_congr (b : Fin m → ℝ) (p q : ℕ → ℝ) (j : ℕ) (h : ∀ l ≤ j, p l = q l) :
    certFrac b p j = certFrac b q j := by
  unfold certFrac certLam
  rw [certZ_congr b p q j (fun l hl => h l hl.le), h j le_rfl]

/-! ## Machine-side monotonicity of one job's share -/

theorem topEx_mono (hm : 0 < m) (b b' : Fin m → ℝ) (hb' : ∀ i, 0 < b' i)
    (hex : ∀ i, ex b i ≤ ex b' i) : topEx b ≤ topEx b' := by
  obtain ⟨i0, h0⟩ := exists_ex_top hm b
  rw [← h0]; exact le_trans (hex i0) (ex_le_top b' hb' i0)

theorem certFrac_machine_mono (hm : 0 < m) (β β' : Fin m → ℝ) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) (istar : Fin m) (a : ℤ) (ha : 0 ≤ a)
    (hs : ex β' istar = ex β istar + a) (ho : ∀ i, i ≠ istar → ex β' i = ex β i)
    (p : ℕ → ℝ) (j : ℕ) (hp : ∀ l ≤ j, 0 < p l) :
    certFrac β p j istar ≤ certFrac β' p j istar := by
  have hpj : 0 < p j := hp j le_rfl
  have hdom : ∀ i, ex β i ≤ ex β' i := by
    intro i; by_cases hi : i = istar
    · subst hi; omega
    · rw [ho i hi]
  have hE := topEx_mono hm β β' hβ' hdom
  have hEcase : ex β' istar = topEx β' ∨ topEx β' = topEx β := by
    by_cases h : ex β' istar = topEx β'
    · exact Or.inl h
    · right
      obtain ⟨i0, h0⟩ := exists_ex_top hm β'
      have hi0 : i0 ≠ istar := by rintro rfl; exact h h0
      have := ex_le_top β hβ i0
      rw [ho i0 hi0] at h0
      omega
  have hK := numGroups_pos m
  -- bounds on the new exponent
  have hz : 0 < j → certZ β' p j ≤ certZ β p j ∧ certZ β p j - a ≤ certZ β' p j := by
    intro hj
    have hpl : ∀ l < j, 0 < p l := fun l hl => hp l hl.le
    refine ⟨certZ_dom hm β β' hβ hβ' hdom p j hj hpl, ?_⟩
    set γ : Fin m → ℝ := fun i => (2 : ℝ) ^ a * β i with hγ
    have hγpos : ∀ i, 0 < γ i := fun i => mul_pos (two_zpow_pos' a) (hβ i)
    have hexγ : ∀ i, ex γ i = ex β i + a := fun i => log_zpow_mul a (hβ i)
    have h1 := certZ_shift hm β γ hβ hγpos a hexγ p j hj hpl
    have h2 := certZ_dom hm β' γ hβ' hγpos (fun i => by
      rw [hexγ i]; by_cases hi : i = istar
      · subst hi; omega
      · rw [ho i hi]; omega) p j hj hpl
    omega
  have hthr : thr β p j ≤ thr β' p j := by
    unfold thr
    by_cases hj : j = 0
    · simp [hj, hE]
    · simp only [hj, if_false]
      have := (hz (Nat.pos_of_ne_zero hj)).1
      omega
  have hmem : thr β p j ≤ ex β istar → thr β' p j ≤ ex β' istar := by
    intro h
    have htop := thr_le_top β' p j
    rcases hEcase with h1 | h1
    · omega
    · unfold thr at h ⊢
      by_cases hj : j = 0
      · simp only [hj, if_true] at h ⊢; omega
      · simp only [hj, if_false] at h ⊢
        have := (hz (Nat.pos_of_ne_zero hj)).2
        omega
  by_cases hin : thr β p j ≤ ex β istar
  · have hin' := hmem hin
    rw [certFrac_eq β p j hpj, certFrac_eq β' p j hpj, if_pos hin, if_pos hin']
    set C := capT β (thr β p j) with hC
    set C' := capT β' (thr β' p j) with hC'
    have hm1 : istar ∈ fsT β (thr β p j) := by simp [fsT]; exact hin
    have hm2 : istar ∈ fsT β' (thr β' p j) := by simp [fsT]; exact hin'
    have hCsplit : C = (2 : ℝ) ^ ex β istar +
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      rw [hC, capT]; exact (Finset.add_sum_erase _ _ hm1).symm
    have hC'split : C' = (2 : ℝ) ^ ex β' istar +
        ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i := by
      rw [hC', capT]; exact (Finset.add_sum_erase _ _ hm2).symm
    have hrest : ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i ≤
        ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
      calc ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β' i
          = ∑ i ∈ (fsT β' (thr β' p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_congr rfl; intro i hi
            rw [ho i (Finset.ne_of_mem_erase hi)]
        _ ≤ ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              simp only [Finset.mem_erase, fsT, mem_filter, mem_univ, true_and] at hi ⊢
              refine ⟨hi.1, ?_⟩
              have := ho i hi.1
              omega
            · intro i _ _; exact (two_zpow_pos' _).le
    set A := (2 : ℝ) ^ ex β istar
    set A' := (2 : ℝ) ^ ex β' istar
    set R := ∑ i ∈ (fsT β (thr β p j)).erase istar, (2 : ℝ) ^ ex β i
    have hA : 0 < A := two_zpow_pos' _
    have hAA : A ≤ A' := (zpow_le_zpow_iff' _ _).mpr (hdom istar)
    have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
    have hCpos : 0 < C := by rw [hCsplit]; linarith
    have hC'pos : 0 < C' := capT_pos hm β' _ (thr_le_top β' p j)
    rw [div_le_div_iff₀ hCpos hC'pos]
    have : C' ≤ A' + R := by rw [hC'split]; linarith
    rw [hCsplit]
    nlinarith
  · rw [certFrac_eq β p j hpj, if_neg hin]
    exact certFrac_nonneg β' p j hpj istar

/-! ## Job-side monotonicity: averages over shrinking feasible sets -/

theorem avg_anti (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (θ θ' : ℤ) (h : θ ≤ θ')
    (hpos : 0 < capT b θ') :
    (∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i) / capT b θ' ≤
      (∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i) / capT b θ := by
  have hsub : fsT b θ' ⊆ fsT b θ := by
    intro i hi; simp only [fsT, mem_filter, mem_univ, true_and] at hi ⊢; omega
  set μ := (2 : ℝ) ^ (-θ') with hμ
  have hμpos : 0 < μ := two_zpow_pos' _
  set N' := ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set W' := capT b θ'
  set NR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i / b i
  set WR := ∑ i ∈ fsT b θ \ fsT b θ', (2 : ℝ) ^ ex b i
  have hN : ∑ i ∈ fsT b θ, (2 : ℝ) ^ ex b i / b i = NR + N' := (Finset.sum_sdiff hsub).symm
  have hW : capT b θ = WR + W' := (Finset.sum_sdiff hsub).symm
  have hN'le : N' ≤ μ * W' := by
    rw [show W' = ∑ i ∈ fsT b θ', (2 : ℝ) ^ ex b i from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [fsT, mem_filter, mem_univ, true_and] at hi
    have hbi : (2 : ℝ) ^ θ' ≤ b i :=
      le_trans ((zpow_le_zpow_iff' _ _).mpr hi) (two_ex_le b hb i)
    rw [div_le_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : 1 ≤ μ * b i := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hNRge : μ * WR ≤ NR := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_sdiff, fsT, mem_filter, mem_univ, true_and, not_le] at hi
    have hbi : b i < (2 : ℝ) ^ θ' :=
      lt_of_lt_of_le (b_lt b i) ((zpow_le_zpow_iff' _ _).mpr (by omega))
    rw [le_div_iff₀ (hb i)]
    have : μ * (2 : ℝ) ^ θ' = 1 := by
      rw [hμ, ← zpow_add₀ (by norm_num)]; simp
    have h2 := two_zpow_pos' (ex b i)
    have h1 : μ * b i ≤ 1 := by rw [← this]; exact mul_le_mul_of_nonneg_left hbi.le hμpos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hWR : 0 ≤ WR := Finset.sum_nonneg (fun i _ => (two_zpow_pos' _).le)
  rw [hN, hW, div_le_div_iff₀ hpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hN'le hWR, mul_le_mul_of_nonneg_left hNRge hpos.le]

/-! ## The online algorithm: validity, law, expected loads, monotonicity -/

theorem extendSeq_snoc_lt {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) (l : ℕ) (hl : l < j) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) l = pre ⟨l, hl⟩ := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc, hl]

theorem extendSeq_snoc_last {j : ℕ} (pre : Fin j → ℝ) (t : ℝ) :
    extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) j = t := by
  unfold extendSeq
  rw [dif_pos (by omega)]
  simp [Fin.snoc]

theorem extendSeq_pos {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (l : ℕ) (hl : l < n) :
    0 < extendSeq p l := by
  unfold extendSeq; rw [dif_pos hl]; exact hp _

theorem certAlg_valid (hm : 0 < m) : IsValid (certAlg (m := m)) := by
  intro b hb j pre past hpre
  have hpj : 0 < extendSeq pre j := extendSeq_pos pre hpre j (by omega)
  exact ⟨fun i => certFrac_nonneg b _ j hpj i, certFrac_sum hm b _ j hpj⟩

theorem extendSeq_prefixOf {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (l : ℕ) (hl : l ≤ j.val) :
    extendSeq (prefixOf p j) l = extendSeq p l := by
  unfold extendSeq prefixOf
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem outcomeProb_cert {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ) (ω : Fin n → Fin m) :
    outcomeProb (certAlg (m := m)) b p ω = roundProb (certX b p) ω := by
  unfold outcomeProb roundProb certX certAlg
  apply Finset.prod_congr rfl
  intro j _
  simp only
  rw [certFrac_congr b (extendSeq (prefixOf p j)) (extendSeq p) j.val
    (fun l hl => extendSeq_prefixOf p j l hl)]

theorem sum_prod_fact {n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem sum_prod_marg {n : ℕ} (x : Fin m → Fin n → ℝ) (hx : ∀ j, ∑ i, x i j = 1)
    (j : Fin n) (i : Fin m) :
    ∑ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) = x i j := by
  have e : ∀ ω : Fin n → Fin m, (∏ k, x (ω k) k) * (if ω j = i then 1 else 0) =
      ∏ k, (x (ω k) k * (if k = j then (if ω k = i then 1 else 0) else 1)) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_prod_fact (fun k l => x l k * (if k = j then (if l = i then 1 else 0) else 1))]
  have e2 : ∀ k, ∑ l, x l k * (if k = j then (if l = i then 1 else 0) else 1) =
      if k = j then x i j else 1 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hx k]
  simp_rw [e2]
  rw [Finset.prod_ite_eq' univ j]
  simp

/-- Expected load of the independent rounding: `E[L_i] = ∑_j p_j x_ij`. -/
theorem expLoad_cert (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (certAlg (m := m)) b p i = ∑ j, p j * certX b p i j := by
  have hx : ∀ j, ∑ i, certX b p i j = 1 := fun j =>
    certFrac_sum hm b _ j.val (extendSeq_pos p hp j.val j.isLt)
  unfold expLoad
  simp_rw [outcomeProb_cert]
  unfold load roundProb
  have e : ∀ ω : Fin n → Fin m, (∏ k, certX b p (ω k) k) *
      ∑ j ∈ univ.filter (fun j => ω j = i), p j =
      ∑ j, p j * ((∏ k, certX b p (ω k) k) * (if ω j = i then 1 else 0)) := by
    intro ω
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, sum_prod_marg _ hx j i]

theorem certAlg_machineMonotone (hm : 0 < m) : MachineMonotone (certAlg (m := m)) := by
  intro n p hp b hb i σ σ' hσ hσσ'
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  set β := Function.update b i σ with hβdef
  set β' := Function.update b i σ' with hβ'def
  have hβ : ∀ k, 0 < β k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β, hσ]
    · simp [β, hk, hb k]
  have hβ' : ∀ k, 0 < β' k := by
    intro k; by_cases hk : k = i
    · subst hk; simp [β', hσ']
    · simp [β', hk, hb k]
  rw [expLoad_cert hm β p hp i, expLoad_cert hm β' p hp i]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j).le
  unfold certX
  have hle : ex β i ≤ ex β' i := by
    unfold ex; simp only [β, β', Function.update_self]
    exact Int.log_mono_right hσ hσσ'
  apply certFrac_machine_mono hm β β' hβ hβ' i (ex β' i - ex β i) (by omega) (by ring)
  · intro k hk; simp [ex, β, β', hk]
  · intro l hl; exact extendSeq_pos p hp l (by omega)

theorem certAlg_jobMonotone (hm : 0 < m) : JobMonotone (certAlg (m := m)) := by
  intro b hb j pre hpre past t t' ht htt'
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  set q := extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ) with hq
  set q' := extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ) with hq'
  have hqj : q j = t := extendSeq_snoc_last pre t
  have hq'j : q' j = t' := extendSeq_snoc_last pre t'
  have hqq : ∀ l < j, q l = q' l := by
    intro l hl; rw [hq, hq', extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl]
  have hut : ∀ (r : ℝ) (qq : ℕ → ℝ), qq = extendSeq (Fin.snoc pre r : Fin (j + 1) → ℝ) →
      0 < r → unitTime (certAlg (m := m)) b j pre past r =
        (∑ i ∈ fsT b (thr b qq j), (2 : ℝ) ^ ex b i / b i) / capT b (thr b qq j) := by
    intro r qq hqq' hr
    have hqqj : qq j = r := by rw [hqq']; exact extendSeq_snoc_last pre r
    unfold unitTime certAlg
    simp only
    rw [← hqq']
    simp_rw [certFrac_eq b qq j (by rw [hqqj]; exact hr)]
    have e : ∀ x : Fin m, (if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / capT b (thr b qq j)
        else 0) / b x = if thr b qq j ≤ ex b x then (2 : ℝ) ^ ex b x / b x / capT b (thr b qq j)
        else 0 := by
      intro x; split_ifs
      · rw [div_div, div_div, mul_comm]
      · simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_div]
    rfl
  rw [hut t' q' hq' ht', hut t q hq ht]
  apply avg_anti b hb
  · unfold thr
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, if_false]
      rw [certZ_congr b q q' j hqq, hqj, hq'j]
      have := Int.clog_mono_right (b := 2) ht htt'
      omega
  · exact capT_pos hm b _ (thr_le_top b q' j)

/-! ## OPT facts -/

theorem le_makespan' (C : Fin m → ℝ) (i : Fin m) : C i ≤ makespan C :=
  le_ciSup (Finite.bddAbove_range C) i

theorem makespan_le' (hm : 0 < m) (C : Fin m → ℝ) (B : ℝ) (h : ∀ i, C i ≤ B) :
    makespan C ≤ B := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ciSup_le h

theorem opt_attained (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) :
    ∃ A : Fin n → Fin m, makespan (completion s p A) = optMakespan s p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciInf_of_finite

theorem sum_eq_sum_load {n : ℕ} (p : Fin n → ℝ) (A : Fin n → Fin m) :
    ∑ j, p j = ∑ i, load p A i := by
  unfold load
  rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := p)]

theorem load_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (A : Fin n → Fin m) (hA : makespan (completion s p A) = optMakespan s p) (i : Fin m) :
    load p A i ≤ s i * optMakespan s p := by
  have h := le_makespan' (completion s p A) i
  have e : completion s p A i = load p A i / s i := rfl
  rw [e, hA, div_le_iff₀ (hs i)] at h
  linarith

theorem size_le_opt (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (A : Fin n → Fin m)
    (hA : makespan (completion s p A) = optMakespan s p) (j : Fin n) :
    p j ≤ s (A j) * optMakespan s p := by
  refine le_trans ?_ (load_le_opt hm s p hs A hA (A j))
  unfold load
  exact Finset.single_le_sum (f := p) (fun l _ => (hp l).le) (by simp)

theorem opt_nonneg (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) : 0 ≤ optMakespan s p := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [← hA]
  refine le_trans ?_ (le_makespan' _ ⟨0, hm⟩)
  unfold completion load
  exact div_nonneg (Finset.sum_nonneg (fun j _ => (hp j).le)) (hs _).le

theorem sum_le_opt_mul (hm : 0 < m) {n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) : ∑ j, p j ≤ optMakespan s p * ∑ i, s i := by
  obtain ⟨A, hA⟩ := opt_attained hm s p
  rw [sum_eq_sum_load p A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := load_le_opt hm s p hs A hA i
  linarith

/-- Sums over `ℕ`-indices below `n` of `extendSeq p` are sums over `Fin n`. -/
theorem sum_extendSeq {n : ℕ} (p : Fin n → ℝ) (T : Finset ℕ) (hT : T ⊆ range n) :
    ∑ l ∈ T, extendSeq p l = ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ T), p l := by
  have hmap : (univ.filter (fun l : Fin n => l.val ∈ T)).map Fin.valEmbedding = T := by
    ext l
    simp only [Finset.mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hl
      exact ⟨⟨l, mem_range.mp (hT hl)⟩, hl, rfl⟩
  conv_lhs => rw [← hmap]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro l _
  simp [extendSeq, l.isLt]

/-- Every schedule of makespan at most `T/2` passes the certificate test. -/
theorem certOK_of_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : j ≤ n) (T : ℝ)
    (hT : 2 * optMakespan b p ≤ T) : certOK b (extendSeq p) j T := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  set OPT := optMakespan b p with hOPT
  have hOPT0 : 0 ≤ OPT := opt_nonneg hm b p hb hp
  have hsz : ∀ l : Fin n, p l < (2 : ℝ) ^ (ex b (A l) + 1) * OPT ∨ p l ≤ 0 := by
    intro l
    have h1 := size_le_opt hm b p hb hp A hA l
    rw [← hOPT] at h1
    rcases lt_or_eq_of_le hOPT0 with h | h
    · left
      calc p l ≤ b (A l) * OPT := h1
        _ < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := mul_lt_mul_of_pos_right (b_lt b _) h
    · right; rw [← h] at h1; simpa using h1
  have hE : ∀ i, (2 : ℝ) ^ (ex b i + 1) ≤ (2 : ℝ) ^ (topEx b + 1) := fun i =>
    (zpow_le_zpow_iff' _ _).mpr (by have := ex_le_top b hb i; omega)
  have hg1 : groupSpeed b 1 = (2 : ℝ) ^ topEx b := by rw [groupSpeed_eq]; simp
  refine ⟨?_, ?_⟩
  · intro l hl
    have hln : l < n := by omega
    have e : extendSeq p l = p ⟨l, hln⟩ := by simp [extendSeq, hln]
    rw [e, hg1]
    rcases hsz ⟨l, hln⟩ with h | h
    · have : (2 : ℝ) ^ (ex b (A ⟨l, hln⟩) + 1) * OPT ≤ (2 : ℝ) ^ (topEx b + 1) * OPT :=
        mul_le_mul_of_nonneg_right (hE _) hOPT0
      have e2 : (2 : ℝ) ^ (topEx b + 1) * OPT = (2 : ℝ) ^ topEx b * (2 * OPT) := by
        rw [zpow_add_one₀ (by norm_num)]; ring
      have : (2 : ℝ) ^ topEx b * (2 * OPT) ≤ (2 : ℝ) ^ topEx b * T :=
        mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
      linarith
    · have := hp ⟨l, hln⟩; linarith
  · intro k hk1 hkK
    set S := (range j).filter (fun l => groupSpeed b (k + 1) * T < extendSeq p l) with hS
    have hSsub : S ⊆ range n := fun l hl => by
      simp only [hS, mem_filter, mem_range] at hl; exact mem_range.mpr (by omega)
    rw [sum_extendSeq p S hSsub]
    -- every such job sits on a machine of `M_[k]` in the optimal schedule
    have hmaps : ∀ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), A l ∈ feasibleSet b k := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and, hS, mem_range] at hl
      have hlt := hl.2
      have e : extendSeq p l.val = p l := by simp [extendSeq, l.isLt]
      rw [e] at hlt
      rw [mem_feasibleSet]
      rcases hsz l with h | h
      · have hg : groupSpeed b (k + 1) * T ≥ (2 : ℝ) ^ (topEx b - k + 1) * OPT := by
          rw [groupSpeed_eq]
          have : (2 : ℝ) ^ (topEx b - k + 1) * OPT = (2 : ℝ) ^ (topEx b - k) * (2 * OPT) := by
            rw [zpow_add_one₀ (by norm_num)]; ring
          rw [this]
          have e3 : (((k + 1 - 1 : ℕ)) : ℤ) = k := by simp
          rw [e3]
          exact mul_le_mul_of_nonneg_left hT (two_zpow_pos' _).le
        have hlt2 : (2 : ℝ) ^ (topEx b - k + 1) * OPT < (2 : ℝ) ^ (ex b (A l) + 1) * OPT := by
          linarith
        have hOPTpos : 0 < OPT := by
          by_contra hc
          have : OPT = 0 := le_antisymm (not_lt.mp hc) hOPT0
          rw [this] at hlt2; simp at hlt2
        have := (zpow_lt_zpow_iff' _ _).mp (lt_of_mul_lt_mul_right hlt2 hOPTpos.le)
        omega
      · have := hp l; linarith
    calc ∑ l ∈ univ.filter (fun l : Fin n => l.val ∈ S), p l
        = ∑ i ∈ feasibleSet b k, ∑ l ∈ (univ.filter (fun l : Fin n => l.val ∈ S)).filter
            (fun l => A l = i), p l :=
          (Finset.sum_fiberwise_of_maps_to hmaps p).symm
      _ ≤ ∑ i ∈ feasibleSet b k, load p A i := by
          apply Finset.sum_le_sum
          intro i _
          unfold load
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl; simp only [mem_filter] at hl ⊢; exact ⟨mem_univ _, hl.2⟩
          · intro l _ _; exact (hp l).le
      _ ≤ ∑ i ∈ feasibleSet b k, (2 : ℝ) ^ ex b i * (2 * OPT) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 := load_le_opt hm b p hb A hA i
          have h2 : b i ≤ 2 * (2 : ℝ) ^ ex b i := by
            have := b_lt b i; rw [zpow_add_one₀ (by norm_num)] at this; linarith
          nlinarith
      _ = (2 * OPT) * levelCap b k := by
          rw [levelCap_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ T * levelCap b k := mul_le_mul_of_nonneg_right hT (levelCap_nonneg b k)

/-- `Λ_j ≤ 4·OPT`: the least passing exponent is at most `clog₂ (2 OPT)`. -/
theorem certZ_le_opt (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    (2 : ℝ) ^ certZ b (extendSeq p) j < 4 * optMakespan b p := by
  have hn : 0 < n := by omega
  have hOPT : 0 < optMakespan b p := by
    obtain ⟨A, hA⟩ := opt_attained hm b p
    have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
    have := hp ⟨0, hn⟩
    by_contra hc
    have : optMakespan b p ≤ 0 := not_lt.mp hc
    nlinarith [hb (A ⟨0, hn⟩)]
  set z0 := Int.clog 2 (2 * optMakespan b p) with hz0
  have hz0a : 2 * optMakespan b p ≤ (2 : ℝ) ^ z0 := (le_zpow_iff (by positivity) z0).mpr le_rfl
  have hz0b : (2 : ℝ) ^ (z0 - 1) < 2 * optMakespan b p := by
    have := Int.zpow_pred_clog_lt_self (b := 2) (by norm_num) (show 0 < 2 * optMakespan b p by positivity)
    simpa using this
  have hp0 : 0 < extendSeq p 0 := extendSeq_pos p hp 0 hn
  have hle : certZ b (extendSeq p) j ≤ z0 :=
    certZ_le b _ j hj hp0 z0 (certOK_of_opt hm b hb p hp j hjn _ hz0a)
  have : (2 : ℝ) ^ certZ b (extendSeq p) j ≤ (2 : ℝ) ^ z0 := (zpow_le_zpow_iff' _ _).mpr hle
  have e : (2 : ℝ) ^ z0 = 2 * (2 : ℝ) ^ (z0 - 1) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; ring
  linarith

/-! ## Speed-size feasibility -/

theorem thr_low (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) :
    topEx b + 1 - numGroups m ≤ thr b p j := by
  unfold thr; have := numGroups_pos m; split_ifs <;> omega

theorem two_pow_K_le (hm : 0 < m) : (2 : ℝ) ^ ((numGroups m : ℤ) - 1) ≤ m := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have e : (numGroups m : ℤ) - 1 = ((Nat.log 2 m : ℕ) : ℤ) := by unfold numGroups; push_cast; ring
  rw [e, zpow_natCast]
  exact_mod_cast h

theorem opt_pos (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hn : 0 < n) : 0 < optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA ⟨0, hn⟩
  have := hp ⟨0, hn⟩
  by_contra hc
  have : optMakespan b p ≤ 0 := not_lt.mp hc
  nlinarith [hb (A ⟨0, hn⟩)]

theorem size_lt_top (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (j : Fin n) :
    p j < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := by
  obtain ⟨A, hA⟩ := opt_attained hm b p
  have h1 := size_le_opt hm b p hb hp A hA j
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  have h2 : b (A j) ≤ ⨆ i, b i := le_sup_b b _
  have h3 := sup_lt b
  calc p j ≤ b (A j) * optMakespan b p := h1
    _ ≤ (⨆ i, b i) * optMakespan b p := mul_le_mul_of_nonneg_right h2 hO.le
    _ < (2 : ℝ) ^ (topEx b + 1) * optMakespan b p := mul_lt_mul_of_pos_right h3 hO

theorem certX_ssf (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) :
    SpeedSizeFeasible 8 b p (certX b p) (optMakespan b p) := by
  intro i j hx
  have hpj : 0 < extendSeq p j.val := extendSeq_pos p hp j.val j.isLt
  unfold certX at hx
  rw [certFrac_eq b _ _ hpj] at hx
  have hin : thr b (extendSeq p) j.val ≤ ex b i := by
    by_contra hc; rw [if_neg hc] at hx; exact lt_irrefl _ hx
  have hlow := thr_low b (extendSeq p) j.val
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hO := opt_pos hm b hb p hp (Fin.pos_iff_nonempty.mpr ⟨j⟩)
  set E := topEx b
  set K := numGroups m
  have hbi : (2 : ℝ) ^ ex b i ≤ b i := two_ex_le b hb i
  constructor
  · have hsz : p j < (2 : ℝ) ^ (E + 1) * optMakespan b p := size_lt_top hm b hb p hp j
    by_cases hEi : E ≤ ex b i
    · have h5 : (2 : ℝ) ^ (E + 1) ≤ 2 * b i := by
        rw [zpow_add_one₀ (by norm_num)]
        have := (zpow_le_zpow_iff' _ _).mpr hEi
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hO.le
      nlinarith [hb i]
    · -- the job is not super-large: `clog p_j - z_j ≤ ex i`
      have hj0 : j.val ≠ 0 := by
        intro h0; unfold thr at hin; rw [if_pos h0] at hin; exact hEi hin
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hth : Int.clog 2 (extendSeq p j.val) - certZ b (extendSeq p) j.val ≤ ex b i := by
        unfold thr at hin; rw [if_neg hj0] at hin; push Not at hEi; omega
      have h1 : extendSeq p j.val ≤ (2 : ℝ) ^ (ex b i + certZ b (extendSeq p) j.val) :=
        (le_zpow_iff hpj _).mpr (by omega)
      have h2 := certZ_le_opt hm b hb p hp j.val hjpos j.isLt.le
      have e : extendSeq p j.val = p j := by simp [extendSeq, j.isLt]
      rw [e, zpow_add₀ (by norm_num)] at h1
      have h3 : (2 : ℝ) ^ ex b i * (2 : ℝ) ^ certZ b (extendSeq p) j.val ≤
          b i * (4 * optMakespan b p) :=
        mul_le_mul hbi h2.le (two_zpow_pos' _).le (hb i).le
      nlinarith
  · have h1 : (⨆ i', b i') < (2 : ℝ) ^ (E + 1) := sup_lt b
    have h2 : (2 : ℝ) ^ (E + 1 - K) ≤ (2 : ℝ) ^ ex b i :=
      (zpow_le_zpow_iff' _ _).mpr (le_trans hlow hin)
    have h3 := two_pow_K_le hm
    have e : (2 : ℝ) ^ (E + 1) = (2 : ℝ) ^ (E + 1 - K) * (2 : ℝ) ^ ((K : ℤ) - 1) * 2 := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add_one₀ (by norm_num)]; congr 1; ring
    rw [div_le_iff₀ (by positivity)]
    have h4 : (2 : ℝ) ^ (E + 1) ≤ (2 : ℝ) ^ ex b i * m * 2 := by
      rw [e]
      have := two_zpow_pos' (E + 1 - K)
      have := two_zpow_pos' ((K : ℤ) - 1)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hbi hmr.le
    have h6 : 0 ≤ b i * m := by have := hb i; positivity
    have h7 : b i * (8 * m) = 8 * (b i * m) := by ring
    have h8 : (2 : ℝ) ^ ex b i * ↑m * 2 = 2 * ((2 : ℝ) ^ ex b i * ↑m) := by ring
    rw [h7]; rw [h8] at h4
    linarith

end CMProof


open OnlineSelfishLB Finset

namespace CMProof

variable {m : ℕ}

/-! ## Levels as thresholds on the reported size -/

theorem groupSpeed_anti (b : Fin m → ℝ) (k k' : ℕ) (h : k ≤ k') :
    groupSpeed b k' ≤ groupSpeed b k := by
  rw [groupSpeed_eq, groupSpeed_eq, zpow_le_zpow_iff']; omega

/-- For `t > 0`, `Λ ≥ 0` and `2 ≤ k ≤ K`: `k ≤ k(t)` iff `t ≤ r_k Λ`. -/
theorem le_jobLevel_iff (b : Fin m → ℝ) (lam t : ℝ) (hlam : 0 ≤ lam) (k : ℕ) (hk : 2 ≤ k)
    (hkK : k ≤ numGroups m) : k ≤ jobLevel b lam t ↔ t ≤ groupSpeed b k * lam := by
  unfold jobLevel
  constructor
  · intro h
    have hG : k ≤ Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m) := by
      rcases le_total 1 (Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m))
        with h1 | h1
      · rwa [max_eq_right h1] at h
      · rw [max_eq_left h1] at h; omega
    have hspec := Nat.findGreatest_spec (P := fun k => t ≤ groupSpeed b k * lam)
      (m := k) (n := numGroups m) hkK
    by_contra hc
    have hne : Nat.findGreatest (fun k => t ≤ groupSpeed b k * lam) (numGroups m) ≠ 0 := by
      omega
    have hs := Nat.findGreatest_spec (P := fun k => t ≤ groupSpeed b k * lam)
      (Nat.findGreatest_le (numGroups m)) (Nat.findGreatest_eq_zero_iff.not.mp hne |> fun _ => by
        exact (Nat.findGreatest_eq_iff.mp rfl).2.1 hne)
    apply hc
    exact le_trans hs (mul_le_mul_of_nonneg_right (groupSpeed_anti b _ _ hG) hlam)
  · intro h
    exact le_trans (Nat.le_findGreatest hkK h) (le_max_right _ _)


/-- The value `V_k = (∑_{i ∈ M_[k]} s̄_i / b_i) / S_k` of the unit processing time at level `k`. -/
noncomputable def lvV (b : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ feasibleSet b k, roundSpeed (b i) / b i) / levelCap b k

theorem certLam_snoc {j : ℕ} (b : Fin m → ℝ) (pre : Fin j → ℝ) (t t' : ℝ) :
    certLam b (extendSeq (Fin.snoc pre t : Fin (j + 1) → ℝ)) j =
      certLam b (extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ)) j := by
  unfold certLam
  rw [certZ_congr b _ (extendSeq (Fin.snoc pre t' : Fin (j + 1) → ℝ)) j
    (fun l hl => by rw [extendSeq_snoc_lt pre t l hl, extendSeq_snoc_lt pre t' l hl])]

theorem sum_propShare_div (b : Fin m → ℝ) (S : Finset (Fin m)) :
    ∑ i, propShare (fun x => x) b S i / b i =
      (∑ i ∈ S, roundSpeed (b i) / b i) / ∑ t ∈ S, roundSpeed (b t) := by
  unfold propShare
  have e : ∀ x : Fin m, (if x ∈ S then roundSpeed (b x) / ∑ t ∈ S, roundSpeed (b t) else 0) / b x
      = if x ∈ S then roundSpeed (b x) / b x / ∑ t ∈ S, roundSpeed (b t) else 0 := by
    intro x; split_ifs
    · rw [div_div, div_div, mul_comm]
    · simp
  simp_rw [e]
  rw [← Finset.sum_filter, Finset.sum_div, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The unit processing time of job `j` reporting `t`: `V_{k(t)}` with `Λ_j` fixed. -/
theorem unitTime_cert {j : ℕ} (b : Fin m → ℝ) (pre : Fin j → ℝ) (past : Fin j → Fin m)
    (t t0 : ℝ) :
    unitTime (certAlg (m := m)) b j pre past t =
      lvV b (jobLevel b (certLam b (extendSeq (Fin.snoc pre t0 : Fin (j + 1) → ℝ)) j) t) := by
  unfold unitTime certAlg certFrac
  simp only
  rw [extendSeq_snoc_last, certLam_snoc b pre t t0, sum_propShare_div]
  rfl

/-- `V_{k(t)} = V_1 + ∑_{k=2}^{K} (V_k − V_{k−1}) [t ≤ r_k Λ]` for `t > 0`, `Λ ≥ 0`. -/
theorem lvV_level (b : Fin m → ℝ) (lam t : ℝ) (hlam : 0 ≤ lam) :
    lvV b (jobLevel b lam t) = lvV b 1 + ∑ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) := by
  have hL1 : 1 ≤ jobLevel b lam t := le_max_left _ _
  have hLK : jobLevel b lam t ≤ numGroups m := by
    unfold jobLevel
    exact max_le (numGroups_pos m) (Nat.findGreatest_le _)
  have e : ∀ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) =
      (if k ≤ jobLevel b lam t then lvV b k - lvV b (k - 1) else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := le_jobLevel_iff b lam t hlam k hk.1 hk.2
    split_ifs <;> tauto
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  have hf : (Finset.Icc 2 (numGroups m)).filter (fun k => k ≤ jobLevel b lam t) =
      Finset.Icc 2 (jobLevel b lam t) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf]
  generalize jobLevel b lam t = L at hL1 hLK ⊢
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0; simp
    · rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ← ih h0 (by omega)]
      simp

/-- `∫_0^p [t ≤ a] dt = min p a` for `p, a ≥ 0`. -/
theorem integral_ind_le (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..p, (if t ≤ a then (1 : ℝ) else 0) = min p a := by
  have e : (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) = Set.indicator (Set.Iic a) 1 := by
    ext t; simp [Set.indicator, Set.mem_Iic]
  rw [e, intervalIntegral.integral_of_le hp, MeasureTheory.integral_indicator_one measurableSet_Iic]
  rw [MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic a ∩ Set.Ioc 0 p = Set.Ioc 0 (min p a) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
  rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by simp [hp, ha])]
  ring

theorem ind_intervalIntegrable (a x y : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t ≤ a then (1 : ℝ) else 0) MeasureTheory.volume x y := by
  apply Antitone.intervalIntegrable
  intro u v huv
  simp only
  split_ifs with h1 h2 <;> (try push_neg at *) <;> first | linarith | norm_num

/-- `∫_0^p V_{k(t)} dt = p V_1 + ∑_{k=2}^{K} (V_k − V_{k−1}) min(p, r_k Λ)`. -/
theorem integral_lvV (b : Fin m → ℝ) (lam p : ℝ) (hlam : 0 ≤ lam) (hp : 0 ≤ p) :
    ∫ t in (0 : ℝ)..p, lvV b (jobLevel b lam t) =
      p * lvV b 1 + ∑ k ∈ Finset.Icc 2 (numGroups m),
        (lvV b k - lvV b (k - 1)) * min p (groupSpeed b k * lam) := by
  simp_rw [lvV_level b lam _ hlam]
  have e : ∀ t : ℝ, ∑ k ∈ Finset.Icc 2 (numGroups m),
      (if t ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0) =
      ∑ k ∈ Finset.Icc 2 (numGroups m),
        (lvV b k - lvV b (k - 1)) * (if t ≤ groupSpeed b k * lam then (1 : ℝ) else 0) := by
    intro t; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  simp_rw [e]
  have hg : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.Icc 2 (numGroups m),
      (lvV b k - lvV b (k - 1)) * (if t ≤ groupSpeed b k * lam then (1 : ℝ) else 0))
      MeasureTheory.volume 0 p := by
    have := IntervalIntegrable.sum (Finset.Icc 2 (numGroups m))
      (fun k _ => (ind_intervalIntegrable (groupSpeed b k * lam) 0 p).const_mul
        (lvV b k - lvV b (k - 1)))
    rw [Finset.sum_fn] at this; exact this
  rw [intervalIntegral.integral_add intervalIntegrable_const hg,
    intervalIntegral.integral_finsetSum (fun k _ => (ind_intervalIntegrable _ _ _).const_mul _)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_zero]
  rw [mul_comm p]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_ind_le p _ hp (mul_nonneg (groupSpeed_pos b k).le hlam)]

theorem certLam_nonneg (b : Fin m → ℝ) (p : ℕ → ℝ) (j : ℕ) : 0 ≤ certLam b p j := by
  unfold certLam; split_ifs
  · exact le_rfl
  · exact (two_zpow_pos' _).le

/-- **Closed form of the Myerson fee of `certAlg`** (Lemma 18's formula evaluated):
`Q_j = −∑_i C_i x_ij + ∑_{k=2}^{K} [r_k Λ_j < p_j] (V_k − V_{k−1}) r_k Λ_j`. -/
theorem myersonFee_cert (b : Fin m → ℝ) (j : ℕ) (pre' : Fin (j + 1) → ℝ)
    (past : Fin j → Fin m) (hp : 0 < pre' (Fin.last j)) :
    myersonFee (certAlg (m := m)) b j pre' past =
      -(∑ i, curCompletion b (Fin.init pre') past i * certFrac b (extendSeq pre') j i) +
        ∑ k ∈ Finset.Icc 2 (numGroups m),
          (if groupSpeed b k * certLam b (extendSeq pre') j < pre' (Fin.last j) then
            (lvV b k - lvV b (k - 1)) * (groupSpeed b k * certLam b (extendSeq pre') j)
          else 0) := by
  set p := pre' (Fin.last j) with hpdef
  set lam := certLam b (extendSeq pre') j with hlam
  have hsnoc : (Fin.snoc (Fin.init pre') p : Fin (j + 1) → ℝ) = pre' := Fin.snoc_init_self pre'
  have hU : ∀ t, unitTime (certAlg (m := m)) b j (Fin.init pre') past t =
      lvV b (jobLevel b lam t) := by
    intro t
    rw [unitTime_cert b (Fin.init pre') past t p, hsnoc]
  have hl0 : 0 ≤ lam := certLam_nonneg _ _ _
  unfold myersonFee
  rw [← hpdef, hsnoc]
  simp_rw [hU]
  rw [integral_lvV b lam p hl0 hp.le, lvV_level b lam p hl0]
  have hA : ∀ i, (certAlg (m := m)).alloc b j pre' past i = certFrac b (extendSeq pre') j i :=
    fun i => rfl
  simp only [hA]
  have e : ∀ k ∈ Finset.Icc 2 (numGroups m),
      (if groupSpeed b k * lam < p then
        (lvV b k - lvV b (k - 1)) * (groupSpeed b k * lam) else 0) =
      -(p * (if p ≤ groupSpeed b k * lam then lvV b k - lvV b (k - 1) else 0)) +
        (lvV b k - lvV b (k - 1)) * min p (groupSpeed b k * lam) := by
    intro k _
    split_ifs with h1 h2 h2
    · linarith
    · rw [min_eq_right h1.le]; ring
    · rw [min_eq_left h2]; ring
    · push_neg at h1 h2; linarith
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-! ## Machine payments: the Archer–Tardos integral as a finite sum -/

/-- `certFrac` depends on the speeds only through the exponents of the rounded speeds. -/
theorem certFrac_ex_congr (hm : 0 < m) (b b' : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hb' : ∀ i, 0 < b' i) (hex : ∀ i, ex b i = ex b' i) (p : ℕ → ℝ) (j : ℕ)
    (hp : ∀ l ≤ j, 0 < p l) : certFrac b p j = certFrac b' p j := by
  have hE : topEx b = topEx b' := le_antisymm
    (topEx_mono hm b b' hb' (fun i => (hex i).le)) (topEx_mono hm b' b hb (fun i => (hex i).ge))
  have hthr : thr b p j = thr b' p j := by
    unfold thr
    by_cases hj : j = 0
    · simp [hj, hE]
    · simp only [hj, if_false]
      have hz : certZ b p j = certZ b' p j := le_antisymm
        (certZ_dom hm b' b hb' hb (fun i => (hex i).ge) p j (by omega)
          (fun l hl => hp l hl.le))
        (certZ_dom hm b b' hb hb' (fun i => (hex i).le) p j (by omega)
          (fun l hl => hp l hl.le))
      rw [hz, hE]
  have hcap : ∀ θ, capT b θ = capT b' θ := by
    intro θ; unfold capT fsT; simp only [hex]
  ext i
  rw [certFrac_eq b p j (hp j le_rfl), certFrac_eq b' p j (hp j le_rfl), hthr, hcap, hex]

theorem ex_update_self (b : Fin m → ℝ) (i : Fin m) (x : ℝ) :
    ex (Function.update b i x) i = Int.log 2 x := by
  simp [ex]

theorem ex_update_ne (b : Fin m → ℝ) (i k : Fin m) (x : ℝ) (h : k ≠ i) :
    ex (Function.update b i x) k = ex b k := by
  simp [ex, h]

theorem update_pos (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (i : Fin m) (x : ℝ) (hx : 0 < x) :
    ∀ k, 0 < Function.update b i x k := by
  intro k; by_cases hk : k = i
  · subst hk; simp [hx]
  · simp [hk, hb k]

/-- `L(u) = L(2^{⌈log₂ u⌉})`: the expected load is constant on the dyadic pieces `(2^{a−1}, 2^a]`. -/
theorem atLoad_round (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (i : Fin m) (u : ℝ) (hu : 0 < u) :
    atLoad (certAlg (m := m)) b p i u = atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ Int.clog 2 u) := by
  unfold atLoad
  have h1 := update_pos b hb i (1 / u) (by positivity)
  have h2 := update_pos b hb i (1 / (2 : ℝ) ^ Int.clog 2 u) (by positivity)
  rw [expLoad_cert hm _ p hp, expLoad_cert hm _ p hp]
  apply Finset.sum_congr rfl
  intro j _
  unfold certX
  rw [certFrac_ex_congr hm _ _ h1 h2 _ _ j.val (fun l hl => extendSeq_pos p hp l (by omega))]
  intro k
  by_cases hk : k = i
  · subst hk
    have hc : Int.clog 2 ((2 : ℝ) ^ Int.clog 2 u) = Int.clog 2 u := by
      have := Int.clog_zpow (R := ℝ) (b := 2) (by norm_num) (Int.clog 2 u)
      simpa using this
    rw [ex_update_self, ex_update_self, one_div, one_div, Int.log_inv, Int.log_inv, hc]
  · rw [ex_update_ne _ _ _ _ hk, ex_update_ne _ _ _ _ hk]

theorem clog_eq_of (a : ℤ) (u : ℝ) (hu : 0 < u) (h1 : (2 : ℝ) ^ (a - 1) < u)
    (h2 : u ≤ (2 : ℝ) ^ a) : Int.clog 2 u = a := by
  have e1 := (le_zpow_iff hu a).mp h2
  have e2 : ¬ Int.clog 2 u ≤ a - 1 := fun h => (not_le.mpr h1) ((le_zpow_iff hu _).mpr h)
  omega

/-- `L` is antitone in the cost-per-unit variable `u` (machine-side monotonicity). -/
theorem atLoad_antitoneOn (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    AntitoneOn (atLoad (certAlg (m := m)) b p i) (Set.Ioi 0) := by
  intro u hu v hv huv
  unfold atLoad
  have hu' : (0 : ℝ) < u := hu
  have hv' : (0 : ℝ) < v := hv
  have := certAlg_machineMonotone hm n p hp b hb i (1 / v) (1 / u) (by positivity)
    (one_div_le_one_div_of_le hu' huv)
  exact this

theorem atLoad_intervalIntegrable (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (atLoad (certAlg (m := m)) b p i) MeasureTheory.volume x y := by
  apply AntitoneOn.intervalIntegrable
  apply (atLoad_antitoneOn hm b hb p hp i).mono
  intro t ht
  rw [Set.mem_uIcc] at ht
  simp only [Set.mem_Ioi]
  rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- On a dyadic piece `2^{a−1} ≤ x ≤ y ≤ 2^a`: `∫_x^y L = L(2^a) (y − x)`. -/
theorem integral_atLoad_piece (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (a : ℤ) (x y : ℝ)
    (hx : (2 : ℝ) ^ (a - 1) ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 : ℝ) ^ a) :
    ∫ u in x..y, atLoad (certAlg (m := m)) b p i u =
      atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ a) * (y - x) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (a - 1) := two_zpow_pos' _
  rw [intervalIntegral.integral_congr_ae (g := fun _ => atLoad (certAlg (m := m)) b p i
    ((2 : ℝ) ^ a))]
  · simp [mul_comm]
  · refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Set.uIoc_of_le hxy] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [atLoad_round hm b hb p hp i u hu0, clog_eq_of a u hu0 (by linarith [hu.1])
      (le_trans hu.2 hy)]

theorem lt_zpow_of_lt_clog (c : ℝ) (hc : 0 < c) (k : ℤ) (h : k < Int.clog 2 c) :
    (2 : ℝ) ^ k < c := by
  by_contra h'
  push_neg at h'
  have := (le_zpow_iff hc k).mp h'
  omega

/-- `∫_1^c L` as a finite sum over the dyadic pieces between `1` and `c`. -/
theorem integral_atLoad (hm : 0 < m) {n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (c : ℝ) (hc : 0 < c) :
    ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
      if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ ((k : ℤ) + 1)) *
            (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          atLoad (certAlg (m := m)) b p i ((2 : ℝ) ^ (-(k : ℤ))) *
            ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1))) := by
  have hcl := (le_zpow_iff hc (Int.clog 2 c)).mpr le_rfl
  split_ifs with h1
  · have hA : 0 ≤ Int.clog 2 c := by
      by_contra hneg
      push_neg at hneg
      have h2 : (2 : ℝ) ^ Int.clog 2 c ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h2
      linarith
    set A := (Int.clog 2 c).toNat with hAdef
    have hAA : (A : ℤ) = Int.clog 2 c := Int.toNat_of_nonneg hA
    let a : ℕ → ℝ := fun k => min c ((2 : ℝ) ^ (k : ℤ))
    have ha0 : a 0 = 1 := by simp [a, h1]
    have haA : a A = c := by simp only [a]; rw [hAA]; exact min_eq_left hcl
    have hak : ∀ k < A, a k = (2 : ℝ) ^ (k : ℤ) := by
      intro k hk
      exact min_eq_right (lt_zpow_of_lt_clog c hc k (by omega)).le
    have hint : ∀ k < A, IntervalIntegrable (atLoad (certAlg (m := m)) b p i)
        MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply atLoad_intervalIntegrable hm b hb p hp i <;> simp only [a] <;>
        exact lt_min hc (two_zpow_pos' _)
    have hI : ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
        ∫ u in a 0..a A, atLoad (certAlg (m := m)) b p i u := by rw [ha0, haA]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk]
    have e : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
    simp only [a]
    rw [e]
    apply integral_atLoad_piece hm b hb p hp i ((k : ℤ) + 1)
    · simp
    · exact le_min (lt_zpow_of_lt_clog c hc k (by omega)).le
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact min_le_right _ _
  · push_neg at h1
    have hA : Int.clog 2 c ≤ 0 := (le_zpow_iff hc 0).mp (by simpa using h1.le)
    set N := (1 - Int.clog 2 c).toNat with hNdef
    have hNN : (N : ℤ) = 1 - Int.clog 2 c := Int.toNat_of_nonneg (by omega)
    let a : ℕ → ℝ := fun k => max c ((2 : ℝ) ^ (-(k : ℤ)))
    have ha0 : a 0 = 1 := by simp [a, h1.le]
    have haN : a N = c := by
      simp only [a]; rw [hNN]
      apply max_eq_left
      have := lt_zpow_of_lt_clog c hc (Int.clog 2 c - 1) (by omega)
      have e : -(1 - Int.clog 2 c) = Int.clog 2 c - 1 := by ring
      rw [e]; exact this.le
    have hak : ∀ k < N, a k = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k hk
      exact max_eq_right ((le_zpow_iff hc _).mpr (by omega))
    have hint : ∀ k < N, IntervalIntegrable (atLoad (certAlg (m := m)) b p i)
        MeasureTheory.volume (a k) (a (k + 1)) := by
      intro k _
      apply atLoad_intervalIntegrable hm b hb p hp i <;> simp only [a] <;>
        exact lt_max_of_lt_left hc
    have hI : ∫ u in (1 : ℝ)..c, atLoad (certAlg (m := m)) b p i u =
        ∫ u in a 0..a N, atLoad (certAlg (m := m)) b p i u := by rw [ha0, haN]
    rw [hI, ← intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hak k hk, intervalIntegral.integral_symm]
    have e : (-(((k + 1 : ℕ) : ℤ))) = -(k : ℤ) - 1 := by push_cast; ring
    simp only [a]
    rw [e]
    congr 1
    apply integral_atLoad_piece hm b hb p hp i (-(k : ℤ))
    · exact le_max_right _ _
    · exact max_le ((le_zpow_iff hc _).mpr (by omega))
        (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact le_rfl

/-- Published form: closed form of the job fee of `certMech`. -/
theorem fee_closed_pub {m : ℕ} (b : Fin m → ℝ) (j : ℕ) (pre' : Fin (j + 1) → ℝ)
    (past : Fin j → Fin m) (hp : 0 < pre' (Fin.last j)) :
    let V : ℕ → ℝ := fun k => (∑ i ∈ feasibleSet b k, roundSpeed (b i) / b i) / levelCap b k
    let lam : ℝ := certLam b (extendSeq pre') j
    (certMech m).fee b j pre' past =
      -(∑ i, curCompletion b (Fin.init pre') past i * certFrac b (extendSeq pre') j i) +
        ∑ k ∈ Finset.Icc 2 (numGroups m),
          (if groupSpeed b k * lam < pre' (Fin.last j) then
            (V k - V (k - 1)) * (groupSpeed b k * lam) else 0) := by
  intro V lam
  exact myersonFee_cert b j pre' past hp

/-- Published form: closed form of the machine payment of `certMech`. -/
theorem pay_closed_pub {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    let L : ℝ → ℝ := fun u => atLoad (certAlg (m := m)) b p i u
    let c : ℝ := 1 / b i
    (certMech m).pay b n p i = c * L c -
      (if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) * (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1)))) := by
  intro L c
  show atPay certAlg b n p i = _
  unfold atPay
  rw [integral_atLoad hm b hb p hp i (1 / b i) (by have := hb i; positivity)]

end CMProof

open OnlineSelfishLB

theorem solution {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    let L : ℝ → ℝ := fun u => atLoad (certAlg (m := m)) b p i u
    let c : ℝ := 1 / b i
    (certMech m).pay b n p i = c * L c -
      (if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) * (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1)))) := by
  exact CMProof.pay_closed_pub hm b hb n p hp i
