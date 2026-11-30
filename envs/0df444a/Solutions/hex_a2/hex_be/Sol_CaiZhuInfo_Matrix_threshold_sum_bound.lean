-- Prove2me | solution 1 for CaiZhuInfo.Matrix.threshold_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:37.8899+00:00
-- url     : https://prove2.me/submissions/9aa42421-64d5-4049-a2bd-ffd52883210c

import Mathlib
import Definitions.hex_75.hex_ed.Def_CaiZhuInfo_Matrix_LayerData

open Real
open CaiZhuInfo.Matrix

namespace CZ_CYC

lemma cd_val {n : ℕ} (s r : Fin n) :
    cycleDistance s r = if s.val ≤ r.val then r.val - s.val else r.val + n - s.val := by
  unfold cycleDistance
  have := r.isLt; have := s.isLt
  split_ifs with h
  · have e : r.val + n - s.val = (r.val - s.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

def cdF {n : ℕ} (s r : Fin n) : Fin n :=
  ⟨cycleDistance s r, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

lemma cdF_inj_left {n : ℕ} (r : Fin n) : Function.Injective (fun s => cdF s r) := by
  intro s s' h
  have h' := congrArg Fin.val h
  simp only [cdF] at h'
  rw [cd_val, cd_val] at h'
  have := r.isLt; have := s.isLt; have := s'.isLt
  ext
  split_ifs at h' <;> omega

lemma cdF_inj_right {n : ℕ} (s : Fin n) : Function.Injective (fun r => cdF s r) := by
  intro r r' h
  have h' := congrArg Fin.val h
  simp only [cdF] at h'
  rw [cd_val, cd_val] at h'
  have := r.isLt; have := s.isLt; have := r'.isLt
  ext
  split_ifs at h' <;> omega

lemma negMulLog_le_gibbs {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ) :
    negMulLog c ≤ c * (-log γ) + γ - c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hγ hc)
    rw [Real.log_div hγ.ne' hc.ne'] at h1
    have h2 : c * (log γ - log c) ≤ c * (γ / c - 1) := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (γ / c - 1) = γ - c := by field_simp
    unfold negMulLog
    nlinarith

lemma gibbs {α : Type} [Fintype α] (c γ : α → ℝ) (hc : ∀ a, 0 ≤ c a)
    (hc1 : ∑ a, c a = 1) (hγ : ∀ a, 0 < γ a) (hγ1 : ∑ a, γ a ≤ 1) :
    ∑ a, negMulLog (c a) ≤ ∑ a, c a * (-log (γ a)) := by
  calc ∑ a, negMulLog (c a) ≤ ∑ a, (c a * (-log (γ a)) + γ a - c a) :=
        Finset.sum_le_sum fun a _ => negMulLog_le_gibbs (hc a) (hγ a)
    _ = ∑ a, c a * (-log (γ a)) + ∑ a, γ a - ∑ a, c a := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- Entropy of a mixture of permuted copies of a distribution is at least its entropy. -/
lemma mix_perm {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (σ : ι → α → α) (hσ : ∀ i, Function.Injective (σ i)) (c : α → ℝ)
    (hc : ∀ j, c j = ∑ i, ∑ a, w i * p a * (if σ i a = j then 1 else 0)) :
    ∑ a, negMulLog (p a) ≤ ∑ j, negMulLog (c j) := by
  let e : ι → α ≃ α := fun i => Equiv.ofBijective (σ i) (hσ i).bijective_of_finite
  have hq : ∀ i j, ∑ a, p a * (if σ i a = j then 1 else 0) = p ((e i).symm j) := by
    intro i j
    have : ∀ a, (σ i a = j) ↔ (a = (e i).symm j) := by
      intro a
      constructor
      · intro h; rw [← h]; exact ((e i).symm_apply_apply a).symm
      · intro h; rw [h]; exact (e i).apply_symm_apply j
    simp_rw [this, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have hcj : ∀ j, c j = ∑ i, w i • p ((e i).symm j) := by
    intro j
    rw [hc j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hq i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hjen : ∀ j, ∑ i, w i * negMulLog (p ((e i).symm j)) ≤ negMulLog (c j) := by
    intro j
    rw [hcj j]
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w)
      (p := fun i => p ((e i).symm j)) (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ici.2 (hp _))
    simpa [smul_eq_mul] using this
  calc ∑ a, negMulLog (p a) = ∑ i, w i * ∑ a, negMulLog (p a) := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ = ∑ i, w i * ∑ j, negMulLog (p ((e i).symm j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        exact (Equiv.sum_comp (e i).symm (fun a => negMulLog (p a))).symm
    _ = ∑ j, ∑ i, w i * negMulLog (p ((e i).symm j)) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, negMulLog (c j) := Finset.sum_le_sum fun j _ => hjen j


lemma sqrt2_facts : 0 < √2 / 2 ∧ √2 / 2 < 1 ∧ log (√2 / 2) = -(log 2 / 2) ∧
    (1 - √2 / 2) ^ 2 * (6 + 4 * √2) = 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := by positivity
  have hlt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by positivity, by linarith, ?_, by nlinarith⟩
  rw [Real.log_div hpos.ne' (by norm_num), Real.log_sqrt (by norm_num)]
  ring

theorem core (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) :
    ∑ s, negMulLog (p s) +
      log (∑ r, (2 : ℝ) ^ (-(∑ s, p s * (cycleDistance s r : ℝ)))) ≤
      log (6 + 4 * √2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set D : Fin n → ℝ := fun r => ∑ s, p s * (cycleDistance s r : ℝ) with hD
  set z : ℝ := ∑ r, (2 : ℝ) ^ (-(D r)) with hz
  have hzpos : 0 < z := Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty
  set ν : Fin n → ℝ := fun r => (2 : ℝ) ^ (-(D r)) / z with hν
  have hν0 : ∀ r, 0 ≤ ν r := fun r => by positivity
  have hν1 : ∑ r, ν r = 1 := by
    simp only [hν]; rw [← Finset.sum_div, ← hz, div_self hzpos.ne']
  set c : Fin n → ℝ := fun j => ∑ s, ∑ r, p s * ν r * (if cdF s r = j then 1 else 0) with hc
  have H1 : ∑ s, negMulLog (p s) ≤ ∑ j, negMulLog (c j) := by
    refine mix_perm ν hν0 hν1 p hp (fun r s => cdF s r) (fun r => cdF_inj_left r) c ?_
    intro j
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have H2 : ∑ r, negMulLog (ν r) ≤ ∑ j, negMulLog (c j) :=
    mix_perm p hp hp1 ν hν0 (fun s r => cdF s r) (fun s => cdF_inj_right s) c (fun j => rfl)
  set EC : ℝ := ∑ r, ν r * D r with hEC
  have Hν : ∑ r, negMulLog (ν r) = log 2 * EC + log z := by
    have : ∀ r, negMulLog (ν r) = log 2 * (ν r * D r) + log z * ν r := by
      intro r
      simp only [negMulLog, hν]
      rw [Real.log_div (by positivity) hzpos.ne', Real.log_rpow (by norm_num)]
      ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν1, mul_one]
  have Hc1 : ∑ j, c j = 1 := by
    simp only [hc]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ j : Fin n, ∑ r, p s * ν r * (if cdF s r = j then (1 : ℝ) else 0) = p s := by
      intro s
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, hν1, mul_one]
    simp_rw [this]; exact hp1
  have Hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ => by
    split_ifs <;> [exact mul_nonneg (mul_nonneg (hp s) (hν0 r)) zero_le_one; simp]
  have HEC : ∑ j, c j * (j.val : ℝ) = EC := by
    simp only [hc, hEC, hD]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ s, ∑ j : Fin n, ∑ r, p s * ν r * (if cdF s r = j then (1 : ℝ) else 0) * (j.val : ℝ) =
        ∑ r, p s * ν r * (cycleDistance s r : ℝ) := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rfl
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨ha0, ha1, hloga, hsq⟩ := sqrt2_facts
  set a : ℝ := √2 / 2
  set γ : Fin n → ℝ := fun j => (1 - a) * a ^ j.val with hγ
  have hγpos : ∀ j, 0 < γ j := fun j => mul_pos (by linarith) (pow_pos ha0 _)
  have hγ1 : ∑ j, γ j ≤ 1 := by
    simp only [hγ]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => a ^ i) n, mul_comm,
      geom_sum_mul_neg]
    have := pow_pos ha0 n; linarith
  have HG := gibbs c γ Hc0 Hc1 hγpos hγ1
  have hlogγ : ∀ j : Fin n, c j * (-log (γ j)) =
      c j * (-log (1 - a)) + (log 2 / 2) * (c j * (j.val : ℝ)) := by
    intro j
    simp only [hγ]
    rw [Real.log_mul (by linarith) (pow_pos ha0 _).ne', Real.log_pow, hloga]
    ring
  simp_rw [hlogγ] at HG
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Hc1, ← Finset.mul_sum, HEC] at HG
  have hlog6 : log (6 + 4 * √2) = -2 * log (1 - a) := by
    have h6 : (6 + 4 * √2) = ((1 - a) ^ 2)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsq)
    rw [h6, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hlog6]
  have : log z = ∑ r, negMulLog (ν r) - log 2 * EC := by rw [Hν]; ring
  rw [this]
  linarith


lemma mass_nonneg {α : Type} (P : PMF α) (a : α) : 0 ≤ mass P a := ENNReal.toReal_nonneg

lemma mass_sum {α : Type} [Fintype α] (P : PMF α) : ∑ a, mass P a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => P.apply_ne_top a)]
  have : ∑ a, P a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional α)]; exact P.tsum_coe
  rw [this]; simp

lemma entropy_eq {α : Type} [Fintype α] (p : α → ℝ) :
    FuchsVdGraaf.entropy p = (∑ a, negMulLog (p a)) / log 2 := by
  unfold FuchsVdGraaf.entropy
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold negMulLog Real.logb
  ring

lemma two_rpow_div_log (x : ℝ) : (2 : ℝ) ^ (x / log 2) = exp x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp


lemma merge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b ≤ negMulLog (a + b) + (a + b) * log 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp
  · have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have e : (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 := by ring
    rw [e] at hc
    have e2 : negMulLog ((a + b) / 2) = (negMulLog (a + b) + (a + b) * log 2) / 2 := by
      unfold negMulLog
      rw [Real.log_div hpos.ne' (by norm_num)]
      ring
    rw [e2] at hc
    linarith

end CZ_CYC

open CZ_CYC in
theorem solution (n : ℕ) (hn : 0 < n) (P : PMF (Fin (n + 1))) :
    (2 : ℝ) ^ (-(n : ℝ)) + (1 / 2 : ℝ) *
      (∑ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) *
        mean P (fun k => if r.val + 1 ≤ k.val then 1 else 0))) ≤
      (8 + 4 * Real.sqrt 2) * (2 : ℝ) ^
        (-finiteEntropy P - mean P (fun k => (k.val : ℝ))) := by
  set p : Fin (n + 1) → ℝ := mass P with hpdef
  have hp : ∀ k, 0 ≤ p k := mass_nonneg P
  have hp1 : ∑ k, p k = 1 := mass_sum P
  set ER : ℝ := ∑ k, p k * (k.val : ℝ) with hER
  set T : Fin n → ℝ := fun r => ∑ k, p k * (if r.val + 1 ≤ k.val then 1 else 0) with hT
  set i0 : Fin n := ⟨0, hn⟩
  set pbar : Fin n → ℝ := fun i => p (Fin.castSucc i) + (if i = i0 then p (Fin.last n) else 0)
    with hpbar
  have hpbar0 : ∀ i, 0 ≤ pbar i := fun i => add_nonneg (hp _) (by split_ifs <;> simp [hp])
  have hpbar1 : ∑ i, pbar i = 1 := by
    simp only [hpbar]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [← hp1, Fin.sum_univ_castSucc]
  -- distances
  have hdist : ∀ r : Fin n, ∑ i, pbar i * (cycleDistance i r : ℝ) =
      (r.val : ℝ) - ER + n * T r := by
    intro r
    have hcd : ∀ i : Fin n, (cycleDistance i r : ℝ) =
        (r.val : ℝ) - (i.val : ℝ) + n * (if r.val + 1 ≤ i.val then 1 else 0) := by
      intro i
      rw [cd_val]
      have := r.isLt; have := i.isLt
      split_ifs with h1 h2 h2
      · omega
      · push_cast [Nat.cast_sub h1]; ring
      · push_cast [show i.val ≤ r.val + n by omega]; ring
      · omega
    have hcd0 : (cycleDistance i0 r : ℝ) = r.val := by
      rw [cd_val]; simp [i0]
    have lhs : ∑ i, pbar i * (cycleDistance i r : ℝ) =
        ∑ i : Fin n, p (Fin.castSucc i) * (cycleDistance i r : ℝ) + p (Fin.last n) * r.val := by
      simp only [hpbar, add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, hcd0]
    have rhs : (r.val : ℝ) - ER + n * T r = ∑ k, p k * ((r.val : ℝ) - (k.val : ℝ) +
        n * (if r.val + 1 ≤ k.val then 1 else 0)) := by
      have : ∀ k, p k * ((r.val : ℝ) - (k.val : ℝ) + n * (if r.val + 1 ≤ k.val then 1 else 0)) =
          (r.val : ℝ) * p k - p k * k.val + n * (p k * (if r.val + 1 ≤ k.val then 1 else 0)) := by
        intro k; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1]
      simp only [hER, hT]; ring
    rw [lhs, rhs, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcd i]; simp
    · simp only [Fin.val_last]
      have : r.val + 1 ≤ n := r.isLt
      simp [this]
  have hcore := core n hn pbar hpbar0 hpbar1
  set Z : ℝ := ∑ r : Fin n, (2 : ℝ) ^ (-(∑ i, pbar i * (cycleDistance i r : ℝ))) with hZ
  have : Nonempty (Fin n) := ⟨i0⟩
  have hZpos : 0 < Z := Finset.sum_pos (fun r _ => by positivity) Finset.univ_nonempty
  set Hn : ℝ := ∑ k, negMulLog (p k) with hHn
  -- merge entropy
  have hmerge : Hn - log 2 ≤ ∑ i, negMulLog (pbar i) := by
    have hsplit : Hn = ∑ i : Fin n, negMulLog (p (Fin.castSucc i)) + negMulLog (p (Fin.last n)) := by
      rw [hHn, Fin.sum_univ_castSucc]
    have hdiff : ∑ i, (negMulLog (pbar i) - negMulLog (p (Fin.castSucc i))) =
        negMulLog (pbar i0) - negMulLog (p (Fin.castSucc i0)) := by
      apply Finset.sum_eq_single i0
      · intro i _ hi; simp [hpbar, hi]
      · simp
    have hpair : p (Fin.castSucc i0) + p (Fin.last n) ≤ 1 := by
      have hne : Fin.castSucc i0 ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp [i0] at this; omega
      rw [← hp1, ← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hp k)
    have hm := merge (p (Fin.castSucc i0)) (p (Fin.last n)) (hp _) (hp _)
    have hpb : pbar i0 = p (Fin.castSucc i0) + p (Fin.last n) := by simp [hpbar]
    rw [Finset.sum_sub_distrib] at hdiff
    have hl2 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [hpb] at hdiff
    nlinarith
  -- bound on Z
  have hZb : Z ≤ 2 * (6 + 4 * √2) * exp (-Hn) := by
    have h6 : (0 : ℝ) < 6 + 4 * √2 := by positivity
    have hlog : log Z ≤ log (6 + 4 * √2) + log 2 + -Hn := by linarith
    calc Z = exp (log Z) := (Real.exp_log hZpos).symm
      _ ≤ exp (log (6 + 4 * √2) + log 2 + -Hn) := Real.exp_le_exp.2 hlog
      _ = 2 * (6 + 4 * √2) * exp (-Hn) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log h6, Real.exp_log (by norm_num)]; ring
  -- endpoint bound
  have hend : Hn ≤ log 2 * ((n : ℝ) + 1 - ER) := by
    set γ : Fin (n + 1) → ℝ := fun k => (1 / 2 : ℝ) ^ (n - k.val + 1) with hγ
    have hγpos : ∀ k, 0 < γ k := fun k => by positivity
    have hγ1 : ∑ k, γ k ≤ 1 := by
      have e : ∑ k, γ k = ∑ k : Fin (n + 1), (1 / 2 : ℝ) ^ (k.val + 1) := by
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hγ, Fin.revPerm_apply, Fin.val_rev]
        congr 1; have := k.isLt; omega
      rw [e, Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) (n + 1)]
      have e2 : ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) =
          (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i) * (1 - 1 / 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [e2, geom_sum_mul_neg]
      have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1); linarith
    have hg := gibbs p γ hp hp1 hγpos hγ1
    have hlogγ : ∀ k : Fin (n + 1), p k * (-log (γ k)) =
        log 2 * ((n + 1) * p k - p k * k.val) := by
      intro k
      simp only [hγ]
      rw [Real.log_pow, one_div, Real.log_inv]
      have hk : k.val ≤ n := Nat.lt_succ_iff.1 k.isLt
      push_cast [Nat.cast_sub hk]
      ring
    simp_rw [hlogγ] at hg
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1] at hg
    simpa [hER] using hg
  -- assemble
  have hH : finiteEntropy P = Hn / log 2 := by
    unfold finiteEntropy; rw [entropy_eq]
  have hmeanE : mean P (fun k => (k.val : ℝ)) = ER := rfl
  have hmeanT : ∀ r : Fin n, mean P (fun k => if r.val + 1 ≤ k.val then (1 : ℝ) else 0) = T r :=
    fun r => rfl
  rw [hH, hmeanE]
  simp_rw [hmeanT]
  have hterm : ∀ r : Fin n, (2 : ℝ) ^ (-(r.val : ℝ) - (n : ℝ) * T r) =
      (2 : ℝ) ^ (-ER) * (2 : ℝ) ^ (-(∑ i, pbar i * (cycleDistance i r : ℝ))) := by
    intro r
    rw [← Real.rpow_add (by norm_num), hdist r]
    congr 1; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← hZ]
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hexp : exp (-Hn) = (2 : ℝ) ^ (-(Hn / log 2)) := by
    rw [← two_rpow_div_log]; congr 1; ring
  have hsplit : (2 : ℝ) ^ (-(Hn / log 2) - ER) = (2 : ℝ) ^ (-(Hn / log 2)) * (2 : ℝ) ^ (-ER) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1
  have hA : (2 : ℝ) ^ (-(n : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(Hn / log 2) - ER) := by
    have : (2 : ℝ) * (2 : ℝ) ^ (-(Hn / log 2) - ER) = (2 : ℝ) ^ (1 + (-(Hn / log 2) - ER)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : Hn / log 2 ≤ (n : ℝ) + 1 - ER := by
      rw [div_le_iff₀ hl2]; linarith
    linarith
  have hB : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-ER) * Z) ≤
      (6 + 4 * √2) * (2 : ℝ) ^ (-(Hn / log 2) - ER) := by
    rw [hsplit, ← hexp]
    have h2 : 0 < (2 : ℝ) ^ (-ER) := by positivity
    have := mul_le_mul_of_nonneg_left hZb h2.le
    nlinarith
  have : (8 + 4 * √2) * (2 : ℝ) ^ (-(Hn / log 2) - ER) =
      2 * (2 : ℝ) ^ (-(Hn / log 2) - ER) + (6 + 4 * √2) * (2 : ℝ) ^ (-(Hn / log 2) - ER) := by ring
  rw [this]
  linarith
