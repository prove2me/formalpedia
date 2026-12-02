-- Prove2me | solution 1 for CodeSW.theorem_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:31:25.383644+00:00
-- url     : https://prove2.me/submissions/71ba876e-b98e-4119-b1f1-d4295802c573

import Mathlib
import Definitions.hex_61.hex_6a.Def_mm_spectral
import Definitions.hex_23.hex_80.Def_CodeSW_IsFlow
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Theorems.hex_d8.hex_3c.Thm_CodeSW_gap_mixing_upper

section
open Matrix

set_option linter.unusedSectionVars false

namespace CodeSW.Dev.Spec
open MarkovMixing

variable {X : Type*} [Fintype X] [DecidableEq X]

def ip (π f g : X → ℝ) : ℝ := ∑ x, π x * f x * g x

lemma ip_comm (π f g : X → ℝ) : ip π f g = ip π g f := by
  unfold ip; exact Finset.sum_congr rfl (fun x _ => by ring)

lemma ip_add_right (π f g k : X → ℝ) : ip π f (g + k) = ip π f g + ip π f k := by
  unfold ip; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_smul_right (π f g : X → ℝ) (t : ℝ) : ip π f (t • g) = t * ip π f g := by
  unfold ip; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_add_left (π f g k : X → ℝ) : ip π (f + g) k = ip π f k + ip π g k := by
  rw [ip_comm, ip_add_right, ip_comm π k f, ip_comm π k g]

lemma ip_smul_left (π f g : X → ℝ) (t : ℝ) : ip π (t • f) g = t * ip π f g := by
  rw [ip_comm, ip_smul_right, ip_comm]

lemma ip_symm {P : Matrix X X ℝ} {π : X → ℝ} (hrev : DetailedBalance P π) (f g : X → ℝ) :
    ip π f (P *ᵥ g) = ip π (P *ᵥ f) g := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  have := hrev y x
  calc π x * f x * (P x y * g y) = (π x * P x y) * f x * g y := by ring
    _ = (π y * P y x) * f x * g y := by rw [hrev x y]
    _ = π y * (P y x * f x) * g y := by ring

lemma mulVec_one {P : Matrix X X ℝ} (hP : IsStochastic P) : P *ᵥ (fun _ => (1:ℝ)) = fun _ => 1 := by
  ext x; simp [Matrix.mulVec, dotProduct, hP.2 x]


def Mz (π f : X → ℝ) : Prop := ∑ x, π x * f x = 0

lemma ip_one (π f : X → ℝ) : ip π f (fun _ => 1) = ∑ x, π x * f x := by
  unfold ip; simp

lemma mz_mulVec {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hrev : DetailedBalance P π)
    {f : X → ℝ} (hf : Mz π f) : Mz π (P *ᵥ f) := by
  unfold Mz at hf ⊢
  rw [← ip_one π (P *ᵥ f)]
  have := ip_symm hrev f (fun _ => 1)
  rw [mulVec_one hP, ip_one] at this
  rw [← this]; exact hf

lemma ip_sub_left (π f g k : X → ℝ) : ip π (f - g) k = ip π f k - ip π g k := by
  unfold ip; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun x _ => by simp; ring)

lemma ip_cross {P : Matrix X X ℝ} {π : X → ℝ} (hrev : DetailedBalance P π) (f g : X → ℝ) :
    ip π g (P *ᵥ f) = ip π f (P *ᵥ g) := by
  rw [ip_symm hrev, ip_comm]

lemma ip_self_nonneg {π : X → ℝ} (hpos : ∀ x, 0 < π x) (f : X → ℝ) : 0 ≤ ip π f f := by
  unfold ip; exact Finset.sum_nonneg (fun x _ => by nlinarith [hpos x, sq_nonneg (f x), mul_nonneg (hpos x).le (sq_nonneg (f x))])

lemma eq_zero_of_ip_self {π : X → ℝ} (hpos : ∀ x, 0 < π x) {f : X → ℝ} (h : ip π f f = 0) :
    f = 0 := by
  unfold ip at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
    nlinarith [hpos x, mul_nonneg (hpos x).le (sq_nonneg (f x))])).mp h
  ext x
  have := h2 x (Finset.mem_univ x)
  have : π x * (f x * f x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hpos x).ne'
  · simpa using h

/-- A harmonic function is constant (given a unique positive reversible stationary law). -/
lemma harmonic_const {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P)
    (hπ : IsStationary P π) (huniq : ∀ ν : X → ℝ, IsStationary P ν → ν = π)
    (hpos : ∀ x, 0 < π x) (hrev : DetailedBalance P π) {h : X → ℝ} (hh : P *ᵥ h = h) :
    ∃ m : ℝ, h = fun _ => m := by
  set m : ℝ := ∑ x, π x * h x with hm
  refine ⟨m, ?_⟩
  set h' : X → ℝ := fun x => h x - m with hh'
  have hsum1 : ∑ x, π x = 1 := hπ.1.2
  have hPh' : P *ᵥ h' = h' := by
    ext x
    have : (P *ᵥ h') x = (P *ᵥ h) x - m * ∑ y, P x y := by
      simp only [hh', Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, hP.2 x, show (P *ᵥ h) x = h x from congrFun hh x]
    simp [hh']
  have hmean : ∑ x, π x * h' x = 0 := by
    simp only [hh', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1]; simp [hm]
  set K : ℝ := ∑ x, |h' x| with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  set ε : ℝ := 1 / (1 + K) with hε
  have hεpos : 0 < ε := by positivity
  have hεle : ∀ x, ε * |h' x| ≤ 1 := by
    intro x
    have : |h' x| ≤ K := Finset.single_le_sum (f := fun x => |h' x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  set ν : X → ℝ := fun x => π x * (1 + ε * h' x) with hν
  have hν' : IsStationary P ν := by
    refine ⟨⟨fun x => ?_, ?_⟩, ?_⟩
    · have := hεle x
      have h1 : -1 ≤ ε * h' x := by nlinarith [neg_abs_le (h' x), abs_nonneg (h' x), mul_le_mul_of_nonneg_left (neg_abs_le (h' x)) hεpos.le]
      exact mul_nonneg (hpos x).le (by linarith)
    · simp only [hν, mul_add, Finset.sum_add_distrib, mul_one, hsum1]
      have : ∑ x, π x * (ε * h' x) = ε * ∑ x, π x * h' x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [this, hmean]; ring
    · ext y
      simp only [Matrix.vecMul, dotProduct, hν]
      have e1 : ∀ x, π x * (1 + ε * h' x) * P x y = π x * P x y + ε * (π y * (P y x * h' x)) := by
        intro x
        rw [show π x * (1 + ε * h' x) * P x y = π x * P x y + ε * (π x * P x y) * h' x by ring,
          hrev x y]; ring
      simp_rw [e1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have e2 : ∑ x, π x * P x y = π y := by
        have := congrFun hπ.2 y
        simpa [Matrix.vecMul, dotProduct] using this
      have e3 : ∑ x, P y x * h' x = h' y := by
        have := congrFun hPh' y
        simpa [Matrix.mulVec, dotProduct] using this
      rw [e2, e3]; ring
  have := huniq ν hν'
  ext x
  have h1 := congrFun this x
  simp only [hν] at h1
  have h2 : π x * (ε * h' x) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (hpos x).ne'
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hεpos.ne'
    · simp only [hh'] at h; linarith


def Rq (P : Matrix X X ℝ) (π f : X → ℝ) : ℝ := ip π f (P *ᵥ f)

def Sph (π : X → ℝ) : Set (X → ℝ) := {f | Mz π f ∧ ip π f f = 1}

lemma Sph_compact {π : X → ℝ} (hpos : ∀ x, 0 < π x) : IsCompact (Sph π) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {f : X → ℝ | Mz π f} := by
      unfold Mz; exact isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {f : X → ℝ | ip π f f = 1} := by
      unfold ip; exact isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X → ℝ)]
    refine ⟨1 + ∑ x, (π x)⁻¹, fun f hf => ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg (fun x _ => (inv_pos.mpr (hpos x)).le)))]
    intro x
    have hx : π x * (f x * f x) ≤ 1 := by
      have := Finset.single_le_sum (f := fun x => π x * f x * f x)
        (fun x _ => by nlinarith [mul_nonneg (hpos x).le (sq_nonneg (f x))]) (Finset.mem_univ x)
      have h3 : ip π f f = 1 := hf.2
      unfold ip at h3
      linarith [this, mul_assoc (π x) (f x) (f x)]
    have hx2 : f x * f x ≤ (π x)⁻¹ := by
      calc f x * f x = (π x)⁻¹ * (π x * (f x * f x)) := by field_simp [(hpos x).ne']
        _ ≤ (π x)⁻¹ * 1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 (hpos x).le)
        _ = (π x)⁻¹ := by ring
    have hinv : (π x)⁻¹ ≤ ∑ x, (π x)⁻¹ :=
      Finset.single_le_sum (f := fun x => (π x)⁻¹) (fun x _ => (inv_pos.mpr (hpos x)).le) (Finset.mem_univ x)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f x), abs_nonneg (f x), sq_nonneg (|f x| - 1)]


lemma exists_unit {π : X → ℝ} (hpos : ∀ x, 0 < π x) {g : X → ℝ} (hg : Mz π g)
    (hne : 0 < ip π g g) : (1 / Real.sqrt (ip π g g)) • g ∈ Sph π := by
  refine ⟨?_, ?_⟩
  · unfold Mz at *
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ x, π x * (1 / Real.sqrt (ip π g g) * g x) = 1 / Real.sqrt (ip π g g) * ∑ x, π x * g x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this, hg, mul_zero]
  · rw [ip_smul_left, ip_smul_right]
    have := Real.sq_sqrt hne.le
    have hs : 0 < Real.sqrt (ip π g g) := Real.sqrt_pos.mpr hne
    field_simp
    linarith

lemma exists_Mz_ne {π : X → ℝ} [Nontrivial X] (hpos : ∀ x, 0 < π x) :
    ∃ g : X → ℝ, Mz π g ∧ 0 < ip π g g := by
  obtain ⟨x0, x1, hne⟩ := exists_pair_ne X
  refine ⟨fun x => (if x = x0 then (π x0)⁻¹ else 0) - (if x = x1 then (π x1)⁻¹ else 0), ?_, ?_⟩
  · unfold Mz
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_inv_cancel₀ (hpos x0).ne', mul_inv_cancel₀ (hpos x1).ne']; ring
  · by_contra hcon
    have h0 : ip π _ _ = 0 := le_antisymm (not_lt.mp hcon) (ip_self_nonneg hpos _)
    have := congrFun (eq_zero_of_ip_self hpos h0) x0
    simp [hne, (inv_pos.mpr (hpos x0)).ne'] at this


theorem spec [Nontrivial X] {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P)
    (hπ : IsStationary P π) (huniq : ∀ ν : X → ℝ, IsStationary P ν → ν = π)
    (hpos : ∀ x, 0 < π x) (hrev : DetailedBalance P π) :
    ∃ f0 : X → ℝ, Mz π f0 ∧ ip π f0 f0 = 1 ∧ P *ᵥ f0 = (1 - spectralGap P) • f0 ∧
      ∀ f, Mz π f → ip π f (P *ᵥ f) ≤ (1 - spectralGap P) * ip π f f := by
  obtain ⟨g0, hg0, hg0pos⟩ := exists_Mz_ne (π := π) hpos
  have hne : (Sph π).Nonempty := ⟨_, exists_unit hpos hg0 hg0pos⟩
  have hcont : Continuous (Rq P π) := by
    unfold Rq ip Matrix.mulVec dotProduct; fun_prop
  obtain ⟨f0, hf0S, hmax⟩ := (Sph_compact hpos).exists_isMaxOn hne hcont.continuousOn
  set lam := Rq P π f0 with hlam
  have hf0 : Mz π f0 := hf0S.1
  have hf0n : ip π f0 f0 = 1 := hf0S.2
  -- Rayleigh bound
  have hray : ∀ g, Mz π g → ip π g (P *ᵥ g) ≤ lam * ip π g g := by
    intro g hg
    by_cases h0 : ip π g g = 0
    · have := eq_zero_of_ip_self hpos h0
      subst this; simp [ip]
    · have hN : 0 < ip π g g := lt_of_le_of_ne (ip_self_nonneg hpos g) (Ne.symm h0)
      have hmem := exists_unit hpos hg hN
      have h1 := hmax hmem
      simp only [Set.mem_setOf_eq] at h1
      have hs : 0 < Real.sqrt (ip π g g) := Real.sqrt_pos.mpr hN
      have hsq := Real.sq_sqrt hN.le
      have : Rq P π ((1 / Real.sqrt (ip π g g)) • g) = (1 / ip π g g) * ip π g (P *ᵥ g) := by
        unfold Rq
        rw [Matrix.mulVec_smul, ip_smul_left, ip_smul_right]
        field_simp
        rw [hsq]; ring
      rw [this] at h1
      have h2 : (1 / ip π g g) * ip π g (P *ᵥ g) ≤ lam := h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN] at h2
      linarith
  -- eigen equation
  have hb : ∀ g, Mz π g → ip π (lam • f0 - P *ᵥ f0) g = 0 := by
    intro g hg
    set b := ip π (lam • f0 - P *ᵥ f0) g with hbdef
    set Qg := lam * ip π g g - ip π g (P *ᵥ g) with hQg
    have hQnn : 0 ≤ Qg := by have := hray g hg; linarith
    have key : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * Qg := by
      intro t
      have hmz : Mz π (f0 + t • g) := by
        unfold Mz at *
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have : ∑ x, π x * (t * g x) = t * ∑ x, π x * g x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
        rw [this, hf0, hg]; ring
      have h1 := hray _ hmz
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ip_add_left, ip_add_right, ip_smul_left,
        ip_smul_right] at h1
      have hc : ip π g (P *ᵥ f0) = ip π f0 (P *ᵥ g) := ip_cross hrev f0 g
      have hc2 : ip π g f0 = ip π f0 g := ip_comm π g f0
      have hRq : ip π f0 (P *ᵥ f0) = lam := rfl
      have hbexp : b = lam * ip π f0 g - ip π f0 (P *ᵥ g) := by
        rw [hbdef, ip_sub_left, ip_smul_left, ← hc, ip_comm π (P *ᵥ f0) g]
      rw [hbexp]
      simp only [hQg]
      rw [hc, hc2, hRq, hf0n] at h1
      nlinarith [h1]
    by_contra hb0
    have hQ1 : 0 < Qg + 1 := by linarith
    have := key (-b / (Qg + 1))
    have e : 2 * (-b / (Qg + 1)) * b + (-b / (Qg + 1)) ^ 2 * Qg = -(b ^ 2 * (Qg + 2)) / (Qg + 1) ^ 2 := by
      field_simp; ring
    rw [e] at this
    have : 0 < b ^ 2 * (Qg + 2) / (Qg + 1) ^ 2 := by
      have : 0 < b ^ 2 := by positivity
      positivity
    have h3 : -(b ^ 2 * (Qg + 2)) / (Qg + 1) ^ 2 = -(b ^ 2 * (Qg + 2) / (Qg + 1) ^ 2) := neg_div _ _
    linarith
  have hw : P *ᵥ f0 = lam • f0 := by
    have hwmz : Mz π (lam • f0 - P *ᵥ f0) := by
      have h1 := mz_mulVec hP hrev hf0
      unfold Mz at *
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have : ∑ x, π x * (lam * f0 x) = lam * ∑ x, π x * f0 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [this, hf0, h1]; ring
    have := eq_zero_of_ip_self hpos (hb _ hwmz)
    exact (sub_eq_zero.mp this).symm
  have hf0ne : f0 ≠ 0 := by
    intro h; rw [h] at hf0n; simp [ip] at hf0n
  have hlam1 : lam ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hw
    obtain ⟨m, hm⟩ := harmonic_const hP hπ huniq hpos hrev hw
    have : m = 0 := by
      have h2 : ∑ x, π x * f0 x = m := by
        rw [hm]; simp only; rw [← Finset.sum_mul, hπ.1.2, one_mul]
      unfold Mz at hf0; linarith
    exact hf0ne (by rw [hm, this]; rfl)
  have hgreat : IsGreatest {l : ℝ | IsEigenvalue P l ∧ l ≠ 1} lam := by
    refine ⟨⟨⟨f0, hf0ne, hw⟩, hlam1⟩, ?_⟩
    rintro b ⟨⟨f, hfne, hf⟩, hb1⟩
    have hmz : Mz π f := by
      have e := ip_symm hrev f (fun _ => 1)
      rw [mulVec_one hP, ip_one, hf, ip_smul_left, ip_one] at e
      unfold Mz
      have : (b - 1) * ∑ x, π x * f x = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hb1
      · exact h
    have h1 := hray f hmz
    rw [hf, ip_smul_right] at h1
    have hN : 0 < ip π f f := lt_of_le_of_ne (ip_self_nonneg hpos f)
      (fun h => hfne (eq_zero_of_ip_self hpos h.symm))
    nlinarith
  have hl2 : lambdaTwo P = lam := hgreat.csSup_eq
  have hgap : spectralGap P = 1 - lam := by unfold spectralGap; rw [hl2]
  refine ⟨f0, hf0, hf0n, ?_, ?_⟩
  · rw [hgap]; simpa using hw
  · rw [hgap]; simpa using hray

end CodeSW.Dev.Spec
end

section
open Matrix

namespace CodeSW.Dev.GapA
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem stoch_pow {P : Matrix X X ℝ} (hP : IsStochastic P) (t : ℕ) : IsStochastic (P ^ t) := by
  induction t with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (ih.1 x z) (hP.1 z y))
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have : ∀ z, ∑ y, (P ^ n) x z * P z y = (P ^ n) x z := by
        intro z; rw [← Finset.mul_sum, hP.2 z, mul_one]
      simp_rw [this]
      exact ih.2 x

theorem stat_pow {P : Matrix X X ℝ} {π : X → ℝ} (hπ : IsStationary P π) (t : ℕ) :
    Matrix.vecMul π (P ^ t) = π := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ.2]

theorem pow_mulVec_eigen {P : Matrix X X ℝ} {f : X → ℝ} {c : ℝ} (hf : P *ᵥ f = c • f) (t : ℕ) :
    (P ^ t) *ᵥ f = (c ^ t) • f := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hf, smul_smul, pow_succ]

theorem A1 {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hirr : MarkovMixing.Irreducible P)
    (hπ : IsStationary P π) : ∀ x, 0 < π x := by
  have h0 : ∃ x0, 0 < π x0 := by
    by_contra hc
    push_neg at hc
    have : ∑ x, π x = 0 :=
      Finset.sum_eq_zero (fun x _ => le_antisymm (hc x) (hπ.1.1 x))
    have h1 := hπ.1.2
    linarith
  obtain ⟨x0, hx0⟩ := h0
  intro y
  obtain ⟨t, ht⟩ := hirr x0 y
  have := congrFun (stat_pow hπ t) y
  rw [← this]
  simp only [Matrix.vecMul, dotProduct]
  calc 0 < π x0 * (P ^ t) x0 y := mul_pos hx0 ht
    _ ≤ _ := Finset.single_le_sum (f := fun x => π x * (P ^ t) x y)
        (fun x _ => mul_nonneg (hπ.1.1 x) ((stoch_pow hP t).1 x y)) (Finset.mem_univ x0)

theorem A2 {P : Matrix X X ℝ} (hP : IsStochastic P) (hirr : MarkovMixing.Irreducible P) {h : X → ℝ}
    (hh : P *ᵥ h = h) : ∃ m : ℝ, h = fun _ => m := by
  rcases isEmpty_or_nonempty X with hE | hN
  · exact ⟨0, funext fun x => (hE.false x).elim⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  refine ⟨h x, funext fun y => ?_⟩
  obtain ⟨t, ht⟩ := hirr x y
  have hc : (P ^ t) *ᵥ h = (1 : ℝ) ^ t • h := pow_mulVec_eigen (c := 1) (by simpa using hh) t
  simp only [one_pow, one_smul] at hc
  have hx' := congrFun hc x
  simp only [Matrix.mulVec, dotProduct] at hx'
  have hS := (stoch_pow hP t).2 x
  have hsum : ∑ z, (P ^ t) x z * (h x - h z) = 0 := by
    have : ∑ z, (P ^ t) x z * (h x - h z) = h x * ∑ z, (P ^ t) x z - ∑ z, (P ^ t) x z * h z := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    rw [this, hS, hx']; ring
  have hnn : ∀ z ∈ Finset.univ, 0 ≤ (P ^ t) x z * (h x - h z) :=
    fun z _ => mul_nonneg ((stoch_pow hP t).1 x z) (sub_nonneg.2 (hx z (Finset.mem_univ z)))
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum y (Finset.mem_univ y)
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 ht.ne'
  · linarith

theorem A4 {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hπ : IsStationary P π)
    (f : X → ℝ) : ip π (P *ᵥ f) (P *ᵥ f) ≤ ip π f f := by
  have key : ∀ x, (P *ᵥ f) x * (P *ᵥ f) x ≤ ∑ y, P x y * (f y * f y) := by
    intro x
    set m := (P *ᵥ f) x with hm
    have hm' : m = ∑ y, P x y * f y := by simp [hm, Matrix.mulVec, dotProduct]
    have h0 : 0 ≤ ∑ y, P x y * (f y - m) ^ 2 :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (hP.1 x y) (sq_nonneg _))
    have : ∑ y, P x y * (f y - m) ^ 2
        = ∑ y, P x y * (f y * f y) - 2 * m * ∑ y, P x y * f y + m ^ 2 * ∑ y, P x y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, ← hm', hP.2 x] at h0
    nlinarith
  unfold ip
  calc ∑ x, π x * (P *ᵥ f) x * (P *ᵥ f) x
      = ∑ x, π x * ((P *ᵥ f) x * (P *ᵥ f) x) := Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ ∑ x, π x * ∑ y, P x y * (f y * f y) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hπ.1.1 x))
    _ = ∑ y, (∑ x, π x * P x y) * (f y * f y) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun y _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun x _ => by ring))
    _ = ∑ y, π y * f y * f y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have := congrFun hπ.2 y
        simp only [Matrix.vecMul, dotProduct] at this
        rw [this]; ring

end CodeSW.Dev.GapA
end

section
open Matrix

namespace CodeSW.Dev.GapB
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

end CodeSW.Dev.GapB
end

section
open Matrix
open scoped ENNReal

namespace CodeSW.Dev.T15

section lists
variable {Ω : Type}

lemma zip_mem_of_chain (R : Ω → Ω → Prop) : ∀ l : List Ω, List.IsChain R l →
    ∀ e ∈ l.zip l.tail, R e.1 e.2
  | [], _, e, he => by simp at he
  | [x], _, e, he => by simp at he
  | x :: y :: rest, h, e, he => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact zip_mem_of_chain R (y :: rest) h.2 e (by simpa using he)

lemma chain_of_zip (T : List (Ω × Ω)) : ∀ l : List Ω, (∀ e ∈ l.zip l.tail, e ∈ T) →
    List.IsChain (fun a b => (a, b) ∈ T) l
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: rest, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h (x, y) (by simp), chain_of_zip T (y :: rest) (fun e he => h e ?_)⟩
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
    right; simpa using he

lemma nodup_zip : ∀ l : List Ω, l.Nodup → (l.zip l.tail).Nodup
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: rest, h => by
    simp only [List.tail_cons, List.zip_cons_cons]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_zip (y :: rest) (List.nodup_cons.mp h).2⟩
    intro hm
    have h1 := (List.nodup_cons.mp h).1
    apply h1
    have := List.of_mem_zip hm
    simpa using this.1

lemma suffix_chain (R : Ω → Ω → Prop) (x : Ω) (B : List Ω) : ∀ A : List Ω,
    List.IsChain R (A ++ x :: B) → List.IsChain R (x :: B)
  | [], h => by simpa using h
  | a :: A, h => by
    apply suffix_chain R x B A
    simp only [List.cons_append] at h
    exact h.tail

lemma dedupe (R : Ω → Ω → Prop) : ∀ (l : List Ω) (x F : Ω), List.IsChain R (x :: l) →
    (x :: l).getLast? = some F →
    ∃ l', List.IsChain R (x :: l') ∧ (x :: l').Nodup ∧ (x :: l').getLast? = some F ∧
      l'.length ≤ l.length
  | [], x, F, h, hl => ⟨[], h, by simp, hl, le_rfl⟩
  | y :: rest, x, F, h, hl => by
    rw [List.isChain_cons_cons] at h
    have hl' : (y :: rest).getLast? = some F := by simpa [List.getLast?_cons_cons] using hl
    obtain ⟨l'', hc, hn, hlast, hlen⟩ := dedupe R rest y F h.2 hl'
    by_cases hx : x ∈ y :: l''
    · obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
      have hc' : List.IsChain R (A ++ x :: B) := hAB ▸ hc
      have hn' : (A ++ x :: B).Nodup := hAB ▸ hn
      refine ⟨B, suffix_chain R x B A hc', ?_, ?_, ?_⟩
      · exact hn'.sublist (List.sublist_append_right _ _)
      · have : (A ++ x :: B).getLast? = some F := hAB ▸ hlast
        rw [List.getLast?_append] at this
        cases B with
        | nil => simpa using this
        | cons b B' => simpa [List.getLast?_cons] using this
      · have := congrArg List.length hAB
        simp only [List.length_cons, List.length_append] at this hlen ⊢
        omega
    · refine ⟨y :: l'', ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_cons_cons]; exact ⟨h.1, hc⟩
      · exact List.nodup_cons.mpr ⟨hx, hn⟩
      · simpa [List.getLast?_cons_cons] using hlast
      · simpa using hlen

lemma tele (g : Ω → ℝ) : ∀ (l : List Ω) (x F : Ω), (x :: l).getLast? = some F →
    g x - g F = (((x :: l).zip l).map (fun e => g e.1 - g e.2)).sum
  | [], x, F, h => by simp at h; subst h; simp
  | y :: rest, x, F, h => by
    have h' : (y :: rest).getLast? = some F := by simpa [List.getLast?_cons_cons] using h
    have := tele g rest y F h'
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    linarith

lemma path_bound [DecidableEq Ω] (g : Ω → ℝ) (γ : List Ω) (I F : Ω) (hI : γ.head? = some I)
    (hF : γ.getLast? = some F) :
    (g I - g F) ^ 2 ≤ ((γ.length - 1 : ℕ) : ℝ) *
      ∑ e ∈ (γ.zip γ.tail).toFinset, (g e.1 - g e.2) ^ 2 := by
  cases γ with
  | nil => simp at hI
  | cons x l =>
    simp only [List.head?_cons, Option.some.injEq] at hI
    subst hI
    have hch := chain_of_zip ((x :: l).zip (x :: l).tail) (x :: l) (fun e he => he)
    obtain ⟨l', hc, hn, hlast, hlen⟩ := dedupe _ l x F hch hF
    set E' := ((x :: l').zip l').toFinset with hE'
    have hsub : E' ⊆ ((x :: l).zip (x :: l).tail).toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      exact zip_mem_of_chain _ (x :: l') hc e (by simpa using he)
    have hnz : ((x :: l').zip l').Nodup := by simpa using nodup_zip _ hn
    have hsum : g x - g F = ∑ e ∈ E', (g e.1 - g e.2) := by
      rw [tele g l' x F hlast, hE', List.sum_toFinset _ hnz]
    have hcard : (E'.card : ℝ) ≤ ((x :: l).length - 1 : ℕ) := by
      rw [hE', List.toFinset_card_of_nodup hnz]
      simp only [List.length_zip, List.length_cons]
      have : min (l'.length + 1) l'.length = l'.length := by omega
      rw [this]
      have : l'.length ≤ l.length := hlen
      exact_mod_cast (by simpa using this)
    rw [hsum]
    calc (∑ e ∈ E', (g e.1 - g e.2)) ^ 2 ≤ (E'.card : ℝ) * ∑ e ∈ E', (g e.1 - g e.2) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (((x :: l).length - 1 : ℕ) : ℝ) * ∑ e ∈ E', (g e.1 - g e.2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
          (Nat.cast_nonneg _)

end lists

section flow
open Classical
variable {Ω : Type} [Fintype Ω]

/-- the weighted step energy of a path -/
noncomputable def Sx (P : Matrix Ω Ω ℝ) (g : Ω → ℝ) (γ : List Ω) : ℝ≥0∞ :=
  ∑ Z, ∑ Z', if (CodeSW.UsesStep γ Z Z' ∧ 0 < P Z Z') then ENNReal.ofReal ((g Z - g Z') ^ 2) else 0

lemma Sx_eq (P : Matrix Ω Ω ℝ) (g : Ω → ℝ) (γ : List Ω) (hγ : CodeSW.IsPath P γ) :
    Sx P g γ = ∑ e ∈ (γ.zip γ.tail).toFinset, ENNReal.ofReal ((g e.1 - g e.2) ^ 2) := by
  unfold Sx
  rw [← Finset.sum_product' (f := fun Z Z' => if (CodeSW.UsesStep γ Z Z' ∧ 0 < P Z Z') then
    ENNReal.ofReal ((g Z - g Z') ^ 2) else 0)]
  rw [show (Finset.univ : Finset Ω) ×ˢ (Finset.univ : Finset Ω) = Finset.univ from rfl]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  have := zip_mem_of_chain _ γ hγ.2 e
  simp [CodeSW.UsesStep]
  tauto

lemma Sx_bound (P : Matrix Ω Ω ℝ) (g : Ω → ℝ) (γ : List Ω) (hγ : CodeSW.IsPath P γ) (I F : Ω)
    (hI : γ.head? = some I) (hF : γ.getLast? = some F) :
    ENNReal.ofReal ((g I - g F) ^ 2) ≤ (CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ := by
  rw [Sx_eq P g γ hγ]
  have h := path_bound g γ I F hI hF
  calc ENNReal.ofReal ((g I - g F) ^ 2)
      ≤ ENNReal.ofReal (((γ.length - 1 : ℕ) : ℝ) *
          ∑ e ∈ (γ.zip γ.tail).toFinset, (g e.1 - g e.2) ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      rfl


lemma load_le (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (f : List Ω → ℝ≥0∞) (Z Z' : Ω) (hQ : 0 < P Z Z')
    (hpos : 0 < p Z) :
    (∑' γ : List Ω, if CodeSW.UsesStep γ Z Z' then f γ * (CodeSW.pathLength γ : ℝ≥0∞) else 0) ≤
      CodeSW.congestion P p f * ENNReal.ofReal (p Z * P Z Z') := by
  have h1 : (ENNReal.ofReal (p Z * P Z Z'))⁻¹ * (∑' γ : List Ω,
      if CodeSW.UsesStep γ Z Z' then f γ * (CodeSW.pathLength γ : ℝ≥0∞) else 0) ≤
      CodeSW.congestion P p f := by
    unfold CodeSW.congestion
    exact le_iSup₂_of_le Z Z' (le_iSup_of_le hQ le_rfl)
  have ha0 : ENNReal.ofReal (p Z * P Z Z') ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact mul_pos hpos hQ
  have hat : ENNReal.ofReal (p Z * P Z Z') ≠ ⊤ := ENNReal.ofReal_ne_top
  calc _ = ENNReal.ofReal (p Z * P Z Z') * ((ENNReal.ofReal (p Z * P Z Z'))⁻¹ * _) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]
    _ ≤ ENNReal.ofReal (p Z * P Z Z') * CodeSW.congestion P p f := by gcongr
    _ = _ := mul_comm _ _

lemma term_bound (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hp : ∀ x, 0 < p x)
    (f : List Ω → ℝ≥0∞) (g : Ω → ℝ) (Z Z' : Ω) :
    (∑' γ : List Ω, f γ * ((CodeSW.pathLength γ : ℝ≥0∞) *
        (if (CodeSW.UsesStep γ Z Z' ∧ 0 < P Z Z') then ENNReal.ofReal ((g Z - g Z') ^ 2) else 0)))
      ≤ CodeSW.congestion P p f * ENNReal.ofReal ((g Z - g Z') ^ 2 * (p Z * P Z Z')) := by
  by_cases hQ : 0 < P Z Z'
  · have h1 : ∀ γ : List Ω, f γ * ((CodeSW.pathLength γ : ℝ≥0∞) *
        (if (CodeSW.UsesStep γ Z Z' ∧ 0 < P Z Z') then ENNReal.ofReal ((g Z - g Z') ^ 2) else 0))
        = ENNReal.ofReal ((g Z - g Z') ^ 2) *
          (if CodeSW.UsesStep γ Z Z' then f γ * (CodeSW.pathLength γ : ℝ≥0∞) else 0) := by
      intro γ
      by_cases hU : CodeSW.UsesStep γ Z Z' <;> simp [hU, hQ]; ring
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]
    exact mul_le_mul_right (load_le P p f Z Z' hQ (hp Z)) _
  · have : P Z Z' = 0 := le_antisymm (not_lt.mp hQ) (hP Z Z')
    simp [hQ, this]


lemma ind_sum_le (a b : Option Ω) (c : ℝ≥0∞) :
    (∑ I : Ω, ∑ F : Ω, if (a = some I ∧ b = some F) then c else 0) ≤ c := by
  cases a with
  | none => simp
  | some a =>
    cases b with
    | none => simp
    | some b =>
      have : ∀ x : Ω, (∑ y : Ω, if (a = x ∧ b = y) then c else 0) = if a = x then c else 0 := by
        intro x
        by_cases hx : a = x
        · simp [hx]
        · simp [hx]
      simp only [Option.some.injEq, this]
      simp

lemma flow_ineq (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hp : ∀ x, 0 < p x)
    (f : List Ω → ℝ≥0∞) (hf : CodeSW.IsFlow P p f) (g : Ω → ℝ) :
    ∑ I, ∑ F, ENNReal.ofReal (p I * p F * (g I - g F) ^ 2) ≤
      CodeSW.congestion P p f *
        ENNReal.ofReal (∑ Z, ∑ Z', (g Z - g Z') ^ 2 * (p Z * P Z Z')) := by
  have step1 : ∀ I F, ENNReal.ofReal (p I * p F * (g I - g F) ^ 2) ≤
      ∑' γ : List Ω, if (γ.head? = some I ∧ γ.getLast? = some F) then
        f γ * ((CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ) else 0 := by
    intro I F
    by_cases hIF : I = F
    · subst hIF; simp
    · rw [ENNReal.ofReal_mul (mul_pos (hp I) (hp F)).le, ← hf.2.2 I F hIF,
        ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum (fun γ => ?_)
      by_cases hht : (γ.head? = some I ∧ γ.getLast? = some F)
      · simp only [hht, and_self, if_true]
        by_cases h0 : f γ = 0
        · simp [h0]
        · exact mul_le_mul_right (Sx_bound P g γ (hf.2.1 γ h0) I F hht.1 hht.2) _
      · simp [hht]
  have step2 : ∑ I, ∑ F, ENNReal.ofReal (p I * p F * (g I - g F) ^ 2) ≤
      ∑' γ : List Ω, f γ * ((CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ) := by
    calc _ ≤ ∑ I, ∑ F, ∑' γ : List Ω, if (γ.head? = some I ∧ γ.getLast? = some F) then
        f γ * ((CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ) else 0 :=
          Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun F _ => step1 I F))
      _ = ∑' γ : List Ω, ∑ I, ∑ F, if (γ.head? = some I ∧ γ.getLast? = some F) then
        f γ * ((CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ) else 0 := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      _ ≤ _ := ENNReal.tsum_le_tsum (fun γ => ind_sum_le _ _ _)
  refine step2.trans ?_
  have step3 : ∀ γ : List Ω, f γ * ((CodeSW.pathLength γ : ℝ≥0∞) * Sx P g γ) =
      ∑ Z, ∑ Z', f γ * ((CodeSW.pathLength γ : ℝ≥0∞) *
        (if (CodeSW.UsesStep γ Z Z' ∧ 0 < P Z Z') then ENNReal.ofReal ((g Z - g Z') ^ 2)
          else 0)) := by
    intro γ
    unfold Sx
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Z _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [step3]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have hnn : ∀ Z Z', 0 ≤ (g Z - g Z') ^ 2 * (p Z * P Z Z') := fun Z Z' =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp Z).le (hP Z Z'))
  rw [ENNReal.ofReal_sum_of_nonneg (fun Z _ => Finset.sum_nonneg (fun Z' _ => hnn Z Z')),
    Finset.mul_sum]
  refine Finset.sum_le_sum (fun Z _ => ?_)
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    ENNReal.ofReal_sum_of_nonneg (fun Z' _ => hnn Z Z'), Finset.mul_sum]
  exact Finset.sum_le_sum (fun Z' _ => term_bound P p hP hp f g Z Z')


open MarkovMixing CodeSW.Dev.Spec in
lemma var_identity (p g : Ω → ℝ) (h1 : ∑ x, p x = 1) (h0 : ∑ x, p x * g x = 0) :
    ∑ I, ∑ F, p I * p F * (g I - g F) ^ 2 = 2 * ip p g g := by
  have e : ∀ I F, p I * p F * (g I - g F) ^ 2 =
      (p I * g I ^ 2) * p F - 2 * (p I * g I) * (p F * g F) + p I * (p F * g F ^ 2) := by
    intro I F; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ I, ∑ F, (p I * g I ^ 2) * p F = (∑ I, p I * g I ^ 2) * ∑ F, p F :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have s2 : ∑ I, ∑ F, 2 * (p I * g I) * (p F * g F) = 2 * ((∑ I, p I * g I) * ∑ F, p F * g F) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun F _ => by ring)
  have s3 : ∑ I, ∑ F, p I * (p F * g F ^ 2) = (∑ I, p I) * ∑ F, p F * g F ^ 2 :=
    (Finset.sum_mul_sum _ _ _ _).symm
  rw [s1, s2, s3, h1, h0]
  unfold ip
  have : ∀ x, p x * g x ^ 2 = p x * g x * g x := fun x => by ring
  simp_rw [this]
  ring

open MarkovMixing CodeSW.Dev.Spec in
lemma dirichlet_identity (P : Matrix Ω Ω ℝ) (p g : Ω → ℝ) (hP : IsStochastic P)
    (hπ : IsStationary P p) :
    dirichletForm P p g = ip p g g - ip p g (P *ᵥ g) := by
  unfold dirichletForm ip
  have hs : ∀ y, ∑ x, p x * P x y = p y := fun y => by
    have := congrFun hπ.2 y
    simpa [Matrix.vecMul, dotProduct] using this
  have e : ∀ x y, (g x - g y) ^ 2 * (p x * P x y) =
      (p x * g x * g x) * P x y - 2 * (p x * g x) * (P x y * g y) + g y * g y * (p x * P x y) := by
    intro x y; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have a1 : ∑ x, ∑ y, (p x * g x * g x) * P x y = ∑ x, p x * g x * g x := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.mul_sum, hP.2 x, mul_one]
  have a2 : ∑ x, ∑ y, 2 * (p x * g x) * (P x y * g y) =
      2 * ∑ x, p x * g x * (P *ᵥ g) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  have a3 : ∑ x, ∑ y, g y * g y * (p x * P x y) = ∑ x, p x * g x * g x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.mul_sum, hs]; ring
  rw [a1, a2, a3]; ring

open MarkovMixing CodeSW.Dev.Spec in
lemma poincare (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : IsStochastic P) (hπ : IsStationary P p)
    (hp : ∀ x, 0 < p x) (f : List Ω → ℝ≥0∞) (hf : CodeSW.IsFlow P p f)
    (hρ : CodeSW.congestion P p f ≠ ⊤) (g : Ω → ℝ) (h0 : ∑ x, p x * g x = 0) :
    ip p g g ≤ (CodeSW.congestion P p f).toReal * dirichletForm P p g := by
  have h := flow_ineq P p hP.1 hp f hf g
  have hnn1 : ∀ I F, 0 ≤ p I * p F * (g I - g F) ^ 2 := fun I F =>
    mul_nonneg (mul_pos (hp I) (hp F)).le (sq_nonneg _)
  have hnn2 : ∀ Z Z', 0 ≤ (g Z - g Z') ^ 2 * (p Z * P Z Z') := fun Z Z' =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp Z).le (hP.1 Z Z'))
  rw [← ENNReal.ofReal_toReal hρ] at h
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun F _ => hnn1 _ F)] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => Finset.sum_nonneg (fun F _ => hnn1 I F)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg (fun Z _ => Finset.sum_nonneg (fun Z' _ => hnn2 Z Z'))))] at h
  rw [var_identity p g hπ.1.2 h0] at h
  have hd : ∑ Z, ∑ Z', (g Z - g Z') ^ 2 * (p Z * P Z Z') = 2 * dirichletForm P p g := by
    unfold dirichletForm; ring
  rw [hd] at h
  nlinarith

end flow

section spectral
open MarkovMixing CodeSW.Dev.Spec CodeSW.Dev.GapA
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma aperiodic_of_lazy (P : Matrix Ω Ω ℝ) (hlazy : ∀ x, 1 / 2 ≤ P x x) : Aperiodic P := by
  intro x
  unfold period
  have : {d : ℕ | ∀ t ∈ returnSet P x, d ∣ t} = {1} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 : (1 : ℕ) ∈ returnSet P x := by
        refine ⟨le_rfl, ?_⟩
        rw [pow_one]; linarith [hlazy x]
      exact Nat.dvd_one.mp (h 1 h1)
    · rintro rfl t _; exact one_dvd t
  rw [this]; exact csSup_singleton 1

lemma eig_nonneg (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : IsStochastic P) (hlazy : ∀ x, 1 / 2 ≤ P x x)
    (hπ : IsStationary P p) (hpos : ∀ x, 0 < p x) {f : Ω → ℝ} {lam : ℝ} (hf0 : f ≠ 0)
    (hf : P *ᵥ f = lam • f) : 0 ≤ lam := by
  set Q : Matrix Ω Ω ℝ := (2 : ℝ) • P - 1 with hQ
  have hQs : IsStochastic Q := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : x = y
      · subst h; have := hlazy x; simp; linarith
      · simp [h]; linarith [hP.1 x y]
    · simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2 x]
      simp; norm_num
  have hQp : IsStationary Q p := by
    refine ⟨hπ.1, ?_⟩
    simp only [hQ, Matrix.vecMul_sub, Matrix.vecMul_smul, hπ.2, Matrix.vecMul_one]
    ext x; simp; ring
  have h1 := A4 hQs hQp f
  have hQf : Q *ᵥ f = (2 * lam - 1) • f := by
    simp only [hQ, Matrix.sub_mulVec, Matrix.smul_mulVec, hf, Matrix.one_mulVec]
    ext x; simp; ring
  rw [hQf, ip_smul_left, ip_smul_right] at h1
  have hN : 0 < ip p f f := lt_of_le_of_ne (ip_self_nonneg hpos f)
    (fun h => hf0 (eq_zero_of_ip_self hpos h.symm))
  have : (2 * lam - 1) * (2 * lam - 1) ≤ 1 := by
    by_contra hc; push_neg at hc; nlinarith
  nlinarith

lemma huniq_of (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : IsStochastic P)
    (hirr : MarkovMixing.Irreducible P) (hπ : IsStationary P p) (hpos : ∀ x, 0 < p x)
    (hrev : DetailedBalance P p) : ∀ ν : Ω → ℝ, IsStationary P ν → ν = p := by
  intro ν hν
  have hh : P *ᵥ (fun x => ν x / p x) = fun x => ν x / p x := by
    ext x
    simp only [Matrix.mulVec, dotProduct]
    have hν2 := congrFun hν.2 x
    simp only [Matrix.vecMul, dotProduct] at hν2
    have : ∀ y, P x y * (ν y / p y) = (ν y * P y x) / p x := by
      intro y
      have := hrev x y
      rw [← mul_div_assoc, div_eq_div_iff (hpos y).ne' (hpos x).ne']
      linear_combination (ν y) * this
    simp_rw [this, ← Finset.sum_div, hν2]
  obtain ⟨m, hm⟩ := A2 hP hirr hh
  have hνm : ∀ x, ν x = m * p x := by
    intro x
    have : ν x / p x = m := congrFun hm x
    field_simp [(hpos x).ne'] at this
    linarith
  have hm1 : m = 1 := by
    have h1 := hν.1.2
    have h2 := hπ.1.2
    simp_rw [hνm, ← Finset.mul_sum, h2] at h1
    linarith
  ext x; rw [hνm, hm1, one_mul]


lemma relax_le [Nontrivial Ω] (P : Matrix Ω Ω ℝ) (p : Ω → ℝ) (hP : IsStochastic P)
    (hlazy : ∀ x, 1 / 2 ≤ P x x) (hirr : MarkovMixing.Irreducible P) (hπ : IsStationary P p)
    (hrev : DetailedBalance P p) (f : List Ω → ℝ≥0∞) (hf : CodeSW.IsFlow P p f)
    (hρ : CodeSW.congestion P p f ≠ ⊤) :
    relaxationTime P ≤ (CodeSW.congestion P p f).toReal := by
  have hpos := A1 hP hirr hπ
  have huniq := huniq_of P p hP hirr hπ hpos hrev
  obtain ⟨f0, hf0z, hf0n, hf0e, hray⟩ := spec hP hπ huniq hpos hrev
  have hf0ne : f0 ≠ 0 := by
    intro h; rw [h] at hf0n; simp [ip] at hf0n
  set gap := spectralGap P with hgap
  set ρ := (CodeSW.congestion P p f).toReal with hρdef
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hP1 := poincare P p hP hπ hpos f hf hρ f0 hf0z
  rw [dirichlet_identity P p f0 hP hπ, hf0e, ip_smul_right, hf0n] at hP1
  have hone : 1 ≤ ρ * gap := by linarith
  have hgappos : 0 < gap := by
    by_contra hc; push_neg at hc; nlinarith
  have hlam0 : 0 ≤ 1 - gap := eig_nonneg P p hP hlazy hπ hpos hf0ne hf0e
  have hstar : lambdaStar P ≤ 1 - gap := by
    unfold lambdaStar
    refine Real.sSup_le ?_ hlam0
    rintro r ⟨l, ⟨g, hgne, hg⟩, hl1, rfl⟩
    have hl0 := eig_nonneg P p hP hlazy hπ hpos hgne hg
    rw [abs_of_nonneg hl0]
    have hmz : Mz p g := by
      have e := ip_symm hrev g (fun _ => 1)
      rw [mulVec_one hP, ip_one, hg, ip_smul_left, ip_one] at e
      unfold Mz
      have : (l - 1) * ∑ x, p x * g x = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hl1
      · exact h
    have h1 := hray g hmz
    rw [hg, ip_smul_right] at h1
    have hN : 0 < ip p g g := lt_of_le_of_ne (ip_self_nonneg hpos g)
      (fun h => hgne (eq_zero_of_ip_self hpos h.symm))
    nlinarith
  have habs : gap ≤ absSpectralGap P := by unfold absSpectralGap; linarith
  unfold relaxationTime
  calc (absSpectralGap P)⁻¹ ≤ gap⁻¹ := inv_anti₀ hgappos habs
    _ = gap⁻¹ * 1 := (mul_one _).symm
    _ ≤ gap⁻¹ * (ρ * gap) := by gcongr
    _ = ρ := by field_simp

end spectral
end CodeSW.Dev.T15

namespace CodeSW
open CodeSW.Dev.T15 CodeSW.Dev.GapA in
/-- Theorem 15. -/
theorem chk_theorem_15 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (p : Ω → ℝ),
        MarkovMixing.IsStochastic P → (∀ x, 1 / 2 ≤ P x x) → MarkovMixing.Irreducible P →
        MarkovMixing.IsStationary P p → MarkovMixing.DetailedBalance P p →
        ∀ f : List Ω → ℝ≥0∞, IsFlow P p f → ∀ t : ℕ,
          ENNReal.ofReal (Real.log (2 * Real.exp 1 / ⨅ S, p S)) * ENNReal.ofReal C *
              congestion P p f ≤ (t : ℝ≥0∞) →
            MarkovMixing.distStationary P p t ≤ 1 / (2 * Real.exp 1) := by
  refine ⟨1, one_pos, ?_⟩
  intro Ω _ _ P p hP hlazy hirr hp hrev f hf t ht
  have hπ1 : ∑ y, p y = 1 := hp.1.2
  have hpos := A1 hP hirr hp
  haveI : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  have hepos : 0 < 1 / (2 * Real.exp 1) := by positivity
  by_cases hsub : Subsingleton Ω
  · unfold MarkovMixing.distStationary
    refine ciSup_le (fun x => ?_)
    unfold MarkovMixing.tvDist
    refine ciSup_le (fun A => ?_)
    have h1 : ∀ y, (P ^ t) x y = 1 := fun y => by
      have := (stoch_pow hP t).2 x
      rw [Fintype.sum_subsingleton _ y] at this; exact this
    have h2 : ∀ y, p y = 1 := fun y => by
      rw [Fintype.sum_subsingleton _ y] at hπ1; exact hπ1
    have h3 : ∑ y ∈ A, MarkovMixing.rowDist P t x y = ∑ y ∈ A, p y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      show (P ^ t) x y = p y
      rw [h1, h2]
    rw [h3, sub_self, abs_zero]; exact hepos.le
  · have : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x0, hx0⟩ := Finite.exists_min p
    have hinf : (⨅ S, p S) = p x0 :=
      le_antisymm (ciInf_le (Set.finite_range p).bddBelow x0) (le_ciInf hx0)
    have hpm1 : p x0 ≤ 1 := by
      rw [← hπ1]
      exact Finset.single_le_sum (f := p) (fun x _ => (hpos x).le) (Finset.mem_univ x0)
    have hLpos : 0 < Real.log (2 * Real.exp 1 / ⨅ S, p S) := by
      rw [hinf]
      apply Real.log_pos
      have h0 := hpos x0
      rw [lt_div_iff₀ h0]
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      nlinarith
    by_cases hρ : congestion P p f = ⊤
    · exfalso
      rw [hρ, ENNReal.ofReal_one, mul_one, ENNReal.mul_top] at ht
      · exact absurd (top_le_iff.mp ht) (ENNReal.natCast_ne_top t)
      · simpa using hLpos
    · have hrel := relax_le P p hP hlazy hirr hp hrev f hf hρ
      rw [← ENNReal.ofReal_toReal hρ, ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_mul hLpos.le] at ht
      have ht' : Real.log (2 * Real.exp 1 / ⨅ S, p S) * (congestion P p f).toReal ≤ (t : ℝ) := by
        have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.natCast_ne_top t)).mp ht
        simpa using this
      refine gap_mixing_upper P hP hirr (aperiodic_of_lazy P hlazy) p hp hrev t ?_
      exact (mul_le_mul_of_nonneg_left hrel hLpos.le).trans ht'

end CodeSW
end

theorem solution : type_of% @CodeSW.chk_theorem_15 := @CodeSW.chk_theorem_15
