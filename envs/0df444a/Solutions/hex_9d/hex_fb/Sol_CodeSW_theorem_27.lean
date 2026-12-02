-- Prove2me | solution 1 for CodeSW.theorem_27
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:07:01.818174+00:00
-- url     : https://prove2.me/submissions/3725737b-2b77-45c7-8f5e-0d92bea09052

import Mathlib
import Definitions.hex_61.hex_6a.Def_mm_spectral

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

namespace CodeSW.Dev.T27
open MarkovMixing CodeSW.Dev.Spec

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma dir_eq {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochastic P) (hrev : DetailedBalance P π)
    (f : X → ℝ) : dirichletForm P π f = ip π f f - ip π f (P *ᵥ f) := by
  unfold dirichletForm
  have e1 : ∀ x y, (f x - f y) ^ 2 * (π x * P x y) =
      f x ^ 2 * (π x * P x y) + f y ^ 2 * (π y * P y x) - 2 * (f x * f y * (π x * P x y)) := by
    intro x y; rw [← hrev x y]; ring
  simp_rw [e1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have a1 : ∑ x, ∑ y, f x ^ 2 * (π x * P x y) = ip π f f := by
    unfold ip
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, hP.2 x]; ring
  have a2 : ∑ x, ∑ y, f y ^ 2 * (π y * P y x) = ip π f f := by
    rw [Finset.sum_comm]
    unfold ip
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, hP.2 x]; ring
  have a3 : ∑ x, ∑ y, 2 * (f x * f y * (π x * P x y)) = 2 * ip π f (P *ᵥ f) := by
    unfold ip Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  rw [a1, a2, a3]; ring

lemma dir_mono {P Q : Matrix X X ℝ} {π : X → ℝ} (hpos : ∀ x, 0 < π x) (c : ℝ)
    (h : ∀ x y, x ≠ y → P x y ≤ c * Q x y) (f : X → ℝ) :
    dirichletForm P π f ≤ c * dirichletForm Q π f := by
  unfold dirichletForm
  have : ∑ x, ∑ y, (f x - f y) ^ 2 * (π x * P x y) ≤
      c * ∑ x, ∑ y, (f x - f y) ^ 2 * (π x * Q x y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 := h x y hxy
      have h2 : 0 ≤ (f x - f y) ^ 2 * π x := mul_nonneg (sq_nonneg _) (hpos x).le
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  linarith

end CodeSW.Dev.T27

namespace CodeSW
open CodeSW.Dev.Spec CodeSW.Dev.T27 in
theorem chk_theorem_27 {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    (P Q : Matrix X X ℝ) (hP : MarkovMixing.IsStochastic P) (hQ : MarkovMixing.IsStochastic Q)
    (π : X → ℝ) (hπP : MarkovMixing.IsStationary P π) (hπQ : MarkovMixing.IsStationary Q π)
    (huP : ∀ ν : X → ℝ, MarkovMixing.IsStationary P ν → ν = π)
    (huQ : ∀ ν : X → ℝ, MarkovMixing.IsStationary Q ν → ν = π)
    (hπpos : ∀ x, 0 < π x)
    (hrevP : MarkovMixing.DetailedBalance P π) (hrevQ : MarkovMixing.DetailedBalance Q π)
    (c : ℝ) (hc : 0 < c) (hPQ : ∀ x y : X, x ≠ y → P x y ≤ Q x y ∧ Q x y ≤ c * P x y) :
    MarkovMixing.spectralGap P ≤ MarkovMixing.spectralGap Q ∧
      MarkovMixing.spectralGap Q ≤ c * MarkovMixing.spectralGap P := by
  obtain ⟨fP, hfPz, hfPn, hfPe, hfPr⟩ := spec hP hπP huP hπpos hrevP
  obtain ⟨fQ, hfQz, hfQn, hfQe, hfQr⟩ := spec hQ hπQ huQ hπpos hrevQ
  have gap_le : ∀ {R : Matrix X X ℝ}, MarkovMixing.IsStochastic R → MarkovMixing.DetailedBalance R π →
      (∀ f, Mz π f → ip π f (R *ᵥ f) ≤ (1 - MarkovMixing.spectralGap R) * ip π f f) →
      ∀ f, Mz π f → MarkovMixing.spectralGap R * ip π f f ≤ MarkovMixing.dirichletForm R π f := by
    intro R hR hrev hr f hf
    rw [dir_eq hR hrev]
    have := hr f hf
    nlinarith
  have eig : ∀ {R : Matrix X X ℝ}, MarkovMixing.IsStochastic R → MarkovMixing.DetailedBalance R π →
      ∀ f : X → ℝ, ip π f f = 1 → R *ᵥ f = (1 - MarkovMixing.spectralGap R) • f →
      MarkovMixing.dirichletForm R π f = MarkovMixing.spectralGap R := by
    intro R hR hrev f hn he
    rw [dir_eq hR hrev, he, ip_smul_right, hn]; ring
  have eP := eig hP hrevP fP hfPn hfPe
  have eQ := eig hQ hrevQ fQ hfQn hfQe
  have gP := gap_le hP hrevP hfPr
  have gQ := gap_le hQ hrevQ hfQr
  have m1 : ∀ f, MarkovMixing.dirichletForm P π f ≤ MarkovMixing.dirichletForm Q π f := by
    intro f
    have := dir_mono (P := P) (Q := Q) hπpos 1 (fun x y hxy => by simpa using (hPQ x y hxy).1) f
    simpa using this
  have m2 : ∀ f, MarkovMixing.dirichletForm Q π f ≤ c * MarkovMixing.dirichletForm P π f :=
    fun f => dir_mono (P := Q) (Q := P) hπpos c (fun x y hxy => (hPQ x y hxy).2) f
  constructor
  · have h1 := gP fQ hfQz
    rw [hfQn, mul_one] at h1
    have := m1 fQ
    rw [eQ] at this
    linarith
  · have h1 := gQ fP hfPz
    rw [hfPn, mul_one] at h1
    have := m2 fP
    rw [eP] at this
    linarith

end CodeSW
end

theorem solution : type_of% @CodeSW.chk_theorem_27 := @CodeSW.chk_theorem_27
