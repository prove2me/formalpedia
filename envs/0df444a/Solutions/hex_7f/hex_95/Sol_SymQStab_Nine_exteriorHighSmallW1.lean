-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighSmallW1
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:12:31.824107+00:00
-- url     : https://prove2.me/submissions/356196b1-fc7d-45ce-b391-dc34b66a2482

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseKernel noiseOp F9)
open SymQStab.Structure (IsMonotone chi fc W1)

private lemma chi_mul {N : ℕ} (S T : Finset (Fin N)) (x : Fin N → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  unfold chi
  have h1 : ∀ U : Finset (Fin N), (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then 1 else -1) else 1 := by
    intro U
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [hs, ht, Finset.mem_symmDiff] <;> cases x i <;> norm_num

private lemma expect_chi {N : ℕ} (U : Finset (Fin N)) :
    expect (chi U) = if U = ∅ then 1 else 0 := by
  unfold expect chi
  have h1 : ∀ x : Fin N → Bool, (∏ i ∈ U, if x i then (1 : ℝ) else -1) =
      ∏ i : Fin N, if i ∈ U then (if x i then (1 : ℝ) else -1) else 1 := by
    intro x
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if i ∈ U then (if b then (1 : ℝ) else -1) else 1)).symm
  rw [hps]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Fintype.sum_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    norm_num
  · rw [if_neg hU]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have hzero : (∏ j : Fin N, ∑ b : Bool, if j ∈ U then (if b then (1 : ℝ) else -1) else 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, Fintype.sum_bool]
    rw [hzero, zero_div]

private lemma expect_chi_mul {N : ℕ} (S T : Finset (Fin N)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hsd : ∀ A B : Finset (Fin N), (symmDiff A B = ∅ ↔ A = B) := by
    intro A B
    simp only [Finset.ext_iff, Finset.mem_symmDiff, Finset.notMem_empty, iff_false, not_or,
      not_and, Classical.not_not]
    exact forall_congr' fun _ => by tauto
  simp_rw [chi_mul, expect_chi, hsd]

private lemma sum_chi_mul_chi {N : ℕ} (x y : Fin N → Bool) :
    ∑ S : Finset (Fin N), chi S x * chi S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have h1 : ∀ S : Finset (Fin N), chi S x * chi S y =
      ∏ i ∈ S, (if x i = y i then (1 : ℝ) else -1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> norm_num
  simp_rw [h1]
  have hpow : (Finset.univ : Finset (Fin N)).powerset = Finset.univ := by ext S; simp
  rw [← hpow, ← Finset.prod_one_add]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i, x i ≠ y i := by by_contra h; push_neg at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma walsh_expansion {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    f x = ∑ S : Finset (Fin N), fc f S * chi S x := by
  unfold fc expect
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin N → Bool,
      (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * (if x = y then (2 : ℝ) ^ N else 0) := by
    intro y
    have hmul : (∑ S : Finset (Fin N), f y * chi S y * chi S x) =
        f y * ∑ S : Finset (Fin N), chi S x * chi S y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hmul, sum_chi_mul_chi]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

private lemma noiseOp_chi {N : ℕ} (ρ : ℝ) (S : Finset (Fin N)) (x : Fin N → Bool) :
    noiseOp ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold noiseOp noiseKernel chi
  have h1 : ∀ y : Fin N → Bool,
      (∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) * (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
      ∏ i : Fin N, (if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if y i then (1 : ℝ) else -1) else 1) := by
    intro y
    have hS : (∏ i ∈ S, if y i then (1 : ℝ) else -1) =
        ∏ i : Fin N, if i ∈ S then (if y i then (1 : ℝ) else -1) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr (by ext i; simp) fun i _ => rfl
    rw [hS, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
    (if i ∈ S then (if b then (1 : ℝ) else -1) else 1))).symm
  rw [hps]
  have hcoord : ∀ i : Fin N,
      (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)) =
      if i ∈ S then ρ * (if x i then (1 : ℝ) else -1) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hx : x i <;> simp [hi, hx] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  have hfil : Finset.univ.filter (fun i : Fin N => i ∈ S) = S := by ext i; simp
  rw [hfil, Finset.prod_mul_distrib, Finset.prod_const]

private lemma noiseOp_walsh {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = ∑ S : Finset (Fin N), ρ ^ S.card * fc f S * chi S x := by
  have hf : f = fun y => ∑ S : Finset (Fin N), fc f S * chi S y := funext (walsh_expansion f)
  conv_lhs => rw [hf]
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : (∑ y, noiseKernel ρ x y * (fc f S * chi S y)) = fc f S * noiseOp ρ (chi S) x := by
    unfold noiseOp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hS, noiseOp_chi]
  ring

private lemma noiseOp_comp {N : ℕ} (r₁ r₂ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp r₁ (noiseOp r₂ f) x = noiseOp (r₁ * r₂) f x := by
  have h1 : ∀ y, noiseOp r₂ f y = ∑ S : Finset (Fin N), r₂ ^ S.card * fc f S * chi S y :=
    noiseOp_walsh r₂ f
  change ∑ y, noiseKernel r₁ x y * noiseOp r₂ f y = noiseOp (r₁ * r₂) f x
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ S : Finset (Fin N), ∑ y : Fin N → Bool,
      noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y) =
      ∑ S : Finset (Fin N), (r₁ * r₂) ^ S.card * fc f S * chi S x := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS : (∑ y, noiseKernel r₁ x y * (r₂ ^ S.card * fc f S * chi S y)) =
        r₂ ^ S.card * fc f S * noiseOp r₁ (chi S) x := by
      unfold noiseOp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hS, noiseOp_chi, mul_pow]
    ring
  rw [h2, ← noiseOp_walsh]

private lemma expect_sq_noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => (noiseOp ρ f x) ^ 2) =
      ∑ S : Finset (Fin N), ρ ^ (2 * S.card) * fc f S ^ 2 := by
  have hpow : ∀ x, (noiseOp ρ f x) ^ 2 =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (ρ ^ S.card * fc f S) * (ρ ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma parseval_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbool : IsBoolean f) :
    ∑ S : Finset (Fin N), fc f S ^ 2 = 1 := by
  have h := expect_sq_noiseOp 1 f
  have hop1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    rw [noiseOp_walsh]
    simp only [one_pow, one_mul]
    exact (walsh_expansion f x).symm
  have hfsq : ∀ x, f x ^ 2 = 1 := fun x => by rcases hbool x with hx | hx <;> simp [hx]
  simp only [hop1, hfsq, one_pow, one_mul] at h
  have hexp1 : expect (fun _ : Fin N → Bool => (1 : ℝ)) = 1 := by
    unfold expect
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; rw [div_self h2N]
  rw [hexp1] at h
  exact h.symm

private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBoolean g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  have hbdd : ∀ y, |g y| ≤ 1 := fun y => by rcases hg y with h | h <;> simp [h]
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hbdd y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma expect_noiseOp_mul {N : ℕ} (a b : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => noiseOp a f x * noiseOp b f x) =
      ∑ S : Finset (Fin N), a ^ S.card * b ^ S.card * fc f S ^ 2 := by
  have hpow : ∀ x, noiseOp a f x * noiseOp b f x =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x) := by
    intro x
    rw [noiseOp_walsh, noiseOp_walsh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  simp_rw [hpow]
  unfold expect
  have hlin : ∀ S T : Finset (Fin N),
      (∑ x, (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    intro S T
    rw [← Finset.mul_sum]
    unfold expect; ring
  have h1 : (∑ x, ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * (chi S x * chi T x)) / (2 : ℝ) ^ N =
      ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
        (a ^ S.card * fc f S) * (b ^ T.card * fc f T) * expect (fun x => chi S x * chi T x) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => hlin S T
  rw [h1]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [expect_chi_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma noiseOp_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp 1 f x = f x := by
  rw [noiseOp_walsh]
  simp only [one_pow, one_mul]
  exact (walsh_expansion f x).symm

private lemma expect_mono {N : ℕ} {f h : (Fin N → Bool) → ℝ} (hfh : ∀ x, f x ≤ h x) :
    expect f ≤ expect h := by
  unfold expect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hfh x) (by positivity)

private lemma expect_affine {N : ℕ} (c₀ c₁ c₂ : ℝ) (f h : (Fin N → Bool) → ℝ) :
    expect (fun x => c₀ + c₁ * f x + c₂ * h x) = c₀ + c₁ * expect f + c₂ * expect h := by
  unfold expect
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast
  field_simp

/-- The Parseval quadratic lower bound
`E[(1 - |T_ρ g|)(1 + |T_ρ g| - ρ²)] ≥ (1 - ρ)(1 + ρ - W₁(g) ρ²)`. -/
private lemma quad_lower {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) ≤
      expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
  set f : (Fin N → Bool) → ℝ := noiseOp ρ g with hf
  have hpt : ∀ x, (1 - ρ ^ 2) + (-1) * (f x * f x) + ρ ^ 2 * (f x * g x) ≤
      (1 - |f x|) * (1 + |f x| - ρ ^ 2) := by
    intro x
    have hfg : f x * g x ≤ |f x| := by
      rcases hbool x with h | h <;> rw [h]
      · simpa using le_abs_self (f x)
      · simpa using neg_le_abs (f x)
    have hsq : f x * f x = |f x| ^ 2 := by rw [sq_abs]; ring
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left hfg hρ2]
  have hE := expect_mono hpt
  rw [expect_affine] at hE
  have hff : expect (fun x => f x * f x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2 := expect_noiseOp_mul ρ ρ g
  have hfg : expect (fun x => f x * g x) =
      ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [← expect_noiseOp_mul ρ 1 g]
    simp_rw [noiseOp_one]
    rfl
  rw [hff, hfg] at hE
  have hfc0 : fc g ∅ = 0 := by
    unfold fc expect chi IsBalanced at *
    simp [hbal]
  have hW1_eq : W1 g = ∑ S : Finset (Fin N), if S.card = 1 then fc g S ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    unfold W1
    refine Finset.sum_bij (fun i _ => ({i} : Finset (Fin N))) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i _ j _ h; simpa using h
    · intro S hS
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
    · intro i _; rfl
  have hcomb : (ρ ^ 3 - ρ ^ 2) * W1 g ≤
      -(∑ S : Finset (Fin N), ρ ^ S.card * ρ ^ S.card * fc g S ^ 2) +
        ρ ^ 2 * ∑ S : Finset (Fin N), ρ ^ S.card * 1 ^ S.card * fc g S ^ 2 := by
    rw [hW1_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    simp only [one_pow, mul_one]
    by_cases h1 : S.card = 1
    · rw [if_pos h1, h1]; ring_nf; exact le_refl _
    · rw [if_neg h1, mul_zero]
      by_cases hS0 : S = ∅
      · subst hS0; simp [hfc0]
      · have hcard : 2 ≤ S.card := by
          have := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
          omega
        have hpow : ρ ^ S.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 hcard
        have hk : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 _
        have := mul_le_mul_of_nonneg_left hpow hk
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (fc g S))]
  have hid : (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) = (1 - ρ ^ 2) + (ρ ^ 3 - ρ ^ 2) * W1 g := by ring
  rw [hid]
  linarith

/-- `255 - F₉(t) = (1 - |t|) Q(|t|)` with `Q` the positive-coefficient septic below. -/
private lemma F9_factor (t : ℝ) :
    255 - F9 t = (1 - |t|) * (9 * |t| ^ 7 + 9 * |t| ^ 6 + 93 * |t| ^ 5 + 93 * |t| ^ 4 +
      219 * |t| ^ 3 + 219 * |t| ^ 2 + 255 * |t| + 255) := by
  have ht : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hF : F9 t = 36 * t ^ 2 + 126 * (t ^ 2) ^ 2 + 84 * (t ^ 2) ^ 3 + 9 * (t ^ 2) ^ 4 := by
    unfold F9; ring
  rw [hF, ht]
  ring

private lemma pointwise_defect {ρ c a t : ℝ} (hc : 0 ≤ c) (ha : 1 - ρ ^ 2 ≤ a)
    (hQ : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * (u + a) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255)
    (ht : |t| ≤ 1) :
    c * ((1 - |t|) * (1 + |t| - ρ ^ 2)) ≤ 255 - F9 t := by
  rw [F9_factor]
  have hu0 : 0 ≤ |t| := abs_nonneg t
  have h1u : 0 ≤ 1 - |t| := by linarith
  have hq := hQ |t| hu0 ht
  have hle : 1 + |t| - ρ ^ 2 ≤ |t| + a := by linarith
  calc c * ((1 - |t|) * (1 + |t| - ρ ^ 2)) = (c * (1 - |t|)) * (1 + |t| - ρ ^ 2) := by ring
    _ ≤ (c * (1 - |t|)) * (|t| + a) := mul_le_mul_of_nonneg_left hle (mul_nonneg hc h1u)
    _ = (1 - |t|) * (c * (|t| + a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq h1u

private lemma core {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ c a : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 ≤ c) (ha : 1 - ρ ^ 2 ≤ a)
    (hQ : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * (u + a) ≤
      9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255)
    (hW : W1 g ≤ 1 / 2)
    (hnum : 9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 + 219 * ρ ^ 3 + 219 * ρ ^ 2 +
      255 * ρ + 255 < c * (1 + ρ - ρ ^ 2 / 2)) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; linarith
  have hpt : ∀ x, 255 + (-1) * F9 (noiseOp ρ g x) + 0 * F9 (noiseOp ρ g x) ≥
      c * ((1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
    intro x
    have := pointwise_defect (t := noiseOp ρ g x) hc ha hQ (abs_noiseOp_le_one hρabs hbool x)
    linarith
  have hE := expect_mono hpt
  rw [expect_affine] at hE
  have hcm : expect (fun x => c * ((1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))) =
      c * expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) := by
    have := expect_affine 0 c 0
      (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))
      (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2))
    simpa using this
  rw [hcm] at hE
  have hq := quad_lower hbal hbool hρ0 hρ1.le
  have h1ρ : 0 < 1 - ρ := by linarith
  have hWρ : (1 - ρ) * (1 + ρ - ρ ^ 2 / 2) ≤ (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ h1ρ.le
    nlinarith [sq_nonneg ρ]
  have hcq : c * ((1 - ρ) * (1 + ρ - ρ ^ 2 / 2)) ≤
      c * expect (fun x => (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hWρ.trans hq) hc
  have hF9ρ : F9 ρ = 255 - (1 - ρ) * (9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 +
      219 * ρ ^ 3 + 219 * ρ ^ 2 + 255 * ρ + 255) := by
    unfold F9; ring
  have hstrict := mul_lt_mul_of_pos_left hnum h1ρ
  rw [hF9ρ]
  nlinarith

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool _hmono _hndict hW hlo hhi
  have hρ0 : 0 ≤ ρ := by linarith
  rcases le_or_gt ρ (97 / 100) with hmid | hmid
  · refine core (c := 740) (a := 31 / 256) hbal hbool hρ0 hhi (by norm_num) ?_ ?_ hW ?_
    · nlinarith
    · intro u h0 h1
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (u - 53/100),
        mul_nonneg h0 (sq_nonneg (u - 53/100)),
        pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7]
    · have hk : ∀ k : ℕ, ρ ^ k ≤ (97 / 100) ^ k := fun k => pow_le_pow_left₀ hρ0 hmid k
      have hq : (1 + 15 / 16 - (15 / 16) ^ 2 / 2 : ℝ) ≤ 1 + ρ - ρ ^ 2 / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hlo.le) (by linarith : (0 : ℝ) ≤ 2 - ρ - 15 / 16)]
      have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
      have h6 := hk 6; have h7 := hk 7
      norm_num at h2 h3 h4 h5 h6 h7 hq ⊢
      linarith
  · refine core (c := 800) (a := 591 / 10000) hbal hbool hρ0 hhi (by norm_num) ?_ ?_ hW ?_
    · nlinarith
    · intro u h0 h1
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (u - 57/100),
        mul_nonneg h0 (sq_nonneg (u - 57/100)),
        pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7]
    · have hk : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0 hhi.le
      have hq : (1 + 97 / 100 - (97 / 100) ^ 2 / 2 : ℝ) ≤ 1 + ρ - ρ ^ 2 / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hmid.le) (by linarith : (0 : ℝ) ≤ 2 - ρ - 97 / 100)]
      have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5
      have h6 := hk 6; have h7 := hk 7
      norm_num at hq ⊢
      linarith
