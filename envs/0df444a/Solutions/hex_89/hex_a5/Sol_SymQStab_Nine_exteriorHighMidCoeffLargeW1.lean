-- Prove2me | solution 1 for SymQStab.Nine.exteriorHighMidCoeffLargeW1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T10:06:43.970922+00:00
-- url     : https://prove2.me/submissions/ad49c93c-4d74-47a0-8a96-f27643d1c99d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_ad.hex_9f.Def_GeneralCK_statement
import Theorems.hex_bd.hex_e4.Thm_GeneralCK_mostInformativeBooleanFunction
import Theorems.hex_38.hex_23.Thm_SymQStab_Nine_levelOneCapMidCoeff
import Theorems.hex_e9.hex_77.Thm_SymQStab_Nine_exteriorHighMidCoeffMidBand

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


/-! ## Flipping one coordinate -/

private def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma sg_true : sg true = 1 := rfl
@[simp] private lemma sg_false : sg false = -1 := rfl
@[simp] private lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
private lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

private def flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) : Fin N → Bool :=
  Function.update x i (!x i)

@[simp] private lemma flipAt_self {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i x i = !x i := by simp [flipAt]

private lemma flipAt_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) (x : Fin N → Bool) :
    flipAt i x j = x j := by simp [flipAt, Function.update_of_ne h]

private lemma flipAt_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    flipAt i (flipAt i x) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [flipAt_ne hj, flipAt_ne hj]

@[simp] private lemma update_flipAt {N : ℕ} (i : Fin N) (x : Fin N → Bool) (b : Bool) :
    Function.update (flipAt i x) i b = Function.update x i b := by
  simp [flipAt]

private def flipEquiv {N : ℕ} (i : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) :=
  ⟨flipAt i, flipAt i, flipAt_flipAt i, flipAt_flipAt i⟩

private lemma sum_flip {N : ℕ} (i : Fin N) (F : (Fin N → Bool) → ℝ) :
    ∑ x, F (flipAt i x) = ∑ x, F x :=
  Equiv.sum_comp (flipEquiv i) F

private lemma sum_sg_mul_eq_zero {N : ℕ} (i : Fin N) (h : (Fin N → Bool) → ℝ)
    (hh : ∀ y, h (flipAt i y) = h y) :
    ∑ x, sg (x i) * h x = 0 := by
  have e := sum_flip i (fun x => sg (x i) * h x)
  simp only [flipAt_self, sg_not, hh, neg_mul, Finset.sum_neg_distrib] at e
  linarith


/-! ## The two sections of `g` along a coordinate -/

/-- `Ap x = 1` iff `g` equals `+1` on the lower point of the `i`-edge through `x`. -/
private noncomputable def Ap {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i false) = 1 then 1 else 0

/-- `Am x = 1` iff `g` equals `-1` on the upper point of the `i`-edge through `x`. -/
private noncomputable def Am {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  if g (Function.update x i true) = -1 then 1 else 0

private lemma Ap_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i (flipAt i x) = Ap g i x := by simp [Ap]

private lemma Am_flip {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i (flipAt i x) = Am g i x := by simp [Am]

private lemma Ap_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Ap g i x = 0 ∨ Ap g i x = 1 := by unfold Ap; split_ifs <;> simp

private lemma Am_cases {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    Am g i x = 0 ∨ Am g i x = 1 := by unfold Am; split_ifs <;> simp

private lemma Ap_Am_le {N : ℕ} {g : (Fin N → Bool) → ℝ} (hmono : IsMonotone g) (i : Fin N)
    (x : Fin N → Bool) : Ap g i x + Am g i x ≤ 1 := by
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) := by
    refine hmono _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  unfold Ap Am
  split_ifs with h1 h2
  · rw [h1, h2] at hle; norm_num at hle
  all_goals norm_num

private lemma decomp {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbool : IsBoolean g) (i : Fin N)
    (x : Fin N → Bool) :
    g x = sg (x i) * (1 - Ap g i x - Am g i x) + Ap g i x - Am g i x := by
  cases hx : x i
  · have hu : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    have hA : Ap g i x = if g x = 1 then 1 else 0 := by simp [Ap, hu]
    rw [hA, sg_false]
    rcases hbool x with h | h
    · rw [if_pos h, h]; ring
    · rw [if_neg (by rw [h]; norm_num), h]; ring
  · have hu : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    have hB : Am g i x = if g x = -1 then 1 else 0 := by simp [Am, hu]
    rw [hB, sg_true]
    rcases hbool x with h | h
    · rw [if_neg (by rw [h]; norm_num), h]; ring
    · rw [if_pos h, h]; ring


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


/-- For monotone `g`, every level-one coefficient is nonnegative:
`ĝ(i) = E[1 - A₊ - A₋] ≥ 0`. -/
private lemma fc_single_nonneg {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbool : IsBoolean g) (hmono : IsMonotone g) (i : Fin N) : 0 ≤ fc g {i} := by
  have hchi : ∀ x : Fin N → Bool, chi {i} x = sg (x i) := fun x => by
    unfold chi; rw [Finset.prod_singleton]; rfl
  have hsumgc : ∑ x, g x * chi {i} x = ∑ x, (1 - Ap g i x - Am g i x) +
      ∑ x, sg (x i) * Ap g i x - ∑ x, sg (x i) * Am g i x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchi, decomp hbool i x]
    linear_combination (1 - Ap g i x - Am g i x) * sg_sq (x i)
  have hz2 : ∑ x, sg (x i) * Ap g i x = 0 := sum_sg_mul_eq_zero i _ (Ap_flip g i)
  have hz3 : ∑ x, sg (x i) * Am g i x = 0 := sum_sg_mul_eq_zero i _ (Am_flip g i)
  have hnn : 0 ≤ ∑ x, (1 - Ap g i x - Am g i x) :=
    Finset.sum_nonneg fun x _ => by linarith [Ap_Am_le hmono i x]
  have h1 : fc g {i} = (∑ x, g x * chi {i} x) / 2 ^ N := rfl
  rw [h1, hsumgc, hz2, hz3]
  exact div_nonneg (by linarith) (by positivity)


/-! ## Balanced Courtade–Kumar from the platform's general Courtade–Kumar theorem -/

private lemma ck_kernel_sum {N : ℕ} (p : ℝ) (y : Fin N → Bool) :
    ∑ x, GeneralCK.noiseKernel p x y = 1 := by
  unfold GeneralCK.noiseKernel
  rw [← Fintype.prod_sum (fun i b => if b = y i then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases h : y i <;> simp

private lemma ck_kernel_eq {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    GeneralCK.noiseKernel ((1 - ρ) / 2) x y = noiseKernel ρ y x := by
  unfold GeneralCK.noiseKernel noiseKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i
  · rw [if_pos h, if_pos h.symm]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The balanced Courtade–Kumar inequality in expectation form, from the platform's
general Courtade–Kumar theorem. -/
private lemma ck_expect {N : ℕ} {g : (Fin N → Bool) → ℝ} (hbal : IsBalanced g)
    (hbool : IsBoolean g) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    Real.binEntropy ((1 - ρ) / 2) ≤
      expect (fun y => Real.binEntropy ((1 + noiseOp ρ g y) / 2)) := by
  set p : ℝ := (1 - ρ) / 2 with hp
  set f : (Fin N → Bool) → Bool := fun x => decide (g x = 1) with hf
  have hCK := GeneralCK.mostInformativeBooleanFunction N f p (by rw [hp]; linarith)
    (by rw [hp]; linarith)
  set c : ℝ := (2 : ℝ) ^ (-(N : ℤ)) with hc
  have hcpos : 0 < c := by positivity
  have hc2 : c * 2 ^ N = 1 := by
    rw [hc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  -- π(y) = P(f = true | y)
  set π : (Fin N → Bool) → ℝ := fun y => ∑ x, if f x = true then
      GeneralCK.noiseKernel p x y else 0 with hπ
  have hπc : ∀ y, ∑ x, (if f x = false then GeneralCK.noiseKernel p x y else 0) = 1 - π y := by
    intro y
    rw [← ck_kernel_sum p y, hπ, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f x <;> simp
  have hπT : ∀ y, (1 + noiseOp ρ g y) / 2 = π y := by
    intro y
    have hg : ∀ x, g x = 2 * (if f x = true then 1 else 0) - 1 := by
      intro x
      rcases hbool x with h | h <;> simp only [hf, h, decide_true, decide_eq_true_eq] <;> norm_num
    have : noiseOp ρ g y = 2 * π y - 1 := by
      unfold noiseOp
      rw [hπ, ← ck_kernel_sum p y, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ck_kernel_eq ρ x y, hg x]
      split_ifs <;> ring
    rw [this]; ring
  -- marginal of f(X)
  have hcount : ∑ x, (if f x = true then (1 : ℝ) else 0) = 2 ^ N / 2 := by
    have hsplit : ∀ x, g x = 2 * (if f x = true then (1 : ℝ) else 0) - 1 := by
      intro x
      rcases hbool x with h | h <;> simp only [hf, h, decide_true, decide_eq_true_eq] <;> norm_num
    have hsum : ∑ x, g x = 2 * ∑ x, (if f x = true then (1 : ℝ) else 0) - 2 ^ N := by
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    have := hbal
    unfold IsBalanced at this
    linarith
  have hmargT : ∑ y, GeneralCK.jointMass f p true y = 1 / 2 := by
    unfold GeneralCK.jointMass
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ x, ∑ y, (if f x = true then GeneralCK.noiseKernel p x y else 0) =
        if f x = true then 1 else 0 := by
      intro x
      split_ifs
      · rw [show (fun y => GeneralCK.noiseKernel p x y) = fun y =>
            GeneralCK.noiseKernel p y x from ?_]
        · exact ck_kernel_sum p x
        · funext y
          unfold GeneralCK.noiseKernel
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h : x i = y i
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (Ne.symm h)]
      · simp
    simp_rw [this]
    rw [hcount, ← hc2, ← hc]
    field_simp
  have hmargF : ∑ y, GeneralCK.jointMass f p false y = 1 / 2 := by
    have htot : ∑ y, GeneralCK.jointMass f p true y + ∑ y, GeneralCK.jointMass f p false y
        = 1 := by
      rw [← Finset.sum_add_distrib]
      unfold GeneralCK.jointMass
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      have : ∀ y x, ((if f x = true then GeneralCK.noiseKernel p x y else 0) +
          if f x = false then GeneralCK.noiseKernel p x y else 0) =
          GeneralCK.noiseKernel p x y := by
        intro y x; cases f x <;> simp
      simp_rw [this, ck_kernel_sum, mul_one]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, hc2]
    linarith
  have hYmarg : ∀ y, ∑ b, GeneralCK.jointMass f p b y = c := by
    intro y
    rw [Fintype.sum_bool]
    unfold GeneralCK.jointMass
    rw [← mul_add, ← Finset.sum_add_distrib]
    have : ∀ x, ((if f x = true then GeneralCK.noiseKernel p x y else 0) +
        if f x = false then GeneralCK.noiseKernel p x y else 0) =
        GeneralCK.noiseKernel p x y := by
      intro x; cases f x <;> simp
    simp_rw [this, ck_kernel_sum, mul_one]
    exact hc.symm
  have hjointT : ∀ y, GeneralCK.jointMass f p true y = c * π y := fun y => rfl
  have hjointF : ∀ y, GeneralCK.jointMass f p false y = c * (1 - π y) := by
    intro y; unfold GeneralCK.jointMass; rw [hπc y]
  have hjoint : (∑ bp : Bool × (Fin N → Bool), Real.negMulLog
      (GeneralCK.jointMass f p bp.1 bp.2)) =
      ∑ y, (c * Real.binEntropy (π y) + Real.negMulLog c) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hjointT, hjointF, Real.negMulLog_mul, Real.negMulLog_mul,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold GeneralCK.mutualInformation GeneralCK.entropy GeneralCK.H at hCK
  rw [hjoint, Fintype.sum_bool] at hCK
  beta_reduce at hCK
  rw [hmargT, hmargF] at hCK
  simp_rw [hYmarg] at hCK
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hCK
  have hhalf : Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2) = Real.log 2 := by
    simp [Real.negMulLog, Real.log_inv]; ring
  rw [hhalf, div_self hlog2.ne'] at hCK
  have key : Real.binEntropy p ≤ c * ∑ y, Real.binEntropy (π y) := by
    have e : 1 + (∑ x : Fin N → Bool, Real.negMulLog c) / Real.log 2 -
        (c * ∑ i, Real.binEntropy (π i) + ∑ x : Fin N → Bool, Real.negMulLog c) / Real.log 2 =
        1 - (c * ∑ i, Real.binEntropy (π i)) / Real.log 2 := by ring
    rw [e, sub_le_sub_iff_left, div_le_div_iff_of_pos_right hlog2] at hCK
    exact hCK
  unfold expect
  simp_rw [hπT]
  rw [div_eq_mul_inv, mul_comm, ← zpow_natCast, ← zpow_neg]
  linarith [key]


/-! ## Exact Bernstein certificates for the tail polynomials -/

private lemma tailPolyA (u : ℝ) (h0 : (31 / 32 : ℝ) ≤ u) (h1 : u ≤ (1 : ℝ)) :
    810 * (u + 1 / 32768) + 243 ≤ (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (31 / 32 : ℝ) + (1 / 32 : ℝ) * s := ⟨(u - (31 / 32 : ℝ)) / (1 / 32 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (1884707539191 / 34359738368 : ℝ) * s ^ 0 * (1 - s) ^ 7 +
      (57120882057 / 134217728 : ℝ) * s ^ 1 * (1 - s) ^ 6 +
      (2944510731 / 2097152 : ℝ) * s ^ 2 * (1 - s) ^ 5 +
      (167535555 / 65536 : ℝ) * s ^ 3 * (1 - s) ^ 4 +
      (45496497 / 16384 : ℝ) * s ^ 4 * (1 - s) ^ 3 +
      (29507271 / 16384 : ℝ) * s ^ 5 * (1 - s) ^ 2 +
      (10586349 / 16384 : ℝ) * s ^ 6 * (1 - s) ^ 1 +
      (1621611 / 16384 : ℝ) * s ^ 7 * (1 - s) ^ 0 := by positivity
  have key : (9 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 7 + 9 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 6 + 93 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 5 + 93 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 4 + 219 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 3 + 219 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) ^ 2 + 255 * ((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) + 255) - (810 * (((31 / 32 : ℝ) + (1 / 32 : ℝ) * s) + 1 / 32768) + 243) =
      (1884707539191 / 34359738368 : ℝ) * s ^ 0 * (1 - s) ^ 7 +
      (57120882057 / 134217728 : ℝ) * s ^ 1 * (1 - s) ^ 6 +
      (2944510731 / 2097152 : ℝ) * s ^ 2 * (1 - s) ^ 5 +
      (167535555 / 65536 : ℝ) * s ^ 3 * (1 - s) ^ 4 +
      (45496497 / 16384 : ℝ) * s ^ 4 * (1 - s) ^ 3 +
      (29507271 / 16384 : ℝ) * s ^ 5 * (1 - s) ^ 2 +
      (10586349 / 16384 : ℝ) * s ^ 6 * (1 - s) ^ 1 +
      (1621611 / 16384 : ℝ) * s ^ 7 * (1 - s) ^ 0 := by ring
  linarith

private lemma tailPolyB1 (u : ℝ) (h0 : (0 : ℝ) ≤ u) (h1 : u ≤ (1 / 2 : ℝ)) :
    810 * (1 - u) * (u + 1 / 32768) + (2859 / 100 : ℝ) ≤ (1 - u) * (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (0 : ℝ) + (1 / 2 : ℝ) * s := ⟨(u - (0 : ℝ)) / (1 / 2 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (92727411 / 409600 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (1151872701 / 819200 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3028889091 / 819200 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (4369477857 / 819200 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (748261743 / 163840 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1918163607 / 819200 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (563597241 / 819200 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (84413451 / 819200 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (4648947 / 819200 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by positivity
  have key : (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * (9 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 7 + 9 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 6 + 93 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 5 + 93 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 4 + 219 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 3 + 219 * ((0 : ℝ) + (1 / 2 : ℝ) * s) ^ 2 + 255 * ((0 : ℝ) + (1 / 2 : ℝ) * s) + 255) - (810 * (1 - ((0 : ℝ) + (1 / 2 : ℝ) * s)) * (((0 : ℝ) + (1 / 2 : ℝ) * s) + 1 / 32768) + (2859 / 100 : ℝ)) =
      (92727411 / 409600 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (1151872701 / 819200 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (3028889091 / 819200 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (4369477857 / 819200 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (748261743 / 163840 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (1918163607 / 819200 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (563597241 / 819200 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (84413451 / 819200 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (4648947 / 819200 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by ring
  linarith

private lemma tailPolyB2 (u : ℝ) (h0 : (1 / 2 : ℝ) ≤ u) (h1 : u ≤ (3 / 4 : ℝ)) :
    810 * (1 - u) * (u + 1 / 32768) + (2461 / 100 : ℝ) ≤ (1 - u) * (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (1 / 2 : ℝ) + (1 / 4 : ℝ) * s := ⟨(u - (1 / 2 : ℝ)) / (1 / 4 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (7909363 / 819200 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (79327933 / 1638400 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (163808003 / 1638400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (190579681 / 1638400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (32374159 / 327680 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (126713431 / 1638400 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (80495753 / 1638400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (29534683 / 1638400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2081113 / 819200 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by positivity
  have key : (1 - ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s)) * (9 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 7 + 9 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 6 + 93 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 5 + 93 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 4 + 219 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 3 + 219 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) ^ 2 + 255 * ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) + 255) - (810 * (1 - ((1 / 2 : ℝ) + (1 / 4 : ℝ) * s)) * (((1 / 2 : ℝ) + (1 / 4 : ℝ) * s) + 1 / 32768) + (2461 / 100 : ℝ)) =
      (7909363 / 819200 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (79327933 / 1638400 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (163808003 / 1638400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (190579681 / 1638400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (32374159 / 327680 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (126713431 / 1638400 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (80495753 / 1638400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (29534683 / 1638400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (2081113 / 819200 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by ring
  linarith

private lemma tailPolyB3 (u : ℝ) (h0 : (3 / 4 : ℝ) ≤ u) (h1 : u ≤ (7 / 8 : ℝ)) :
    810 * (1 - u) * (u + 1 / 32768) + (397 / 25 : ℝ) ≤ (1 - u) * (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (3 / 4 : ℝ) + (1 / 8 : ℝ) * s := ⟨(u - (3 / 4 : ℝ)) / (1 / 8 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (9232729 / 819200 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (299210453 / 3276800 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1055555173 / 3276800 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (2110322171 / 3276800 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (2083726181 / 2621440 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (4044438067 / 6553600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7663647209 / 26214400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2004638899 / 26214400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3485670623 / 419430400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by positivity
  have key : (1 - ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * (9 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 7 + 9 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 6 + 93 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 5 + 93 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 4 + 219 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 3 + 219 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) ^ 2 + 255 * ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) + 255) - (810 * (1 - ((3 / 4 : ℝ) + (1 / 8 : ℝ) * s)) * (((3 / 4 : ℝ) + (1 / 8 : ℝ) * s) + 1 / 32768) + (397 / 25 : ℝ)) =
      (9232729 / 819200 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (299210453 / 3276800 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (1055555173 / 3276800 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (2110322171 / 3276800 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (2083726181 / 2621440 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (4044438067 / 6553600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (7663647209 / 26214400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (2004638899 / 26214400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (3485670623 / 419430400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by ring
  linarith

private lemma tailPolyB4 (u : ℝ) (h0 : (7 / 8 : ℝ) ≤ u) (h1 : u ≤ (15 / 16 : ℝ)) :
    810 * (1 - u) * (u + 1 / 32768) + (973 / 100 : ℝ) ≤ (1 - u) * (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (7 / 8 : ℝ) + (1 / 16 : ℝ) * s := ⟨(u - (7 / 8 : ℝ)) / (1 / 16 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (6065167583 / 419430400 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (11606727991 / 104857600 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (154088085449 / 419430400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (289025868673 / 419430400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (534686249081 / 671088640 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (971703197617 / 1677721600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1724509138409 / 6710886400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (422943886999 / 6710886400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (690839838623 / 107374182400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by positivity
  have key : (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * (9 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 7 + 9 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 6 + 93 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 5 + 93 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 4 + 219 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 3 + 219 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) ^ 2 + 255 * ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + 255) - (810 * (1 - ((7 / 8 : ℝ) + (1 / 16 : ℝ) * s)) * (((7 / 8 : ℝ) + (1 / 16 : ℝ) * s) + 1 / 32768) + (973 / 100 : ℝ)) =
      (6065167583 / 419430400 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (11606727991 / 104857600 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (154088085449 / 419430400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (289025868673 / 419430400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (534686249081 / 671088640 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (971703197617 / 1677721600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (1724509138409 / 6710886400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (422943886999 / 6710886400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (690839838623 / 107374182400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by ring
  linarith

private lemma tailPolyB5 (u : ℝ) (h0 : (15 / 16 : ℝ) ≤ u) (h1 : u ≤ (31 / 32 : ℝ)) :
    810 * (1 - u) * (u + 1 / 32768) + (144 / 25 : ℝ) ≤ (1 - u) * (9 * u ^ 7 + 9 * u ^ 6 + 93 * u ^ 5 + 93 * u ^ 4 + 219 * u ^ 3 + 219 * u ^ 2 + 255 * u + 255) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, u = (15 / 16 : ℝ) + (1 / 32 : ℝ) * s := ⟨(u - (15 / 16 : ℝ)) / (1 / 32 : ℝ), by field_simp; ring⟩
  have hs0 : 0 ≤ s := by nlinarith
  have hs1 : 0 ≤ 1 - s := by nlinarith
  have hpos : 0 ≤ (1117115342751 / 107374182400 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2079182750127 / 26843545600 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (26829373994553 / 107374182400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (48876071847081 / 107374182400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (87723334729497 / 171798691840 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (154431878317449 / 429496729600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (264858135009273 / 1717986918400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (62518166911503 / 1717986918400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (97523424665631 / 27487790694400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by positivity
  have key : (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (9 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 7 + 9 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 6 + 93 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 5 + 93 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 4 + 219 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 3 + 219 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) ^ 2 + 255 * ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + 255) - (810 * (1 - ((15 / 16 : ℝ) + (1 / 32 : ℝ) * s)) * (((15 / 16 : ℝ) + (1 / 32 : ℝ) * s) + 1 / 32768) + (144 / 25 : ℝ)) =
      (1117115342751 / 107374182400 : ℝ) * s ^ 0 * (1 - s) ^ 8 +
      (2079182750127 / 26843545600 : ℝ) * s ^ 1 * (1 - s) ^ 7 +
      (26829373994553 / 107374182400 : ℝ) * s ^ 2 * (1 - s) ^ 6 +
      (48876071847081 / 107374182400 : ℝ) * s ^ 3 * (1 - s) ^ 5 +
      (87723334729497 / 171798691840 : ℝ) * s ^ 4 * (1 - s) ^ 4 +
      (154431878317449 / 429496729600 : ℝ) * s ^ 5 * (1 - s) ^ 3 +
      (264858135009273 / 1717986918400 : ℝ) * s ^ 6 * (1 - s) ^ 2 +
      (62518166911503 / 1717986918400 : ℝ) * s ^ 7 * (1 - s) ^ 1 +
      (97523424665631 / 27487790694400 : ℝ) * s ^ 8 * (1 - s) ^ 0 := by ring
  linarith



/-! ## Entropy bounds -/

private lemma binEnt_le_aux (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    Real.binEntropy q ≤ q - q * Real.log q := by
  rcases h0.eq_or_lt with rfl | hq
  · simp
  have h1q : 0 < 1 - q := by linarith
  have hl : 1 - (1 - q)⁻¹ ≤ Real.log (1 - q) := Real.one_sub_inv_le_log_of_pos h1q
  have e : (1 - q) * (1 - (1 - q)⁻¹) = -q := by field_simp; ring
  have hm : -q ≤ (1 - q) * Real.log (1 - q) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hl h1q.le
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  linarith

/-- Near the endpoint: `h(q) ≤ ε/2 + q log(2/ε)` (tangent line of `-q log q` at `ε/2`). -/
private lemma binEnt_le_tangent (q ε : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (hε : 0 < ε) :
    Real.binEntropy q ≤ ε / 2 + q * Real.log (2 / ε) := by
  have hL : Real.log (2 / ε) = -Real.log (ε / 2) := by
    rw [← Real.log_inv, inv_div]
  rcases h0.eq_or_lt with rfl | hq
  · simp; linarith
  have ha : 0 < ε / 2 := by linarith
  have h2 : Real.log ((ε / 2) / q) ≤ (ε / 2) / q - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ha hq)
  rw [Real.log_div ha.ne' hq.ne'] at h2
  have h3 : q * (Real.log (ε / 2) - Real.log q) ≤ q * ((ε / 2) / q - 1) :=
    mul_le_mul_of_nonneg_left h2 hq.le
  have h4 : q * ((ε / 2) / q - 1) = ε / 2 - q := by field_simp
  have := binEnt_le_aux q h0 h1
  rw [hL]
  nlinarith

private lemma binEnt_ge (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    -(p * Real.log p) ≤ Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have := Real.negMulLog_nonneg (x := 1 - p) (by linarith) (by linarith)
  simp only [Real.negMulLog] at this ⊢
  linarith

/-- Away from the endpoint: on `[0, 2^{-k}]` (`k ≥ 1`), `h(q) ≤ 2^{-k} (1 + k log 2)`. -/
private lemma binEnt_le_dyadic (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (h0 : 0 ≤ q)
    (h1 : q ≤ (1 / 2) ^ k) :
    Real.binEntropy q ≤ (1 / 2) ^ k * (1 + k * Real.log 2) := by
  have hpk : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hpos : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hmono : Real.binEntropy q ≤ Real.binEntropy ((1 / 2) ^ k) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨hpos.le, by norm_num; linarith⟩ h1
  have hb := binEnt_le_aux ((1 / 2) ^ k) hpos.le (by linarith)
  have hlog : Real.log ((1 / 2 : ℝ) ^ k) = -(k * Real.log 2) := by
    rw [Real.log_pow, one_div, Real.log_inv]; ring
  rw [hlog] at hb
  linarith

/-! ## Pointwise defect inequality on the tail `ρ ∈ (1 - 2^{-16}, 1)` -/

private lemma log_tail_ge {ρ : ℝ} (hρ0 : 65535 / 65536 < ρ) (hρ1 : ρ < 1) :
    17 * Real.log 2 ≤ Real.log (2 / (1 - ρ)) := by
  have hε : 0 < 1 - ρ := by linarith
  have h17 : (2 : ℝ) ^ 17 ≤ 2 / (1 - ρ) := by
    rw [le_div_iff₀ hε]; norm_num; linarith
  calc 17 * Real.log 2 = Real.log ((2 : ℝ) ^ 17) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log (2 / (1 - ρ)) := Real.log_le_log (by norm_num) h17

private lemma pointwise_tail {ρ t : ℝ} (hρ0 : 65535 / 65536 < ρ) (hρ1 : ρ < 1) (ht : |t| ≤ 1) :
    810 * ((1 - |t|) * (1 + |t| - ρ ^ 2)) +
      486 / Real.log (2 / (1 - ρ)) * Real.binEntropy ((1 + t) / 2) ≤
      255 - F9 t + 486 / Real.log (2 / (1 - ρ)) * ((1 - ρ) / 2) := by
  set ε := 1 - ρ with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set L := Real.log (2 / ε) with hLdef
  have hL17 : 17 * Real.log 2 ≤ L := log_tail_ge hρ0 hρ1
  have hl2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  have hLpos : 0 < L := by linarith
  set c3 := 486 / L with hc3
  have hc3pos : 0 < c3 := by positivity
  have hc3max : c3 * (17 * Real.log 2) ≤ 486 := by
    rw [hc3, div_mul_eq_mul_div, div_le_iff₀ hLpos]; nlinarith
  set u := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have hent : Real.binEntropy ((1 + t) / 2) = Real.binEntropy ((1 - u) / 2) := by
    rcases le_or_gt 0 t with h | h
    · rw [hu, abs_of_nonneg h, ← Real.binEntropy_one_sub]; ring_nf
    · rw [hu, abs_of_neg h]; ring_nf
  rw [hent, F9_factor t, ← hu]
  have hρ2 : 1 + u - ρ ^ 2 ≤ u + 1 / 32768 := by nlinarith
  have h1u : 0 ≤ 1 - u := by linarith
  have hq0 : 0 ≤ (1 - u) / 2 := by linarith
  have hεc : 0 ≤ c3 * (ε / 2) := by positivity
  have hP : 810 * ((1 - u) * (1 + u - ρ ^ 2)) ≤ 810 * (1 - u) * (u + 1 / 32768) := by
    nlinarith [mul_le_mul_of_nonneg_left hρ2 h1u]
  -- dyadic piece bound: `c3 * h ≤ B` whenever `h ≤ (1/2)^k (1 + k log 2)`
  have hpiece : ∀ (k : ℕ) (B : ℝ), 1 ≤ k → (1 - u) / 2 ≤ (1 / 2) ^ k →
      486 * ((1 / 2) ^ k * (1 + k * Real.log 2)) ≤ B * (17 * Real.log 2) →
      c3 * Real.binEntropy ((1 - u) / 2) ≤ B := by
    intro k B hk hqk hB
    have hh := binEnt_le_dyadic k hk ((1 - u) / 2) hq0 hqk
    calc c3 * Real.binEntropy ((1 - u) / 2) ≤ c3 * ((1 / 2) ^ k * (1 + k * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hh hc3pos.le
      _ ≤ B := by
          have h17 : 0 < 17 * Real.log 2 := by linarith
          have : c3 * ((1 / 2) ^ k * (1 + k * Real.log 2)) * (17 * Real.log 2) ≤
              B * (17 * Real.log 2) := by
            calc c3 * ((1 / 2) ^ k * (1 + k * Real.log 2)) * (17 * Real.log 2)
                = (c3 * (17 * Real.log 2)) * ((1 / 2) ^ k * (1 + k * Real.log 2)) := by ring
              _ ≤ 486 * ((1 / 2) ^ k * (1 + k * Real.log 2)) :=
                  mul_le_mul_of_nonneg_right hc3max (by positivity)
              _ ≤ B * (17 * Real.log 2) := hB
          exact le_of_mul_le_mul_right this h17
  rcases le_or_gt (31 / 32) u with hA | hA
  · -- endpoint region: tangent bound
    have hb := binEnt_le_tangent ((1 - u) / 2) ε hq0 (by linarith) hε
    have hcb : c3 * Real.binEntropy ((1 - u) / 2) ≤ c3 * (ε / 2) + 243 * (1 - u) := by
      have := mul_le_mul_of_nonneg_left hb hc3pos.le
      have e : c3 * ((1 - u) / 2 * L) = 243 * (1 - u) := by
        rw [hc3]; field_simp; ring
      nlinarith
    have hpoly := tailPolyA u hA ht
    nlinarith [mul_le_mul_of_nonneg_left hpoly h1u]
  rcases le_or_gt u (1 / 2) with h1 | h1
  · have hcb : c3 * Real.binEntropy ((1 - u) / 2) ≤ 2859 / 100 := by
      have hh := Real.binEntropy_le_log_two (p := (1 - u) / 2)
      have := mul_le_mul_of_nonneg_left hh hc3pos.le
      nlinarith
    have := tailPolyB1 u hu0 h1
    linarith
  rcases le_or_gt u (3 / 4) with h2 | h2
  · have hcb := hpiece 2 (2461 / 100) (by norm_num) (by norm_num; linarith)
      (by push_cast; linarith)
    have := tailPolyB2 u h1.le h2
    linarith
  rcases le_or_gt u (7 / 8) with h3 | h3
  · have hcb := hpiece 3 (1588 / 100) (by norm_num) (by norm_num; linarith)
      (by push_cast; linarith)
    have := tailPolyB3 u h2.le h3
    linarith
  rcases le_or_gt u (15 / 16) with h4 | h4
  · have hcb := hpiece 4 (973 / 100) (by norm_num) (by norm_num; linarith)
      (by push_cast; linarith)
    have := tailPolyB4 u h3.le h4
    linarith
  · have hcb := hpiece 5 (576 / 100) (by norm_num) (by norm_num; linarith)
      (by push_cast; linarith)
    have := tailPolyB5 u h4.le hA.le
    linarith

/-- The tail `ρ ∈ (1 - 2^{-16}, 1)`: balanced Courtade–Kumar plus the Parseval quadratic bound,
for any balanced Boolean `g` with `W₁(g) ≤ 17/20`. -/
private theorem tail_case {N : ℕ} {g : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced g) (hbool : IsBoolean g) (hW : W1 g ≤ 17 / 20)
    (hlo : 65535 / 65536 < ρ) (hhi : ρ < 1) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  set ε := 1 - ρ with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ0]; linarith
  set L := Real.log (2 / ε) with hLdef
  have hL17 : 17 * Real.log 2 ≤ L := log_tail_ge hlo hhi
  have hl2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 :=
    lt_of_eq_of_lt (by norm_num) Real.log_two_gt_d9
  have hLpos : 0 < L := by linarith
  set c3 := 486 / L with hc3
  have hc3pos : 0 < c3 := by positivity
  set P : (Fin N → Bool) → ℝ := fun x =>
    (1 - |noiseOp ρ g x|) * (1 + |noiseOp ρ g x| - ρ ^ 2) with hPdef
  set H : (Fin N → Bool) → ℝ := fun x => Real.binEntropy ((1 + noiseOp ρ g x) / 2) with hHdef
  have hpt : ∀ x, 0 + 810 * P x + c3 * H x ≤
      (255 + c3 * (ε / 2)) + (-1) * F9 (noiseOp ρ g x) + 0 * F9 (noiseOp ρ g x) := by
    intro x
    have := pointwise_tail (t := noiseOp ρ g x) hlo hhi (abs_noiseOp_le_one hρabs hbool x)
    simp only [hPdef, hHdef]
    linarith
  have hE := expect_mono hpt
  rw [expect_affine, expect_affine] at hE
  have hq := quad_lower hbal hbool hρ0 hhi.le
  have hck := ck_expect hbal hbool hρ0 hhi.le
  have hlow : (ε / 2) * L ≤ Real.binEntropy ((1 - ρ) / 2) := by
    have := binEnt_ge ((1 - ρ) / 2) (by linarith) (by linarith)
    have e : -((1 - ρ) / 2 * Real.log ((1 - ρ) / 2)) = (ε / 2) * L := by
      have e2 : Real.log (2 / (1 - ρ)) = -Real.log ((1 - ρ) / 2) := by
        rw [← Real.log_inv, inv_div]
      rw [hLdef, hεdef, e2]; ring
    linarith
  have hEH : (ε / 2) * L ≤ expect H := hlow.trans hck
  have hc3H : 243 * ε ≤ c3 * expect H := by
    have := mul_le_mul_of_nonneg_left hEH hc3pos.le
    have e : c3 * ((ε / 2) * L) = 243 * ε := by rw [hc3]; field_simp; ring
    linarith
  have hc3e : c3 * (ε / 2) ≤ 243 * ε / (17 * (6931471803 / 10000000000)) := by
    rw [hc3, div_mul_eq_mul_div, div_le_div_iff₀ hLpos (by norm_num)]
    nlinarith
  have hWρ : 23 / 20 * ε ≤ (1 - ρ) * (1 + ρ - W1 g * ρ ^ 2) := by
    rw [← hεdef]
    have : 23 / 20 ≤ 1 + ρ - W1 g * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    nlinarith
  have hQ : 9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 + 219 * ρ ^ 3 + 219 * ρ ^ 2 +
      255 * ρ + 255 ≤ 1152 := by
    have hk : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0 hhi.le
    have := hk 2; have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7
    linarith
  have hF9ρ : F9 ρ = 255 - ε * (9 * ρ ^ 7 + 9 * ρ ^ 6 + 93 * ρ ^ 5 + 93 * ρ ^ 4 +
      219 * ρ ^ 3 + 219 * ρ ^ 2 + 255 * ρ + 255) := by
    rw [hεdef]; unfold F9; ring
  have hEP : 23 / 20 * ε ≤ expect P := hWρ.trans hq
  rw [hF9ρ]
  have hfin : 1152 * ε < 810 * (23 / 20 * ε) + 243 * ε -
      243 * ε / (17 * (6931471803 / 10000000000)) := by
    have : (1152 : ℝ) < 810 * (23 / 20) + 243 - 243 / (17 * (6931471803 / 10000000000)) := by
      norm_num
    have h2 := mul_lt_mul_of_pos_left this hε
    have e : 243 * ε / (17 * (6931471803 / 10000000000)) =
        ε * (243 / (17 * (6931471803 / 10000000000))) := by ring
    rw [e]; linarith
  have h3 := mul_le_mul_of_nonneg_left hQ hε.le
  linarith

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hbal hbool hmono hndict hW hsmall hex hlo hhi
  have hcap : W1 g ≤ 17 / 20 := SymQStab.Nine.levelOneCapMidCoeff N g hbool fun i =>
    abs_le.mpr ⟨by linarith [fc_single_nonneg hbool hmono i], (hsmall i).le⟩
  by_cases hmid : ρ ≤ 65535 / 65536
  · exact SymQStab.Nine.exteriorHighMidCoeffMidBand N g ρ hbal hbool hmono hndict hW hcap
      hsmall hex hlo hmid
  · exact tail_case hbal hbool hcap (lt_of_not_ge hmid) hhi
