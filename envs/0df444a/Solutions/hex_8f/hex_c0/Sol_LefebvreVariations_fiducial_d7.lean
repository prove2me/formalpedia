-- Prove2me | solution 1 for LefebvreVariations.fiducial_d7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T15:34:56.021902+00:00
-- url     : https://prove2.me/submissions/8609b48a-9e9e-4e1c-8b71-a94d490f8b23

import Mathlib

set_option autoImplicit false

section FiducialD7Helpers

private structure E1 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private structure E2 where
  a : E1
  b : E1
  deriving DecidableEq

private structure E3 where
  a : E2
  b : E2
  deriving DecidableEq

private def E1.add (x y : E1) : E1 := ⟨x.a + y.a, x.b + y.b⟩
private def E1.neg (x : E1) : E1 := ⟨-x.a, -x.b⟩
private def E1.mul (x y : E1) : E1 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
private def E1.smul (k : ℤ) (x : E1) : E1 := ⟨k * x.a, k * x.b⟩

private def E2.add (x y : E2) : E2 := ⟨x.a.add y.a, x.b.add y.b⟩
private def E2.neg (x : E2) : E2 := ⟨x.a.neg, x.b.neg⟩
private def E2.mul (x y : E2) : E2 :=
  ⟨(x.a.mul y.a).add (E1.mul ⟨1, 2⟩ (x.b.mul y.b)), (x.a.mul y.b).add (x.b.mul y.a)⟩
private def E2.smul (k : ℤ) (x : E2) : E2 := ⟨x.a.smul k, x.b.smul k⟩

private def E3.zero : E3 := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def E3.add (x y : E3) : E3 := ⟨x.a.add y.a, x.b.add y.b⟩
private def E3.neg (x : E3) : E3 := ⟨x.a.neg, x.b.neg⟩
private def E3.conj (x : E3) : E3 := ⟨x.a, x.b.neg⟩
private def E3.mul (x y : E3) : E3 := ⟨(x.a.mul y.a).add (x.b.mul y.b).neg, (x.a.mul y.b).add (x.b.mul y.a)⟩
private def E3.smul (k : ℤ) (x : E3) : E3 := ⟨x.a.smul k, x.b.smul k⟩

private structure C7 where
  c0 : E3
  c1 : E3
  c2 : E3
  c3 : E3
  c4 : E3
  c5 : E3
  deriving DecidableEq

private def C7.zero : C7 := ⟨E3.zero, E3.zero, E3.zero, E3.zero, E3.zero, E3.zero⟩
private def C7.add (x y : C7) : C7 := ⟨x.c0.add y.c0, x.c1.add y.c1, x.c2.add y.c2, x.c3.add y.c3, x.c4.add y.c4, x.c5.add y.c5⟩
private def C7.mulZ (x : C7) : C7 :=
  let m := x.c5.neg
  ⟨m, x.c0.add m, x.c1.add m, x.c2.add m, x.c3.add m, x.c4.add m⟩
private def C7.scale (s : E3) (x : C7) : C7 :=
  ⟨s.mul x.c0, s.mul x.c1, s.mul x.c2, s.mul x.c3, s.mul x.c4, s.mul x.c5⟩
private def C7.smul (k : ℤ) (x : C7) : C7 :=
  ⟨x.c0.smul k, x.c1.smul k, x.c2.smul k, x.c3.smul k, x.c4.smul k, x.c5.smul k⟩
private def C7.zpow (s : E3) : ℕ → C7
  | 0 => ⟨s, E3.zero, E3.zero, E3.zero, E3.zero, E3.zero⟩
  | 1 => ⟨E3.zero, s, E3.zero, E3.zero, E3.zero, E3.zero⟩
  | 2 => ⟨E3.zero, E3.zero, s, E3.zero, E3.zero, E3.zero⟩
  | 3 => ⟨E3.zero, E3.zero, E3.zero, s, E3.zero, E3.zero⟩
  | 4 => ⟨E3.zero, E3.zero, E3.zero, E3.zero, s, E3.zero⟩
  | 5 => ⟨E3.zero, E3.zero, E3.zero, E3.zero, E3.zero, s⟩
  | _ => let m := s.neg; ⟨m, m, m, m, m, m⟩
private def C7.mul (x y : C7) : C7 :=
  let y1 := y.mulZ; let y2 := y1.mulZ; let y3 := y2.mulZ; let y4 := y3.mulZ; let y5 := y4.mulZ
  (((y.scale x.c0).add (y1.scale x.c1)).add ((y2.scale x.c2).add (y3.scale x.c3))).add
    ((y4.scale x.c4).add (y5.scale x.c5))
private def C7.conj (x : C7) : C7 :=
  let m := x.c1.conj.neg
  ⟨x.c0.conj.add m, m, x.c5.conj.add m, x.c4.conj.add m, x.c3.conj.add m, x.c2.conj.add m⟩

private def p0 : E3 := ⟨⟨⟨-2, -1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩⟩⟩
private def p1 : E3 := ⟨⟨⟨2, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def p3 : E3 := ⟨⟨⟨-1, 1⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨-1, 0⟩⟩⟩
private def phi7 : ℕ → E3
  | 0 => p0 | 1 => p1 | 2 => p1 | 3 => p3 | 4 => p1 | 5 => p3 | _ => p3

private def target7 : C7 := ⟨⟨⟨⟨1152, 512⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩, E3.zero, E3.zero, E3.zero, E3.zero, E3.zero⟩

private def check7Pair (a b : ℕ) : Bool :=
  let s := (List.range 7).foldl (fun acc x =>
    acc.add (C7.zpow ((phi7 x).conj.mul (phi7 ((x + a) % 7))) ((b * x) % 7))) C7.zero
  (s.mul s.conj).smul 8 == target7

private def check7All : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b =>
    if a == 0 && b == 0 then true else check7Pair a b

private lemma check7_ok : check7All = true := by decide +kernel

private lemma fiducial_of_unnormalized {d : ℕ} [NeZero d]
    (φ : ZMod d → ℂ) (c : ℝ) (hc : 0 < c) (hN : 0 < ∑ x : ZMod d, Complex.normSq (φ x))
    (h : ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
      ((d : ℝ) + 1) * Complex.normSq (∑ x : ZMod d,
        star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a))) =
      c ^ 2 * (∑ x : ZMod d, Complex.normSq (φ x)) ^ 2) :
    ∃ ψ : ZMod d → ℂ,
      (∑ x : ZMod d, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod d, (a, b) ≠ (0, 0) →
        Complex.normSq (∑ x : ZMod d, star (ψ x) *
          (ZMod.stdAddChar (b * x) * ψ (x + a))) = (((d : ℕ) : ℝ) + 1)⁻¹ := by
  let N : ℝ := ∑ x : ZMod d, Complex.normSq (φ x)
  let s : ℝ := Real.sqrt N
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hN
  have hs_sq : s ^ 2 = N := Real.sq_sqrt hN.le
  refine ⟨fun x => ((s : ℂ)⁻¹) * φ x, ?_, ?_⟩
  · have hsum : ∑ x : ZMod d, Complex.normSq ((s : ℂ)⁻¹ * φ x) = (s ^ 2)⁻¹ * N := by
      simp only [map_mul, map_inv₀, Complex.normSq_ofReal, ← Finset.mul_sum, sq, N]
    rw [hsum, hs_sq, inv_mul_cancel₀ hN.ne']
  · intro a b hab
    have h1 := h a b hab
    have hfac : ∑ x : ZMod d, star ((s : ℂ)⁻¹ * φ x) * (ZMod.stdAddChar (b * x) * ((s : ℂ)⁻¹ * φ (x + a))) =
        ((s ^ 2 * c : ℝ) : ℂ)⁻¹ * ∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsc : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by simp
      rw [star_mul', hsc]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast
      field_simp [hc0, hs0]
    rw [hfac, map_mul, map_inv₀, Complex.normSq_ofReal]
    have hnc : (N * c) ^ 2 ≠ 0 := by positivity
    have hmul_eq : ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ *
        Complex.normSq (∑ x : ZMod d, star (φ x) * (((c : ℂ) * ZMod.stdAddChar (b * x)) * φ (x + a)))) = 1 := by
      calc ((d : ℝ) + 1) * (((s ^ 2 * c) ^ 2)⁻¹ * Complex.normSq _)
          = ((s ^ 2 * c) ^ 2)⁻¹ * (((d : ℝ) + 1) * Complex.normSq _) := by ring
        _ = ((s ^ 2 * c) ^ 2)⁻¹ * (c ^ 2 * N ^ 2) := by rw [h1]
        _ = ((N * c) ^ 2)⁻¹ * (N * c) ^ 2 := by rw [hs_sq]; ring
        _ = 1 := inv_mul_cancel₀ hnc
    have hns_sq : ((s ^ 2 * c) * (s ^ 2 * c))⁻¹ = ((s ^ 2 * c) ^ 2)⁻¹ := by ring
    rw [hns_sq]
    exact eq_inv_of_mul_eq_one_right hmul_eq

private lemma stdAddChar_val_pow {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u = (ZMod.stdAddChar (1 : ZMod d)) ^ u.val := by
  have hu : u = u.val • (1 : ZMod d) := by simp
  conv_lhs => rw [hu]
  exact AddChar.map_nsmul_eq_pow _ _ _

private lemma stdAddChar_pow_d {d : ℕ} [NeZero d] :
    (ZMod.stdAddChar (1 : ZMod d)) ^ d = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  have hd : d • (1 : ZMod d) = 0 := by simp
  rw [hd, AddChar.map_zero_eq_one]

private lemma stdAddChar_mul_star {d : ℕ} [NeZero d] (u : ZMod d) :
    ZMod.stdAddChar u * star (ZMod.stdAddChar u) = 1 := by
  have hu : u = ((u.val : ℤ) : ZMod d) := by simp
  rw [hu, ZMod.stdAddChar_coe]
  set t : ℝ := 2 * Real.pi * (u.val : ℝ) / (d : ℝ)
  have harg : (2 * Real.pi * Complex.I * ((u.val : ℤ) : ℂ) / (d : ℕ) : ℂ) = (t : ℂ) * Complex.I := by
    dsimp [t]; push_cast; ring
  rw [harg]
  have hconj : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma foldl_range_eval {α β : Type*} [AddCommMonoid β]
    (addA : α → α → α) (ev : α → β) (hadd : ∀ u v, ev (addA u v) = ev u + ev v)
    (f : ℕ → α) (n : ℕ) (init : α) :
    ev ((List.range n).foldl (fun acc x => addA acc (f x)) init) =
      ev init + ∑ i ∈ Finset.range n, ev (f i) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      hadd, ih, Finset.sum_range_succ, add_assoc]

private lemma zmod_sum_eq_range {d : ℕ} [NeZero d] {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) :
    (∑ x : ZMod d, f x.val) = ∑ i ∈ Finset.range d, f i := by
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    change (∑ x : Fin (m + 1), f x.val) = ∑ i ∈ Finset.range (m + 1), f i
    exact Fin.sum_univ_eq_sum_range f (m + 1)

private lemma zeta7_spec :
    let ζ := ZMod.stdAddChar (1 : ZMod 7)
    ζ ^ 7 = 1 ∧ 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 ∧ star ζ = ζ ^ 6 := by
  dsimp only
  set ζ := ZMod.stdAddChar (1 : ZMod 7)
  have hpow : ζ ^ 7 = 1 := stdAddChar_pow_d
  have hne : ζ ≠ 1 := by
    intro heq
    have h0 : (1 : ZMod 7) = 0 := ZMod.injective_stdAddChar (by simpa [ζ] using heq)
    exact absurd h0 (by decide)
  have hcyc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by linear_combination hpow
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hst : ζ * star ζ = 1 := stdAddChar_mul_star 1
  have hst6 : star ζ = ζ ^ 6 := by
    have hmul : ζ * star ζ = ζ * ζ ^ 6 := by rw [hst, ← pow_succ', hpow]
    exact mul_left_cancel₀ (by intro hz; rw [hz] at hst; norm_num at hst) hmul
  exact ⟨hpow, hcyc, hst6⟩

private noncomputable def eval1 (x : E1) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2
private noncomputable def eval2 (x : E2) : ℝ := eval1 x.a + eval1 x.b * Real.sqrt (1 + 2 * Real.sqrt 2)
private noncomputable def eval3 (x : E3) : ℂ := (eval2 x.a : ℂ) + (eval2 x.b : ℂ) * Complex.I
private noncomputable def evalC7 (x : C7) : ℂ :=
  let ζ := ZMod.stdAddChar (1 : ZMod 7)
  eval3 x.c0 + eval3 x.c1 * ζ + eval3 x.c2 * ζ ^ 2 + eval3 x.c3 * ζ ^ 3 + eval3 x.c4 * ζ ^ 4 + eval3 x.c5 * ζ ^ 5

private lemma eval1_add (x y : E1) : eval1 (x.add y) = eval1 x + eval1 y := by
  simp only [eval1, E1.add, Int.cast_add]; ring
private lemma eval1_neg (x : E1) : eval1 x.neg = -eval1 x := by
  simp only [eval1, E1.neg, Int.cast_neg]; ring
private lemma eval1_smul (k : ℤ) (x : E1) : eval1 (x.smul k) = (k : ℝ) * eval1 x := by
  simp only [eval1, E1.smul, Int.cast_mul]; ring
private lemma eval1_mul (x y : E1) : eval1 (x.mul y) = eval1 x * eval1 y := by
  have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [eval1, E1.mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hw2

private lemma eval2_add (x y : E2) : eval2 (x.add y) = eval2 x + eval2 y := by
  simp only [eval2, E2.add, eval1_add]; ring
private lemma eval2_neg (x : E2) : eval2 x.neg = -eval2 x := by
  simp only [eval2, E2.neg, eval1_neg]; ring
private lemma eval2_smul (k : ℤ) (x : E2) : eval2 (x.smul k) = (k : ℝ) * eval2 x := by
  simp only [eval2, E2.smul, eval1_smul]; ring
private lemma eval2_mul (x y : E2) : eval2 (x.mul y) = eval2 x * eval2 y := by
  have hr1 : Real.sqrt (1 + 2 * Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have h12 : eval1 ⟨1, 2⟩ = 1 + 2 * Real.sqrt 2 := by simp [eval1]
  simp only [eval2, E2.mul, eval1_add, eval1_mul, h12]
  linear_combination -(eval1 x.b * eval1 y.b) * hr1

private lemma eval3_zero : eval3 E3.zero = 0 := by simp [eval3, E3.zero, eval2, eval1]
private lemma eval3_add (x y : E3) : eval3 (x.add y) = eval3 x + eval3 y := by
  simp only [eval3, E3.add, eval2_add, Complex.ofReal_add]; ring
private lemma eval3_neg (x : E3) : eval3 x.neg = -eval3 x := by
  simp only [eval3, E3.neg, eval2_neg, Complex.ofReal_neg]; ring
private lemma eval3_conj (x : E3) : eval3 x.conj = starRingEnd ℂ (eval3 x) := by
  simp only [eval3, E3.conj, eval2_neg, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring
private lemma eval3_smul (k : ℤ) (x : E3) : eval3 (x.smul k) = (k : ℂ) * eval3 x := by
  simp only [eval3, E3.smul, eval2_smul, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
private lemma eval3_mul (x y : E3) : eval3 (x.mul y) = eval3 x * eval3 y := by
  simp only [eval3, E3.mul, eval2_add, eval2_neg, eval2_mul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination -(eval2 x.b : ℂ) * (eval2 y.b : ℂ) * Complex.I_sq

private lemma evalC7_zero : evalC7 C7.zero = 0 := by
  simp [evalC7, C7.zero, eval3_zero]
private lemma evalC7_add (x y : C7) : evalC7 (x.add y) = evalC7 x + evalC7 y := by
  simp only [evalC7, C7.add, eval3_add]; ring
private lemma evalC7_scale (s : E3) (x : C7) : evalC7 (x.scale s) = eval3 s * evalC7 x := by
  simp only [evalC7, C7.scale, eval3_mul]; ring
private lemma evalC7_smul (k : ℤ) (x : C7) : evalC7 (x.smul k) = (k : ℂ) * evalC7 x := by
  simp only [evalC7, C7.smul, eval3_smul]; ring
private lemma evalC7_mulZ (x : C7) : evalC7 x.mulZ = evalC7 x * ZMod.stdAddChar (1 : ZMod 7) := by
  obtain ⟨_, hcyc, _⟩ := zeta7_spec
  simp only [evalC7, C7.mulZ, eval3_add, eval3_neg]
  linear_combination -(eval3 x.c5) * hcyc
private lemma evalC7_zpow (s : E3) {k : ℕ} (hk : k < 7) :
    evalC7 (C7.zpow s k) = eval3 s * (ZMod.stdAddChar (1 : ZMod 7)) ^ k := by
  obtain ⟨_, hcyc, _⟩ := zeta7_spec
  interval_cases k
  · simp [evalC7, C7.zpow, eval3_zero]
  · simp only [evalC7, C7.zpow, eval3_zero, zero_mul, add_zero, zero_add, pow_one]
  · simp only [evalC7, C7.zpow, eval3_zero, zero_mul, add_zero, zero_add]
  · simp only [evalC7, C7.zpow, eval3_zero, zero_mul, add_zero, zero_add]
  · simp only [evalC7, C7.zpow, eval3_zero, zero_mul, add_zero, zero_add]
  · simp only [evalC7, C7.zpow, eval3_zero, zero_mul, zero_add]
  · simp only [evalC7, C7.zpow, eval3_neg]
    linear_combination -(eval3 s) * hcyc
private lemma evalC7_mul (x y : C7) : evalC7 (x.mul y) = evalC7 x * evalC7 y := by
  simp only [C7.mul, evalC7_add, evalC7_scale, evalC7_mulZ]
  simp only [evalC7]
  ring
private lemma evalC7_conj (x : C7) : evalC7 x.conj = starRingEnd ℂ (evalC7 x) := by
  obtain ⟨hpow, hcyc, hst⟩ := zeta7_spec
  set ζ := ZMod.stdAddChar (1 : ZMod 7)
  have hst' : starRingEnd ℂ ζ = ζ ^ 6 := by simpa [Complex.star_def] using hst
  have hs : ∀ n : ℕ, starRingEnd ℂ (ζ ^ n) = (ζ ^ 6) ^ n := fun n => by rw [map_pow, hst']
  have h2 : (ζ ^ 6) ^ 2 = ζ ^ 5 := by linear_combination (ζ ^ 5) * hpow
  have h3 : (ζ ^ 6) ^ 3 = ζ ^ 4 := by linear_combination (ζ ^ 4 + ζ ^ 11) * hpow
  have h4 : (ζ ^ 6) ^ 4 = ζ ^ 3 := by linear_combination (ζ ^ 3 + ζ ^ 10 + ζ ^ 17) * hpow
  have h5 : (ζ ^ 6) ^ 5 = ζ ^ 2 := by linear_combination (ζ ^ 2 + ζ ^ 9 + ζ ^ 16 + ζ ^ 23) * hpow
  simp only [evalC7, C7.conj, eval3_add, eval3_neg, eval3_conj, map_add, map_mul]
  change _ = starRingEnd ℂ (eval3 x.c0) + starRingEnd ℂ (eval3 x.c1) * starRingEnd ℂ ζ +
      starRingEnd ℂ (eval3 x.c2) * starRingEnd ℂ (ζ ^ 2) +
      starRingEnd ℂ (eval3 x.c3) * starRingEnd ℂ (ζ ^ 3) +
      starRingEnd ℂ (eval3 x.c4) * starRingEnd ℂ (ζ ^ 4) +
      starRingEnd ℂ (eval3 x.c5) * starRingEnd ℂ (ζ ^ 5)
  rw [hst', hs 2, hs 3, hs 4, hs 5, h2, h3, h4, h5]
  linear_combination -(starRingEnd ℂ (eval3 x.c1)) * hcyc

end FiducialD7Helpers

theorem solution :
    ∃ ψ : ZMod 7 → ℂ,
      (∑ x : ZMod 7, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 7, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 7, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((7 : ℕ) : ℝ) + 1)⁻¹ := by
  let φ : ZMod 7 → ℂ := fun x => eval3 (phi7 x.val)
  have hN_val : ∑ x : ZMod 7, Complex.normSq (φ x) = 32 + 8 * Real.sqrt 2 := by
    have hz : ∑ x : ZMod 7, Complex.normSq (φ x) = ∑ i ∈ Finset.range 7, Complex.normSq (eval3 (phi7 i)) :=
      zmod_sum_eq_range (fun i => Complex.normSq (eval3 (phi7 i)))
    rw [hz]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr1 : Real.sqrt (1 + 2 * Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 := Real.sq_sqrt (by positivity)
    have hn_sq : ∀ e : E3, Complex.normSq (eval3 e) = eval2 e.a ^ 2 + eval2 e.b ^ 2 := fun e => by
      simp [eval3, Complex.normSq_apply, sq]
    have hp0 : Complex.normSq (eval3 (phi7 0)) = 8 + 8 * Real.sqrt 2 := by
      rw [hn_sq]
      simp only [phi7, p0, eval2, eval1, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      nlinarith
    have hp1 : Complex.normSq (eval3 (phi7 1)) = 4 := by
      rw [hn_sq]
      simp only [phi7, p1, eval2, eval1, Int.cast_ofNat, Int.cast_zero]
      ring
    have hp2 : Complex.normSq (eval3 (phi7 2)) = 4 := hp1
    have hp4 : Complex.normSq (eval3 (phi7 4)) = 4 := hp1
    have hp3 : Complex.normSq (eval3 (phi7 3)) = 4 := by
      rw [hn_sq]
      simp only [phi7, p3, eval2, eval1, Int.cast_neg, Int.cast_one, Int.cast_zero]
      nlinarith
    have hp5 : Complex.normSq (eval3 (phi7 5)) = 4 := hp3
    have hp6 : Complex.normSq (eval3 (phi7 6)) = 4 := hp3
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6]
    ring
  have hN_pos : 0 < ∑ x : ZMod 7, Complex.normSq (φ x) := by rw [hN_val]; positivity
  refine fiducial_of_unnormalized φ 1 one_pos hN_pos fun a b hab => ?_
  have hnot : (a.val == 0 && b.val == 0) = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hab (Prod.ext ((ZMod.val_eq_zero a).mp h.1) ((ZMod.val_eq_zero b).mp h.2))
  have hall := List.all_eq_true.mp check7_ok a.val (List.mem_range.mpr a.val_lt)
  have hpair := List.all_eq_true.mp hall b.val (List.mem_range.mpr b.val_lt)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte, check7Pair, beq_iff_eq] at hpair
  set s := (List.range 7).foldl (fun acc x =>
    acc.add (C7.zpow ((phi7 x).conj.mul (phi7 ((x + a.val) % 7))) ((b.val * x) % 7))) C7.zero
  have heval_eq : evalC7 ((s.mul s.conj).smul 8) = evalC7 target7 := congrArg evalC7 hpair
  have hs_eval : evalC7 s = ∑ x : ZMod 7, star (φ x) * (((1 : ℝ) : ℂ) * ZMod.stdAddChar (b * x) * φ (x + a)) := by
    dsimp [s]
    rw [foldl_range_eval C7.add evalC7 evalC7_add, evalC7_zero, zero_add]
    symm
    rw [← zmod_sum_eq_range (fun x => evalC7 (C7.zpow ((phi7 x).conj.mul (phi7 ((x + a.val) % 7))) ((b.val * x) % 7)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [evalC7_zpow _ (Nat.mod_lt _ (by decide)), eval3_mul, eval3_conj, ← ZMod.val_add, ← ZMod.val_mul,
      ← stdAddChar_val_pow]
    dsimp only [φ]
    ring
  rw [evalC7_smul, evalC7_mul, evalC7_conj, hs_eval, Complex.mul_conj] at heval_eq
  have htgt : evalC7 target7 = (((32 + 8 * Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by
    have hw2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : evalC7 target7 = ((1152 + 512 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [evalC7, target7, eval3_zero, zero_mul, add_zero]
      simp only [eval3, eval2, eval1, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero,
        Complex.ofReal_zero]
    rw [h1]
    exact congrArg (fun r : ℝ => (r : ℂ)) (by nlinarith)
  rw [htgt] at heval_eq
  have hreal := Complex.ofReal_inj.mp (by
    calc (((8 * Complex.normSq (∑ x : ZMod 7, star (φ x) * (↑(1 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) : ℝ) : ℂ))
        = (8 : ℂ) * (Complex.normSq (∑ x : ZMod 7, star (φ x) * (↑(1 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) : ℂ) := by push_cast; ring
      _ = (((32 + 8 * Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by simpa only [Int.cast_ofNat] using heval_eq)
  calc (((7 : ℕ) : ℝ) + 1) * Complex.normSq (∑ x : ZMod 7, star (φ x) * (↑(1 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a)))
      = 8 * Complex.normSq (∑ x : ZMod 7, star (φ x) * (↑(1 : ℝ) * ZMod.stdAddChar (b * x) * φ (x + a))) := by norm_num
    _ = (32 + 8 * Real.sqrt 2) ^ 2 := hreal
    _ = 1 ^ 2 * (∑ x : ZMod 7, Complex.normSq (φ x)) ^ 2 := by rw [hN_val]; ring
