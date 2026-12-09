-- Prove2me | solution 1 for KedlayaUmans.Multimodular.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:05:57.975152+00:00
-- url     : https://prove2.me/submissions/49ef33b9-b132-4bb2-9be1-ae83af42f754

import Mathlib
import Definitions.hex_14.hex_1e.Def_KedlayaUmans_Multimodular_Algorithm

namespace KUSol
open Real Chebyshev

lemma prod11 : 3^6 ≤ ∏ p ∈ Nat.primesLE 11, p := by decide
lemma prod88 : 3^45 ≤ ∏ p ∈ Nat.primesLE 88, p := by decide

lemma prod_mono {a n : ℕ} (h : a ≤ n) :
    ∏ p ∈ Nat.primesLE a, p ≤ ∏ p ∈ Nat.primesLE n, p := by
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨le_trans hp.1 h, hp.2⟩
  · intro _ hp _
    exact (Nat.prime_of_mem_primesLE hp).one_lt.le

lemma prod_pos (n : ℕ) : 0 < ∏ p ∈ Nat.primesLE n, p :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE hp).pos

lemma log_prod (n : ℕ) : Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) = θ n := by
  rw [theta_eq_sum_primesLE_log, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_pow3_le {k a : ℕ} (h : 3 ^ k ≤ ∏ p ∈ Nat.primesLE a, p) {n : ℕ} (han : a ≤ n) :
    (k : ℝ) ≤ θ n := by
  rw [← log_prod]
  have h1 : ((3 ^ k : ℕ) : ℝ) ≤ ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by
    exact_mod_cast le_trans h (prod_mono han)
  have h2 : Real.log ((3 ^ k : ℕ) : ℝ) ≤ Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) h1
  have h3 : Real.log ((3 ^ k : ℕ) : ℝ) = k * Real.log 3 := by
    push_cast; rw [Real.log_pow]
  have := one_lt_log_three
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith

/-- `log u ≤ u / e` for `u > 0`. -/
lemma log_le_div_e {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < u / Real.exp 1 by positivity)
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma analytic {n : ℕ} (hn : 704 ≤ n) : ((n : ℝ) + 1) / 16 ≤ θ n := by
  have hθ := theta_ge n
  have hnR : (704 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := √(n : ℝ) with hs
  set u : ℝ := √s with hu
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hss : s * s = n := Real.mul_self_sqrt (by positivity)
  have huu : u * u = s := Real.mul_self_sqrt hs0
  have hs_ge : (26.5 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu_ge : (5.14 : ℝ) ≤ u := by
    rw [hu, Real.le_sqrt (by norm_num) hs0]; linarith
  have hupos : 0 < u := by linarith
  -- log n = 4 log u
  have hlogn : Real.log n = 4 * Real.log u := by
    have : (n : ℝ) = u ^ 4 := by rw [← hss, ← huu]; ring
    rw [this, Real.log_pow]; norm_num
  have hlu := log_le_div_e hupos
  have he := Real.exp_one_gt_d9
  have hlu' : Real.log u ≤ u / 2.7182818 := by
    calc Real.log u ≤ u / Real.exp 1 := hlu
      _ ≤ u / 2.7182818 := by
        apply div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
  have hdiv : u / 2.7182818 ≤ 0.3679 * u := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hL : Real.log n ≤ 1.4716 * u := by
    rw [hlogn]; linarith
  -- log (n+1) ≤ log 2 + log n
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hn4 : (n : ℝ) = u ^ 4 := by rw [← hss, ← huu]; ring
  have hs2 : s = u * u := huu.symm
  have key : 2 * s * Real.log n ≤ 2 * (u * u) * (1.4716 * u) := by
    rw [hs2]; apply mul_le_mul_of_nonneg_left hL; positivity
  have key2 : (u ^ 4 + 1) / 16 ≤
      u ^ 4 * Real.log 2 - (Real.log 2 + 1.4716 * u) - 2 * (u * u) * (1.4716 * u) := by
    have h5 : 0 ≤ u - 5.14 := by linarith
    nlinarith [mul_nonneg h5 h5, mul_nonneg (mul_nonneg h5 h5) h5,
      mul_nonneg (mul_nonneg h5 h5) (mul_nonneg h5 h5), mul_nonneg h5 hu0,
      mul_nonneg (mul_nonneg h5 hu0) hu0, mul_nonneg (mul_nonneg (mul_nonneg h5 hu0) hu0) hu0]
  have hnl : (n : ℝ) * Real.log 2 = u ^ 4 * Real.log 2 := by rw [hn4]
  rw [show ((n : ℝ) + 1) / 16 = (u ^ 4 + 1) / 16 by rw [hn4]]
  linarith

lemma theta_bound {n : ℕ} (hn : 11 ≤ n) : ((n : ℝ) + 1) / 16 ≤ θ n := by
  rcases lt_or_ge n 88 with h1 | h1
  · have := log_pow3_le prod11 hn
    have : (n : ℝ) ≤ 87 := by exact_mod_cast (by omega : n ≤ 87)
    push_cast at *; linarith
  rcases lt_or_ge n 704 with h2 | h2
  · have := log_pow3_le prod88 h1
    have : (n : ℝ) ≤ 703 := by exact_mod_cast (by omega : n ≤ 703)
    push_cast at *; linarith
  · exact analytic h2


open KedlayaUmans.Multimodular in
theorem lemma24 (N : ℕ) (hN : 2 ≤ N) :
    N < ∏ p ∈ primesUpTo (16 * Real.log (N : ℝ)), p := by
  unfold primesUpTo
  set n := ⌊16 * Real.log (N : ℝ)⌋₊ with hn
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hl2 := Real.log_two_gt_d9
  have h11 : 11 ≤ n := by
    rw [hn]; apply Nat.le_floor; push_cast; linarith
  have hlt : 16 * Real.log N < n + 1 := Nat.lt_floor_add_one _
  have hθ := KUSol.theta_bound h11
  rw [← KUSol.log_prod] at hθ
  have hlog : Real.log N < Real.log ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by linarith
  have hpos : (0 : ℝ) < N := by linarith
  have := (Real.log_lt_log_iff hpos (by exact_mod_cast KUSol.prod_pos n)).1 hlog
  exact_mod_cast this

end KUSol

namespace KUSol
open KedlayaUmans.Multimodular

lemma eval_liftPoly {m r : ℕ} (f : MvPolynomial (Fin m) (ZMod r)) (x : Fin m → ℤ) :
    MvPolynomial.eval x (liftPoly f) =
      ∑ s ∈ f.support, (((f.coeff s).val : ℕ) : ℤ) * ∏ i, x i ^ s i := by
  unfold liftPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  intro i; simp

lemma liftPoint_nonneg {m r : ℕ} (α : Fin m → ZMod r) (i : Fin m) : 0 ≤ liftPoint α i := by
  unfold liftPoint; positivity

lemma liftPoint_le {m r : ℕ} [NeZero r] (α : Fin m → ZMod r) (i : Fin m) :
    liftPoint α i ≤ (r : ℤ) - 1 := by
  unfold liftPoint
  have := ZMod.val_lt (α i)
  omega

lemma magnitude {m r : ℕ} [NeZero r] (d : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) (ZMod r)) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (α : Fin m → ZMod r) :
    0 ≤ MvPolynomial.eval (liftPoint α) (liftPoly f) ∧
      MvPolynomial.eval (liftPoint α) (liftPoly f) ≤ (magnitudeBound d m r : ℤ) := by
  rw [eval_liftPoly]
  constructor
  · apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun i _ => pow_nonneg (liftPoint_nonneg α i) _
  -- upper bound
  set q : ℕ := r - 1 with hq
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hqr : ((r : ℤ) - 1) = (q : ℤ) := by rw [hq]; push_cast [hr]; ring
  have hterm : ∀ s ∈ f.support,
      (((f.coeff s).val : ℕ) : ℤ) * ∏ i, liftPoint α i ^ s i ≤ ((q ^ (m * d) : ℕ) : ℤ) := by
    intro s hs
    have hc : (((f.coeff s).val : ℕ) : ℤ) ≤ q := by
      have := ZMod.val_lt (f.coeff s); omega
    have hsi : ∀ i, s i ≤ d - 1 := fun i =>
      le_trans (MvPolynomial.monomial_le_degreeOf i hs) (hf i)
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · have hc0 : (((f.coeff s).val : ℕ) : ℤ) = 0 := by
        rw [hq0] at hc; have : (0:ℤ) ≤ (((f.coeff s).val : ℕ) : ℤ) := by positivity
        push_cast at hc; omega
      rw [hc0, zero_mul]; positivity
    have hprod : ∏ i, liftPoint α i ^ s i ≤ ∏ _i : Fin m, (q : ℤ) ^ (d - 1) := by
      apply Finset.prod_le_prod
      · intro i _; exact pow_nonneg (liftPoint_nonneg α i) _
      · intro i _
        calc liftPoint α i ^ s i ≤ (q : ℤ) ^ s i :=
                pow_le_pow_left₀ (liftPoint_nonneg α i) (by rw [← hqr]; exact liftPoint_le α i) _
            _ ≤ (q : ℤ) ^ (d - 1) := pow_le_pow_right₀ (by exact_mod_cast hq0) (hsi i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hprod
    have hP0 : 0 ≤ ∏ i, liftPoint α i ^ s i :=
      Finset.prod_nonneg fun i _ => pow_nonneg (liftPoint_nonneg α i) _
    calc (((f.coeff s).val : ℕ) : ℤ) * ∏ i, liftPoint α i ^ s i
        ≤ (q : ℤ) * (q : ℤ) ^ ((d - 1) * m) :=
          mul_le_mul hc hprod hP0 (by positivity)
      _ = (q : ℤ) ^ ((d - 1) * m + 1) := by ring
      _ ≤ ((q ^ (m * d) : ℕ) : ℤ) := by
          push_cast
          · apply pow_le_pow_right₀ (by exact_mod_cast hq0)
            have : (d - 1) * m + 1 ≤ m * d := by
              obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
              simp only [Nat.add_sub_cancel]; nlinarith
            exact this
  -- card of support
  have hcard : f.support.card ≤ d ^ m := by
    have hinj : Set.InjOn (fun s : Fin m →₀ ℕ => (fun i => (⟨min (s i) (d - 1), by omega⟩ : Fin d)))
        (f.support : Set (Fin m →₀ ℕ)) := by
      intro s hs t ht hst
      have hsi : ∀ i, s i ≤ d - 1 := fun i =>
        le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp hs)) (hf i)
      have hti : ∀ i, t i ≤ d - 1 := fun i =>
        le_trans (MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.mp ht)) (hf i)
      ext i
      have := congrArg (fun g => (g i : ℕ)) hst
      simp only at this
      rw [min_eq_left (hsi i), min_eq_left (hti i)] at this
      exact this
    have := Finset.card_le_card_of_injOn _ (fun s _ => Finset.mem_univ _) hinj
    simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
  calc ∑ s ∈ f.support, (((f.coeff s).val : ℕ) : ℤ) * ∏ i, liftPoint α i ^ s i
      ≤ ∑ _s ∈ f.support, ((q ^ (m * d) : ℕ) : ℤ) := Finset.sum_le_sum hterm
    _ = (f.support.card : ℤ) * ((q ^ (m * d) : ℕ) : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d ^ m : ℕ) : ℤ) * ((q ^ (m * d) : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (magnitudeBound d m r : ℤ) := by
        unfold magnitudeBound; push_cast; rfl

lemma magnitude_lt_prod {m r : ℕ} [NeZero r] (d : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    magnitudeBound d m r < ∏ p ∈ primesUpTo (ell d m r), p := by
  rcases lt_or_ge (magnitudeBound d m r) 2 with h | h
  · have h1 : magnitudeBound d m r ≠ 1 := by
      intro h1
      unfold magnitudeBound at h1
      have h2 : d ^ m = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have h3 : 2 ^ m ≤ d ^ m := Nat.pow_le_pow_left hd m
      have h4 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
    have hpos : 0 < ∏ p ∈ primesUpTo (ell d m r), p := by
      unfold primesUpTo; exact prod_pos _
    omega
  · unfold ell; exact lemma24 _ h

end KUSol


namespace KUSol
open KedlayaUmans.Multimodular MvPolynomial

lemma degreeOf_liftPoly {m r d : ℕ} (f : MvPolynomial (Fin m) (ZMod r))
    (hf : ∀ i, f.degreeOf i ≤ d) (i : Fin m) : (liftPoly f).degreeOf i ≤ d := by
  rw [degreeOf_le_iff]
  intro s hs
  unfold liftPoly at hs
  have hs' := Finset.mem_of_subset (MvPolynomial.support_sum) hs
  rw [Finset.mem_biUnion] at hs'
  obtain ⟨t, ht, hst⟩ := hs'
  have := MvPolynomial.support_monomial_subset hst
  rw [Finset.mem_singleton] at this
  subst this
  exact le_trans (MvPolynomial.monomial_le_degreeOf i ht) (hf i)

lemma degreeOf_map_le' {m : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial (Fin m) R) (i : Fin m) : degreeOf i (map φ p) ≤ degreeOf i p := by
  rw [degreeOf_le_iff]
  intro s hs
  exact MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset φ p hs)

lemma cast_liftPoly {m r : ℕ} [NeZero r] (f : MvPolynomial (Fin m) (ZMod r)) :
    map (Int.castRingHom (ZMod r)) (liftPoly f) = f := by
  unfold liftPoly
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.map_monomial]
  congr 1
  simp

lemma cast_liftPoint {m r : ℕ} [NeZero r] (α : Fin m → ZMod r) :
    (Int.castRingHom (ZMod r)) ∘ liftPoint α = α := by
  funext i
  simp [liftPoint, ZMod.natCast_zmod_val]

lemma cast_eval_lift {m r : ℕ} [NeZero r] (f : MvPolynomial (Fin m) (ZMod r))
    (α : Fin m → ZMod r) :
    ((MvPolynomial.eval (liftPoint α) (liftPoly f) : ℤ) : ZMod r) = MvPolynomial.eval α f := by
  have := map_eval (Int.castRingHom (ZMod r)) (liftPoint α) (liftPoly f)
  rw [cast_liftPoint, cast_liftPoly] at this
  simpa using this

lemma eval_map_cast {m : ℕ} (q : ℕ) (fL : MvPolynomial (Fin m) ℤ) (αL : Fin m → ℤ) :
    MvPolynomial.eval (fun i => ((αL i : ℤ) : ZMod q)) (map (Int.castRingHom (ZMod q)) fL) =
      ((MvPolynomial.eval αL fL : ℤ) : ZMod q) := by
  have := map_eval (Int.castRingHom (ZMod q)) αL fL
  simpa [Function.comp_def] using this.symm

theorem main (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (t : ℕ), 1 ≤ t → ∀ (r : ℕ) [NeZero r] (f : MvPolynomial (Fin m) (ZMod r)),
      (∀ i, f.degreeOf i ≤ d - 1) → ∀ (α : Fin m → ZMod r),
      multimodular d t r f α = MvPolynomial.eval α f := by
  intro t ht
  induction t with
  | zero => omega
  | succ s ih =>
    intro r _ f hf α
    set z : ℤ := MvPolynomial.eval (liftPoint α) (liftPoly f) with hz
    have hmag := magnitude d hd hm f hf α
    have hlt := magnitude_lt_prod (r := r) d hd hm
    set S : Finset ℕ := primesUpTo (ell d m r) with hS
    have hres : ∀ p : S,
        (if s = 0 then
            MvPolynomial.eval (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ)))
              (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
          else multimodular d s (p : ℕ) (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
              (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ)))) = ((z : ℤ) : ZMod (p : ℕ)) := by
      intro p
      have hp : (p : ℕ).Prime := Nat.prime_of_mem_primesLE p.2
      have : NeZero (p : ℕ) := ⟨hp.ne_zero⟩
      split_ifs with hs0
      · exact eval_map_cast _ _ _
      · rw [ih (by omega) (p : ℕ) _ ?_ _]
        · exact eval_map_cast _ _ _
        · intro i
          exact le_trans (degreeOf_map_le' _ _ i) (degreeOf_liftPoly f hf i)
    show (((ZMod.prodEquivPi (fun p : S => (p : ℕ)) (primesUpTo_pairwise_coprime _)).symm
        (fun p : S => (if s = 0 then
            MvPolynomial.eval (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ)))
              (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
          else multimodular d s (p : ℕ) (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
              (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ)))))).val : ZMod r) = _
    have hfun : (fun p : S => (if s = 0 then
            MvPolynomial.eval (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ)))
              (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
          else multimodular d s (p : ℕ) (map (Int.castRingHom (ZMod (p : ℕ))) (liftPoly f))
              (fun i => ((liftPoint α i : ℤ) : ZMod (p : ℕ))))) =
        (ZMod.prodEquivPi (fun p : S => (p : ℕ)) (primesUpTo_pairwise_coprime _))
          ((z : ℤ) : ZMod (∏ p : S, (p : ℕ))) := by
      funext p
      rw [hres p, map_intCast]
      rfl
    rw [hfun, RingEquiv.symm_apply_apply]
    have hP : ∏ p : S, (p : ℕ) = ∏ p ∈ S, p := Finset.prod_coe_sort S (fun p => p)
    have hPpos : 0 < ∏ p : S, (p : ℕ) := by
      rw [hP]; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE hp).pos
    have : NeZero (∏ p : S, (p : ℕ)) := ⟨hPpos.ne'⟩
    have hval : (((z : ZMod (∏ p : S, (p : ℕ))).val : ℕ) : ℤ) = z := by
      rw [ZMod.val_intCast]
      apply Int.emod_eq_of_lt hmag.1
      rw [hP]
      calc z ≤ (magnitudeBound d m r : ℤ) := hmag.2
        _ < ((∏ p ∈ S, p : ℕ) : ℤ) := by exact_mod_cast hlt
    have : (((z : ZMod (∏ p : S, (p : ℕ))).val : ℕ) : ZMod r) = ((z : ℤ) : ZMod r) := by
      have h := congrArg (fun x : ℤ => (x : ZMod r)) hval
      simpa only [Int.cast_natCast] using h
    rw [this, hz, cast_eval_lift]

end KUSol

open KedlayaUmans.Multimodular in
theorem solution {m r : ℕ} [NeZero r] (d t : ℕ) (ht : 1 ≤ t) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (f : MvPolynomial (Fin m) (ZMod r)) (hf : ∀ i, f.degreeOf i ≤ d - 1)
    (α : Fin m → ZMod r) :
    multimodular d t r f α = MvPolynomial.eval α f :=
  KUSol.main d hd hm t ht r f hf α
