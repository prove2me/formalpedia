-- Prove2me | solution 1 for TFNPRom.fact_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:56:27.888996+00:00
-- url     : https://prove2.me/submissions/4275b24e-58b5-40e0-b370-82625a3407b2

import Mathlib
import Definitions.hex_bc.hex_cd.Def_TFNPRom_foldedRS
import Definitions.hex_46.hex_2c.Def_TFNPRom_IsListRecoverable


open Polynomial

namespace FRSWork

lemma geom_nat (n k : ℕ) : (∑ i ∈ Finset.range k, (n + 1) ^ i) * n + 1 = (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    nlinarith [ih]

lemma dvd_of_sq_dvd (n k : ℕ) (hn : 0 < n) (h : n ^ 2 ∣ (n + 1) ^ k - 1) : n ∣ k := by
  have hg := geom_nat n k
  set G := ∑ i ∈ Finset.range k, (n + 1) ^ i with hG
  have h1 : (n + 1) ^ k - 1 = G * n := by omega
  rw [h1, pow_two, mul_comm G] at h
  have h2 : n ∣ G := Nat.dvd_of_mul_dvd_mul_left hn h
  have h3 : ((G : ℕ) : ZMod n) = (k : ZMod n) := by
    rw [hG]; push_cast
    have : ((n : ZMod n) + 1) = 1 := by rw [ZMod.natCast_self, zero_add]
    rw [this]; simp
  rw [(ZMod.natCast_eq_zero_iff G n).mpr h2] at h3
  exact (ZMod.natCast_eq_zero_iff k n).mp h3.symm

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma irreducible_E (γ : F) (hγ : orderOf γ = Fintype.card F - 1) :
    Irreducible (X ^ (Fintype.card F - 1) - C γ : F[X]) := by
  set n := Fintype.card F - 1 with hn
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn1 : 1 ≤ n := by omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have : orderOf (0 : F) = 0 := orderOf_eq_zero_iff'.mpr (fun k hk => by
      rw [zero_pow (by omega)]; exact zero_ne_one)
    omega
  set E : F[X] := X ^ n - C γ with hE
  have hEdeg : E.natDegree = n := natDegree_X_pow_sub_C
  obtain ⟨p, hp, hpE⟩ := exists_irreducible_of_natDegree_pos (f := E) (by omega)
  have := Fact.mk hp
  have hp0 : p ≠ 0 := hp.ne_zero
  let pb := AdjoinRoot.powerBasis hp0
  have : Module.Finite F (AdjoinRoot p) := pb.finite
  letI : Fintype (AdjoinRoot p) := Module.fintypeOfFintype pb.basis
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card F ^ p.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), pb.finrank, AdjoinRoot.powerBasis_dim]
  set θ := AdjoinRoot.root p
  have hθ : θ ^ n = algebraMap F (AdjoinRoot p) γ := by
    have : aeval θ E = 0 := by
      obtain ⟨r, hr⟩ := hpE
      rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hE, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
    exact this
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hθ
    exact hγ0 ((algebraMap F (AdjoinRoot p)).injective (by rw [← hθ, map_zero]))
  set M := Fintype.card (AdjoinRoot p) - 1 with hM
  have hθM : θ ^ M = 1 := FiniteField.pow_card_sub_one_eq_one θ hθ0
  have h1 : n ∣ M := by
    rw [← hγ]; apply orderOf_dvd_of_pow_eq_one
    apply (algebraMap F (AdjoinRoot p)).injective
    rw [map_pow, ← hθ, ← pow_mul, mul_comm, pow_mul, hθM, one_pow, map_one]
  obtain ⟨M', hM'⟩ := h1
  have h2 : n ∣ M' := by
    rw [← hγ]; apply orderOf_dvd_of_pow_eq_one
    apply (algebraMap F (AdjoinRoot p)).injective
    rw [map_pow, ← hθ, ← pow_mul, ← hM', hθM, map_one]
  have h3 : n ∣ p.natDegree := by
    apply dvd_of_sq_dvd n _ (by omega)
    obtain ⟨M'', hM''⟩ := h2
    refine ⟨M'', ?_⟩
    have : n + 1 = Fintype.card F := by omega
    rw [this, ← hcard, ← hM, hM', hM'']; ring
  have hpdeg : 0 < p.natDegree := hp.natDegree_pos
  have h4 : n ≤ p.natDegree := Nat.le_of_dvd hpdeg h3
  obtain ⟨r, hr⟩ := hpE
  have hE0 : E ≠ 0 := by
    intro h; rw [h] at hEdeg; simp at hEdeg; omega
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hE0 hr
  have hdeg := congrArg natDegree hr
  rw [natDegree_mul hp0 hr0, hEdeg] at hdeg
  have hr1 : r.natDegree = 0 := by omega
  have hru : IsUnit r := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hr1]; rfl
  rw [hr]
  exact (irreducible_mul_isUnit hru).mpr hp


/-- The base-`q` value of a digit vector. -/
def digits (q : ℕ) {s : ℕ} (j : Fin s → ℕ) : ℕ := ∑ l, j l * q ^ (l : ℕ)

lemma digits_succ (q : ℕ) {s : ℕ} (j : Fin (s + 1) → ℕ) :
    digits q j = j 0 + q * digits q (Fin.tail j) := by
  unfold digits
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_succ]; ring

lemma digits_lt (q : ℕ) : ∀ {s : ℕ} (j : Fin s → ℕ), (∀ l, j l < q) → digits q j < q ^ s := by
  intro s
  induction s with
  | zero => intro j _; simp [digits]
  | succ s ih =>
    intro j hj
    rw [digits_succ]
    have h1 := ih (Fin.tail j) (fun l => hj l.succ)
    have h2 := hj 0
    have h3 : q * (digits q (Fin.tail j) + 1) ≤ q * q ^ s := Nat.mul_le_mul_left q h1
    rw [pow_succ]
    nlinarith

lemma digits_inj (q : ℕ) : ∀ {s : ℕ} (j j' : Fin s → ℕ), (∀ l, j l < q) → (∀ l, j' l < q) →
    digits q j = digits q j' → j = j' := by
  intro s
  induction s with
  | zero => intro j j' _ _ _; funext l; exact l.elim0
  | succ s ih =>
    intro j j' hj hj' h
    rw [digits_succ, digits_succ] at h
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hj 0)
    have h0 : j 0 = j' 0 := by
      have := congrArg (· % q) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hj 0), Nat.mod_eq_of_lt (hj' 0)] at this
      exact this
    have ht : digits q (Fin.tail j) = digits q (Fin.tail j') := by
      rw [h0] at h
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hq this
    have := ih _ _ (fun l => hj l.succ) (fun l => hj' l.succ) ht
    rw [← Fin.cons_self_tail j, ← Fin.cons_self_tail j', h0]
    have ht' : Fin.tail j = Fin.tail j' := this
    rw [ht']


theorem root_count (γ : F) (hγ : orderOf γ = Fintype.card F - 1) (s : ℕ)
    (Js : Finset (Fin s → ℕ)) (hJs : ∀ j ∈ Js, ∀ l, j l < Fintype.card F)
    (cj : (Fin s → ℕ) → F[X]) (hc : ∃ j ∈ Js, cj j ≠ 0)
    (𝓕 : Finset F[X]) (hdeg : ∀ f ∈ 𝓕, f.natDegree < Fintype.card F - 1)
    (hroot : ∀ f ∈ 𝓕,
      ∑ j ∈ Js, cj j * ∏ l : Fin s, (f.comp (C (γ ^ (l : ℕ)) * X)) ^ (j l) = 0) :
    𝓕.card < Fintype.card F ^ s := by
  classical
  set q := Fintype.card F with hqdef
  have hq : 1 < q := Fintype.one_lt_card
  set n := q - 1 with hn
  set E : F[X] := X ^ n - C γ with hE
  have hirr : Irreducible E := irreducible_E γ hγ
  have := Fact.mk hirr
  set θ := AdjoinRoot.root E with hθdef
  have hE0 : E ≠ 0 := hirr.ne_zero
  have hEdeg : E.natDegree = n := natDegree_X_pow_sub_C
  have hfrob : ∀ (y : AdjoinRoot E) (f : F[X]), (aeval y f) ^ q = aeval (y ^ q) f := by
    intro y f
    rw [← expand_aeval, FiniteField.expand_card, map_pow]
  have hθn : θ ^ n = algebraMap F _ γ := by
    have h0 : aeval θ E = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : θ ^ n - algebraMap F _ γ = 0 := by
      calc θ ^ n - algebraMap F _ γ = aeval θ (X ^ n - C γ : F[X]) := by
            rw [map_sub, map_pow, aeval_X, aeval_C]
        _ = aeval θ E := rfl
        _ = 0 := h0
    exact sub_eq_zero.mp h1
  have hθq : θ ^ q = algebraMap F _ γ * θ := by
    have : q = n + 1 := by omega
    rw [this, pow_succ, hθn]
  have hγq : γ ^ q = γ := FiniteField.pow_card γ
  have hshift : ∀ (f : F[X]) (l : ℕ),
      aeval θ (f.comp (C (γ ^ l) * X)) = (aeval θ f) ^ (q ^ l) := by
    intro f l
    rw [aeval_comp, map_mul, aeval_C, aeval_X]
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ q l, pow_mul, ← ih, hfrob, mul_pow, hθq, ← map_pow, ← mul_assoc, ← map_mul,
        ← pow_mul, mul_comm l q, pow_mul, hγq, ← pow_succ]
  obtain ⟨j₀, hj₀, hcj₀⟩ := hc
  have hex : ∃ k, ∃ j ∈ Js, ¬ E ^ (k + 1) ∣ cj j := by
    refine ⟨(cj j₀).natDegree, j₀, hj₀, fun hdvd => ?_⟩
    have := natDegree_le_of_dvd hdvd hcj₀
    rw [natDegree_pow, hEdeg] at this
    have hn1 : 1 ≤ n := by omega
    nlinarith
  set k₀ := Nat.find hex with hk₀
  obtain ⟨j₁, hj₁, hnd⟩ := Nat.find_spec hex
  have hall : ∀ j ∈ Js, E ^ k₀ ∣ cj j := by
    intro j hj
    by_cases hk : k₀ = 0
    · rw [hk, pow_zero]; exact one_dvd _
    · have h := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
      push Not at h
      have h' := h j hj
      rwa [show k₀ - 1 + 1 = k₀ by omega] at h'
  set c' : (Fin s → ℕ) → F[X] := fun j => cj j / E ^ k₀ with hc'def
  have hc' : ∀ j ∈ Js, E ^ k₀ * c' j = cj j := fun j hj =>
    EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hE0) (hall j hj)
  have hc'1 : ¬ E ∣ c' j₁ := by
    intro h
    apply hnd
    rw [← hc' j₁ hj₁, pow_succ]
    exact mul_dvd_mul_left _ h
  have hrel : ∀ f ∈ 𝓕,
      ∑ j ∈ Js, c' j * ∏ l : Fin s, (f.comp (C (γ ^ (l : ℕ)) * X)) ^ (j l) = 0 := by
    intro f hf
    have h := hroot f hf
    have h2 : ∑ j ∈ Js, cj j * ∏ l : Fin s, (f.comp (C (γ ^ (l : ℕ)) * X)) ^ (j l) =
        E ^ k₀ * ∑ j ∈ Js, c' j * ∏ l : Fin s, (f.comp (C (γ ^ (l : ℕ)) * X)) ^ (j l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← mul_assoc, hc' j hj]
    rw [h2] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hE0)
  set P : (AdjoinRoot E)[X] := ∑ j ∈ Js, C (aeval θ (c' j)) * X ^ (digits q j) with hP
  have hPeval : ∀ f ∈ 𝓕, P.eval (aeval θ f) = 0 := by
    intro f hf
    have h := congrArg (aeval θ) (hrel f hf)
    rw [map_zero, map_sum] at h
    rw [← h, hP, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_prod]
    congr 1
    rw [digits, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro l _
    rw [map_pow (aeval θ), hshift, ← pow_mul, mul_comm]
  have hP0 : P ≠ 0 := by
    intro h
    have hcoeff : P.coeff (digits q j₁) = aeval θ (c' j₁) := by
      rw [hP, finsetSum_coeff]
      rw [Finset.sum_eq_single j₁]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro j hj hne
        rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
        intro heq
        exact hne (digits_inj q _ _ (hJs j hj) (hJs j₁ hj₁) heq.symm)
      · intro h; exact absurd hj₁ h
    rw [h, coeff_zero] at hcoeff
    apply hc'1
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    exact hcoeff.symm
  have hPdeg : P.natDegree ≤ q ^ s - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply le_trans (natDegree_C_mul_le _ _)
    rw [natDegree_X_pow]
    have := digits_lt q j (hJs j hj)
    omega
  have hinj : Set.InjOn (fun f => aeval θ f) (𝓕 : Set F[X]) := by
    intro f hf f' hf' heq
    simp only at heq
    have hdvd : E ∣ f - f' := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, ← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, heq,
        sub_self]
    by_contra hne
    have hne' : f - f' ≠ 0 := sub_ne_zero.mpr hne
    have h1 := natDegree_le_of_dvd hdvd hne'
    have h2 := natDegree_sub_le f f'
    have h3 := hdeg f hf
    have h4 := hdeg f' hf'
    rw [hEdeg] at h1
    omega
  have hcard : (𝓕.image (fun f => aeval θ f)).card = 𝓕.card := Finset.card_image_of_injOn hinj
  have hsub : (𝓕.image (fun f => aeval θ f)).val ⊆ P.roots := by
    intro y hy
    rw [Finset.mem_val, Finset.mem_image] at hy
    obtain ⟨f, hf, rfl⟩ := hy
    rw [mem_roots hP0]
    exact hPeval f hf
  have h5 := card_le_degree_of_subset_roots hsub
  have h6 : 0 < q ^ s := pow_pos (by omega) s
  omega




/-- Lattice points `(i, j) ∈ ℕ × ℕ^s` with `i + d * |j| ≤ D`. -/
def T (s d D : ℕ) : Finset (ℕ × (Fin s → ℕ)) :=
  ((Finset.range (D + 1)) ×ˢ (Fintype.piFinset fun _ : Fin s => Finset.range (D + 1))).filter
    (fun p => p.1 + d * ∑ l, p.2 l ≤ D)

lemma mem_T {s d D : ℕ} (hd : 1 ≤ d) (p : ℕ × (Fin s → ℕ)) :
    p ∈ T s d D ↔ p.1 + d * ∑ l, p.2 l ≤ D := by
  unfold T
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨by omega, fun l => ?_⟩, h⟩
    have h1 : p.2 l ≤ ∑ l, p.2 l :=
      Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, p.2 l ≤ d * ∑ l, p.2 l := Nat.le_mul_of_pos_left _ hd
    omega

lemma card_T_zero (d D : ℕ) : (T 0 d D).card = D + 1 := by
  unfold T
  rw [Finset.filter_true_of_mem]
  · simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    omega

lemma card_T_succ (s d D : ℕ) (hd : 1 ≤ d) :
    (T (s + 1) d D).card = ∑ e ∈ Finset.range (D / d + 1), (T s d (D - d * e)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.2 0) (t := Finset.range (D / d + 1))]
  · apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_range] at he
    have hde : d * e ≤ D := by
      have := Nat.div_mul_le_self D d
      calc d * e ≤ d * (D / d) := Nat.mul_le_mul_left _ (by omega)
        _ = D / d * d := by ring
        _ ≤ D := this
    apply Finset.card_bij' (fun p _ => (p.1, Fin.tail p.2)) (fun x _ => (x.1, Fin.cons e x.2))
    case hi =>
      intro p hp
      rw [Finset.mem_filter, mem_T hd] at hp
      rw [mem_T hd]
      obtain ⟨h1, h2⟩ := hp
      rw [Fin.sum_univ_succ, h2] at h1
      simp only [Fin.tail]
      rw [mul_add] at h1
      omega
    case hj =>
      intro x hx
      rw [mem_T hd] at hx
      rw [Finset.mem_filter, mem_T hd]
      refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_add]
      omega
    case left_inv =>
      intro p hp
      rw [Finset.mem_filter] at hp
      refine Prod.ext rfl ?_
      simp only
      rw [← hp.2]
      exact Fin.cons_self_tail p.2
    case right_inv =>
      intro x hx
      ext
      · rfl
      · simp [Fin.tail]
  · intro p hp
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [Finset.mem_coe, mem_T hd] at hp
    have h1 : p.2 0 ≤ ∑ l, p.2 l :=
      Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    have h2 : d * p.2 0 ≤ D := le_trans (Nat.mul_le_mul_left d h1) (by omega)
    have h3 : p.2 0 ≤ D / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    omega

/-- `x^{k+1} - y^{k+1} ≤ (k+1) x^k (x - y)` for `0 ≤ y ≤ x`. -/
lemma pow_sub_pow_le' (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) (k : ℕ) :
    x ^ (k + 1) - y ^ (k + 1) ≤ (k + 1) * x ^ k * (x - y) := by
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have : ∀ i ∈ Finset.range (k + 1), x ^ i * y ^ (k + 1 - 1 - i) ≤ x ^ k := by
    intro i hi
    rw [Finset.mem_range] at hi
    calc x ^ i * y ^ (k + 1 - 1 - i) ≤ x ^ i * x ^ (k + 1 - 1 - i) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          exact pow_le_pow_left₀ hy hxy _
      _ = x ^ k := by rw [← pow_add]; congr 1; omega
  calc ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k + 1 - 1 - i)
      ≤ ∑ i ∈ Finset.range (k + 1), x ^ k := Finset.sum_le_sum this
    _ = (k + 1) * x ^ k := by simp

/-- Telescoping lower bound (a Riemann sum for `∫ (D+1-dx)^k`). -/
lemma telescope (D d k : ℕ) (hd : 1 ≤ d) :
    ((D : ℝ) + 1) ^ (k + 1) ≤
      (k + 1) * d * ∑ e ∈ Finset.range (D / d + 1), (((D - d * e : ℕ) : ℝ) + 1) ^ k := by
  set E := D / d with hE
  let b : ℕ → ℝ := fun e => max ((D : ℝ) + 1 - d * e) 0
  have hb0 : b 0 = D + 1 := by
    simp only [b, Nat.cast_zero, mul_zero, sub_zero]
    exact max_eq_left (by positivity)
  have hdE : D < d * (E + 1) := Nat.lt_mul_div_succ D (by omega)
  have hdE' : ((D : ℝ) + 1) ≤ d * ((E : ℝ) + 1) := by exact_mod_cast hdE
  have hbE : b (E + 1) = 0 := by
    simp only [b]; push_cast
    exact max_eq_right (by linarith)
  have hle : ∀ e ∈ Finset.range (E + 1), d * e ≤ D := by
    intro e he
    rw [Finset.mem_range] at he
    have := Nat.div_mul_le_self D d
    calc d * e ≤ d * E := Nat.mul_le_mul_left _ (by omega)
      _ = E * d := by ring
      _ ≤ D := this
  have hbe : ∀ e ∈ Finset.range (E + 1), b e = ((D - d * e : ℕ) : ℝ) + 1 := by
    intro e he
    have h := hle e he
    simp only [b]
    rw [Nat.cast_sub h]; push_cast
    have : (d : ℝ) * e ≤ D := by exact_mod_cast h
    rw [max_eq_left (by linarith)]; ring
  have key : ∀ e ∈ Finset.range (E + 1),
      b e ^ (k + 1) - b (e + 1) ^ (k + 1) ≤ (k + 1) * d * (((D - d * e : ℕ) : ℝ) + 1) ^ k := by
    intro e he
    rw [← hbe e he]
    have h0 : 0 ≤ b (e + 1) := le_max_right _ _
    have h1 : b (e + 1) ≤ b e := by
      simp only [b]; push_cast
      apply max_le_max _ le_rfl
      have : (0 : ℝ) ≤ d := by positivity
      nlinarith
    have h2 : b e - b (e + 1) ≤ d := by
      have hbe' : b e = (D : ℝ) + 1 - d * e := by
        rw [hbe e he, Nat.cast_sub (hle e he)]; push_cast; ring
      have h3 : (D : ℝ) + 1 - d * ((e : ℝ) + 1) ≤ b (e + 1) := by
        simp only [b]; push_cast; exact le_max_left _ _
      have h4 : (d : ℝ) * ((e : ℝ) + 1) = d * e + d := by ring
      rw [hbe']; linarith
    have hbnn : 0 ≤ b e := le_max_right _ _
    calc b e ^ (k + 1) - b (e + 1) ^ (k + 1) ≤ (k + 1) * b e ^ k * (b e - b (e + 1)) :=
          pow_sub_pow_le' _ _ h0 h1 k
      _ ≤ (k + 1) * b e ^ k * d := by
          apply mul_le_mul_of_nonneg_left h2
          positivity
      _ = (k + 1) * d * b e ^ k := by ring
  have tele := Finset.sum_range_sub' (fun e => b e ^ (k + 1)) (E + 1)
  rw [hb0, hbE, zero_pow (by omega), sub_zero] at tele
  rw [← tele, Finset.mul_sum]
  exact Finset.sum_le_sum key

lemma card_T_lower (d : ℕ) (hd : 1 ≤ d) : ∀ (s D : ℕ),
    ((D : ℝ) + 1) ^ (s + 1) ≤ (Nat.factorial (s + 1) : ℝ) * (d : ℝ) ^ s * (T s d D).card := by
  intro s
  induction s with
  | zero =>
    intro D
    rw [card_T_zero]; norm_num
  | succ s ih =>
    intro D
    rw [card_T_succ s d D hd]
    push_cast
    rw [Finset.mul_sum]
    have h := telescope D d (s + 1) hd
    calc ((D : ℝ) + 1) ^ (s + 1 + 1)
        ≤ (↑(s + 1) + 1) * d * ∑ e ∈ Finset.range (D / d + 1), (((D - d * e : ℕ) : ℝ) + 1) ^ (s + 1) := by
          push_cast at h ⊢; exact h
      _ = ∑ e ∈ Finset.range (D / d + 1), (↑(s + 1) + 1) * d * (((D - d * e : ℕ) : ℝ) + 1) ^ (s + 1) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ Finset.range (D / d + 1),
            (Nat.factorial (s + 1 + 1) : ℝ) * (d : ℝ) ^ (s + 1) * ((T s d (D - d * e)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro e _
          have := ih (D - d * e)
          rw [Nat.factorial_succ (s + 1)]
          push_cast
          have hd0 : (0 : ℝ) ≤ d := by positivity
          calc ((s : ℝ) + 1 + 1) * d * (((D - d * e : ℕ) : ℝ) + 1) ^ (s + 1)
              ≤ ((s : ℝ) + 1 + 1) * d * ((Nat.factorial (s + 1) : ℝ) * (d : ℝ) ^ s *
                  ((T s d (D - d * e)).card : ℝ)) := by
                apply mul_le_mul_of_nonneg_left this; positivity
            _ = ((s : ℝ) + 1 + 1) * (Nat.factorial (s + 1) : ℝ) * ((d : ℝ) ^ s * d) *
                  ((T s d (D - d * e)).card : ℝ) := by ring
            _ = _ := by rw [← pow_succ]

lemma ascFactorial_sum (M k : ℕ) :
    (k + 1) * ∑ K ∈ Finset.range M, (K + 1).ascFactorial k = M.ascFactorial (k + 1) := by
  induction M with
  | zero => simp [Nat.zero_ascFactorial]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    have h := Nat.succ_ascFactorial M k
    simp only [Nat.succ_eq_add_one] at h
    rw [← h]
    ring

lemma card_T_one : ∀ (s D : ℕ), Nat.factorial (s + 1) * (T s 1 D).card = (D + 1).ascFactorial (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro D
    rw [card_T_zero]; simp [Nat.ascFactorial_succ]
  | succ s ih =>
    intro D
    rw [card_T_succ s 1 D le_rfl, Nat.div_one, Finset.mul_sum]
    have : ∀ e ∈ Finset.range (D + 1),
        Nat.factorial (s + 1 + 1) * (T s 1 (D - 1 * e)).card =
          (s + 2) * (D - e + 1).ascFactorial (s + 1) := by
      intro e _
      rw [Nat.factorial_succ (s + 1), mul_assoc, ih, one_mul]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have h2 : ∑ e ∈ Finset.range (D + 1), (D - e + 1).ascFactorial (s + 1) =
        ∑ K ∈ Finset.range (D + 1), (K + 1).ascFactorial (s + 1) := by
      rw [← Finset.sum_range_reflect (fun K => (K + 1).ascFactorial (s + 1)) (D + 1)]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mem_range] at he
      congr 1
    rw [h2, ascFactorial_sum]


open Polynomial


/-- The exponent vector of `X^i Y^j`, with `X` the variable `none` and `Y_l` the variable `some l`. -/
noncomputable def toMon {s : ℕ} (x : ℕ × (Fin s → ℕ)) : Option (Fin s) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => Option.elim v x.1 x.2)

lemma toMon_none {s : ℕ} (x : ℕ × (Fin s → ℕ)) : toMon x none = x.1 := rfl
lemma toMon_some {s : ℕ} (x : ℕ × (Fin s → ℕ)) (l : Fin s) : toMon x (some l) = x.2 l := rfl

lemma toMon_inj {s : ℕ} : Function.Injective (toMon (s := s)) := by
  intro x y h
  have h1 : x.1 = y.1 := by rw [← toMon_none x, ← toMon_none y, h]
  have h2 : x.2 = y.2 := funext fun l => by rw [← toMon_some x l, ← toMon_some y l, h]
  exact Prod.ext h1 h2

lemma toMon_of {s : ℕ} (μ : Option (Fin s) →₀ ℕ) : toMon (μ none, fun l => μ (some l)) = μ := by
  ext v; cases v <;> rfl

/-- Translation `X_v ↦ X_v + P_v`. -/
noncomputable def shift {σ : Type} (P : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  MvPolynomial.aeval (fun v => MvPolynomial.X v + MvPolynomial.C (P v))

omit [Fintype F] [DecidableEq F] in
theorem mult_dvd {σ : Type} [Fintype σ] (Q : MvPolynomial σ F) (P : σ → F) (G : σ → F[X])
    (a : F) (β : ℕ) (hG : ∀ v, (X - C a) ∣ G v - C (P v))
    (hQ : ∀ μ : σ →₀ ℕ, (∑ v, μ v) < β → MvPolynomial.coeff μ (shift P Q) = 0) :
    (X - C a) ^ β ∣ MvPolynomial.aeval G Q := by
  have key : (MvPolynomial.aeval G : MvPolynomial σ F →ₐ[F] F[X]) =
      (MvPolynomial.aeval (fun v => G v - C (P v))).comp (shift P) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [shift, Polynomial.algebraMap_eq]
  rw [key, AlgHom.comp_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Finset.dvd_sum
  intro μ _
  by_cases hdeg : (∑ v, μ v) < β
  · rw [hQ μ hdeg, map_zero, zero_mul]; exact dvd_zero _
  · push Not at hdeg
    apply Dvd.dvd.mul_left
    calc (X - C a) ^ β ∣ (X - C a) ^ (∑ v, μ v) := pow_dvd_pow _ hdeg
      _ = ∏ v, (X - C a) ^ (μ v) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ∣ ∏ v, (G v - C (P v)) ^ (μ v) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun v _ => pow_dvd_pow_of_dvd (hG v) _)

omit [Fintype F] [DecidableEq F] in
theorem deg_le {s : ℕ} (Q : MvPolynomial (Option (Fin s)) F) (g : Fin s → F[X]) (d D : ℕ)
    (hg : ∀ l, (g l).natDegree ≤ d)
    (hQ : ∀ μ ∈ Q.support, μ none + d * ∑ l, μ (some l) ≤ D) :
    (MvPolynomial.aeval (fun v : Option (Fin s) => Option.elim v X g) Q).natDegree ≤ D := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply natDegree_sum_le_of_forall_le
  intro μ hμ
  rw [Polynomial.algebraMap_eq]
  refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_prod_le _ _) ?_)
  rw [Fintype.sum_option]
  have h1 : ((X : F[X]) ^ μ none).natDegree ≤ μ none := by
    refine le_trans natDegree_pow_le ?_
    rw [natDegree_X, mul_one]
  have h2 : ∀ l, (g l ^ μ (some l)).natDegree ≤ d * μ (some l) := by
    intro l
    calc (g l ^ μ (some l)).natDegree ≤ μ (some l) * (g l).natDegree := natDegree_pow_le
      _ ≤ μ (some l) * d := Nat.mul_le_mul_left _ (hg l)
      _ = d * μ (some l) := mul_comm _ _
  have h3 := hQ μ hμ
  have h4 : ∑ l, (g l ^ μ (some l)).natDegree ≤ d * ∑ l, μ (some l) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun l _ => h2 l)
  simp only [Option.elim]
  omega

/-- The polynomial with coefficient vector `c` on the monomials of `Mon`. -/
noncomputable def psi {s : ℕ} (Mon : Finset (ℕ × (Fin s → ℕ))) :
    ({x // x ∈ Mon} → F) →ₗ[F] MvPolynomial (Option (Fin s)) F where
  toFun c := ∑ x : {x // x ∈ Mon}, MvPolynomial.monomial (toMon x.1) (c x)
  map_add' c c' := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, MvPolynomial.smul_monomial]

omit [Fintype F] in
lemma coeff_psi {s : ℕ} (Mon : Finset (ℕ × (Fin s → ℕ))) (c : {x // x ∈ Mon} → F)
    (x : {x // x ∈ Mon}) : MvPolynomial.coeff (toMon x.1) (psi Mon c) = c x := by
  classical
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne; rw [if_neg]; intro h; exact hne (Subtype.ext (toMon_inj h))
  · intro h; exact absurd (Finset.mem_univ x) h

omit [Fintype F] in
lemma support_psi {s : ℕ} (Mon : Finset (ℕ × (Fin s → ℕ))) (c : {x // x ∈ Mon} → F)
    (μ : Option (Fin s) →₀ ℕ) (hμ : μ ∈ (psi Mon c).support) : ∃ x ∈ Mon, toMon x = μ := by
  classical
  by_contra h
  push Not at h
  rw [MvPolynomial.mem_support_iff] at hμ
  apply hμ
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro y _
  rw [if_neg (h y.1 y.2)]

omit [Fintype F] [DecidableEq F] in
lemma aeval_psi {s : ℕ} (Mon : Finset (ℕ × (Fin s → ℕ))) (c : {x // x ∈ Mon} → F)
    (g : Fin s → F[X]) :
    MvPolynomial.aeval (fun v : Option (Fin s) => Option.elim v X g) (psi Mon c) =
      ∑ x : {x // x ∈ Mon}, C (c x) * X ^ x.1.1 * ∏ l, g l ^ (x.1.2 l) := by
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk, map_sum, MvPolynomial.aeval_monomial]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fintype.prod_option, Polynomial.algebraMap_eq]
  simp only [Option.elim, toMon_none, toMon_some, mul_assoc]

omit [Fintype F] [DecidableEq F] in
theorem interpolate {s : ℕ} {ι : Type} [Fintype ι] (Mon Cons : Finset (ℕ × (Fin s → ℕ)))
    (P : ι → Option (Fin s) → F)
    (hcard : Fintype.card ι * Cons.card < Mon.card) :
    ∃ c : {x // x ∈ Mon} → F, c ≠ 0 ∧
      ∀ i : ι, ∀ y ∈ Cons, MvPolynomial.coeff (toMon y) (shift (P i) (psi Mon c)) = 0 := by
  let Φ : ({x // x ∈ Mon} → F) →ₗ[F] (ι × {y // y ∈ Cons} → F) :=
    LinearMap.pi (fun p => (MvPolynomial.lcoeff F (toMon p.2.1)) ∘ₗ
      (shift (P p.1)).toLinearMap ∘ₗ psi Mon)
  have hlt : Module.finrank F (ι × {y // y ∈ Cons} → F) <
      Module.finrank F ({x // x ∈ Mon} → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe]
    exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, hc0, fun i y hy => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) (i, ⟨y, hy⟩)
  simpa [Φ] using this


lemma rs_poly (γ : F) (m d : ℕ) (c : Fin ((Fintype.card F - 1) / m) → Fin m → F)
    (hc : c ∈ TFNPRom.foldedRS γ m d) :
    ∃ f : F[X], f.natDegree ≤ d ∧ ∀ (i : Fin ((Fintype.card F - 1) / m)) (k : Fin m),
      c i k = f.eval (γ ^ ((i : ℕ) * m + k)) := by
  classical
  unfold TFNPRom.foldedRS at hc
  rw [Finset.mem_image] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  unfold TFNPRom.reedSolomon at hc'
  rw [Finset.mem_filter] at hc'
  obtain ⟨f, hf, hfc⟩ := hc'.2
  refine ⟨f, hf, fun i k => ?_⟩
  unfold TFNPRom.foldBlocks
  rw [hfc]

omit [DecidableEq F] in
lemma card_rs_zero (γ : F) : (TFNPRom.reedSolomon γ 0).card ≤ Fintype.card F := by
  classical
  have hsub : TFNPRom.reedSolomon γ 0 ⊆ (Finset.univ : Finset F).image (fun a => fun _ => a) := by
    intro c hc
    unfold TFNPRom.reedSolomon at hc
    rw [Finset.mem_filter] at hc
    obtain ⟨f, hf, hfc⟩ := hc.2
    rw [Finset.mem_image]
    refine ⟨f.coeff 0, Finset.mem_univ _, ?_⟩
    funext i
    rw [hfc i]
    conv_rhs => rw [eq_C_of_natDegree_le_zero hf]
    rw [eval_C]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_univ

/-- The interpolation point attached to `(i, w, j)`: `(γ^{im+j}, w_j, …, w_{j+s-1})`. -/
def Pt (γ : F) (m s : ℕ) {N : ℕ} (x : Σ _ : Fin N, (Fin m → F) × Fin (m - s + 1)) :
    Option (Fin s) → F :=
  fun v => Option.elim v (γ ^ ((x.1 : ℕ) * m + (x.2.2 : ℕ)))
    (fun l => if h : (x.2.2 : ℕ) + l < m then x.2.1 ⟨(x.2.2 : ℕ) + l, h⟩ else 0)

theorem agree_zero (γ : F) (hγ : orderOf γ = Fintype.card F - 1) (m s β D d : ℕ) (hs₁ : 1 ≤ s)
    (hs : s ≤ m)
    (hm : m ∣ Fintype.card F - 1)
    (S : Fin ((Fintype.card F - 1) / m) → Finset (Fin m → F))
    (I0 : Finset (Σ _ : Fin ((Fintype.card F - 1) / m), (Fin m → F) × Fin (m - s + 1)))
    (hI0 : ∀ i (w : Fin m → F) (j : Fin (m - s + 1)), w ∈ S i →
      (⟨i, (w, j)⟩ : Σ _ : Fin ((Fintype.card F - 1) / m), (Fin m → F) × Fin (m - s + 1)) ∈ I0)
    (Q : MvPolynomial (Option (Fin s)) F)
    (hQdeg : ∀ μ ∈ Q.support, μ none + d * ∑ l, μ (some l) ≤ D)
    (hQmult : ∀ x : {x // x ∈ I0}, ∀ μ : Option (Fin s) →₀ ℕ, (∑ v, μ v) < β →
       MvPolynomial.coeff μ (shift (Pt γ m s x.1) Q) = 0)
    (f : F[X]) (hf : f.natDegree ≤ d) (cw : Fin ((Fintype.card F - 1) / m) → Fin m → F)
    (hcw : ∀ i k, cw i k = f.eval (γ ^ ((i : ℕ) * m + k)))
    (A : Finset (Fin ((Fintype.card F - 1) / m))) (hA : ∀ i ∈ A, cw i ∈ S i)
    (hAt : D < A.card * (m - s + 1) * β) :
    MvPolynomial.aeval (fun v : Option (Fin s) =>
      Option.elim v X (fun l => f.comp (C (γ ^ (l : ℕ)) * X))) Q = 0 := by
  by_contra hR
  have hNm : (Fintype.card F - 1) / m * m = Fintype.card F - 1 := Nat.div_mul_cancel hm
  let e : Fin ((Fintype.card F - 1) / m) × Fin (m - s + 1) → F :=
    fun p => γ ^ ((p.1 : ℕ) * m + p.2)
  have hlt : ∀ p : Fin ((Fintype.card F - 1) / m) × Fin (m - s + 1),
      (p.1 : ℕ) * m + p.2 < orderOf γ := by
    intro p
    rw [hγ]
    have h1 := p.1.2
    have h2 := p.2.2
    have h3 : (p.1 : ℕ) + 1 ≤ (Fintype.card F - 1) / m := h1
    have h4 : (p.2 : ℕ) < m := by omega
    calc (p.1 : ℕ) * m + p.2 < (p.1 : ℕ) * m + m := by omega
      _ = ((p.1 : ℕ) + 1) * m := by ring
      _ ≤ (Fintype.card F - 1) / m * m := Nat.mul_le_mul_right _ h3
      _ = Fintype.card F - 1 := hNm
  have he_inj : Set.InjOn e ↑(A ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))) := by
    intro p _ p' _ hpp
    have h := pow_injOn_Iio_orderOf (hlt p) (hlt p') hpp
    have hp2 : (p.2 : ℕ) < m := by have := p.2.2; omega
    have hp2' : (p'.2 : ℕ) < m := by have := p'.2.2; omega
    have hmpos : 0 < m := by omega
    have h2 : (p.2 : ℕ) = p'.2 := by
      have := congrArg (· % m) h
      rw [add_comm, Nat.add_mul_mod_self_right, add_comm ((p'.1 : ℕ) * m),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hp2'] at this
      exact this
    have h1 : (p.1 : ℕ) = p'.1 := by
      rw [h2] at h
      have := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_right hmpos this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hdvd : ∀ p ∈ A ×ˢ (Finset.univ : Finset (Fin (m - s + 1))),
      (X - C (e p)) ^ β ∣ MvPolynomial.aeval (fun v : Option (Fin s) =>
        Option.elim v X (fun l => f.comp (C (γ ^ (l : ℕ)) * X))) Q := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hmem := hI0 p.1 (cw p.1) p.2 (hA p.1 hp.1)
    apply mult_dvd Q (Pt γ m s ⟨p.1, (cw p.1, p.2)⟩) _ (e p) β _ (hQmult ⟨_, hmem⟩)
    intro v
    cases v with
    | none => exact dvd_refl _
    | some l =>
      rw [dvd_iff_isRoot]
      have hjl : (p.2 : ℕ) + l < m := by have := p.2.2; have := l.2; omega
      simp only [Pt, Option.elim, IsRoot, eval_sub, eval_C, eval_comp, eval_mul, eval_X]
      rw [dif_pos hjl, hcw]
      simp only [e]
      rw [← pow_add, sub_eq_zero]
      congr 2
      ring
  have hprod : ∏ p ∈ A ×ˢ (Finset.univ : Finset (Fin (m - s + 1))), (X - C (e p)) ^ β ∣
      MvPolynomial.aeval (fun v : Option (Fin s) =>
        Option.elim v X (fun l => f.comp (C (γ ^ (l : ℕ)) * X))) Q := by
    apply Finset.prod_dvd_of_coprime _ hdvd
    intro p hp p' hp' hne
    have hne' : e p ≠ e p' := fun h => hne (he_inj hp hp' h)
    exact IsCoprime.pow ((Polynomial.pairwise_coprime_X_sub_C (s := (id : F → F))
      Function.injective_id) hne')
  have hdegR := deg_le Q (fun l => f.comp (C (γ ^ (l : ℕ)) * X)) d D (fun l => by
    calc (f.comp (C (γ ^ (l : ℕ)) * X)).natDegree
        ≤ f.natDegree * (C (γ ^ (l : ℕ)) * X).natDegree := natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hf ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = d := mul_one d) hQdeg
  have hdegP : (∏ p ∈ A ×ˢ (Finset.univ : Finset (Fin (m - s + 1))),
      (X - C (e p)) ^ β).natDegree = A.card * (m - s + 1) * β := by
    rw [natDegree_prod_of_monic _ _ (fun p _ => (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have := natDegree_le_of_dvd hprod hR
  omega


lemma of_mem_filter_any {α : Type} (s : Finset α) (p : α → Prop) (inst : DecidablePred p) (a : α)
    (h : a ∈ @Finset.filter α p inst s) : p a := (Finset.mem_filter.mp h).2

theorem main_thm (γ : F)
    (hγ : orderOf γ = Fintype.card F - 1) (m d s α β : ℕ) (δ : ℝ)
    (hm : m ∣ Fintype.card F - 1) (hα : 0 < α) (hβ : 0 < β) (hs₁ : 1 ≤ s) (hs : s ≤ m)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h₁ : (1 + (s : ℝ) / β) *
        (((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) /
          ((m : ℝ) - s + 1) ≤ (1 - δ) * ((Fintype.card F - 1 : ℕ) : ℝ) / m)
    (h₂ : ((β : ℝ) + s) * (((Fintype.card F - 1 : ℕ) : ℝ) * α / d) ^ ((1 : ℝ) / ((s : ℝ) + 1)) <
      (Fintype.card F : ℝ)) :
    TFNPRom.IsListRecoverable (TFNPRom.foldedRS γ m d) δ α (Fintype.card F ^ s) := by
  classical
  intro S hS
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hm0 : 0 < m := by omega
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · subst hd0
    calc _ ≤ (TFNPRom.foldedRS γ m 0).card := Finset.card_filter_le _ _
      _ ≤ (TFNPRom.reedSolomon γ 0).card := Finset.card_image_le
      _ ≤ Fintype.card F := card_rs_zero γ
      _ ≤ Fintype.card F ^ s := Nat.le_self_pow (by omega) _
  -- reduce to a statement about any set of agreeing codewords
  suffices key : ∀ 𝓛 : Finset (Fin ((Fintype.card F - 1) / m) → Fin m → F),
      𝓛 ⊆ TFNPRom.foldedRS γ m d →
      (∀ cw ∈ 𝓛, ∃ A : Finset (Fin ((Fintype.card F - 1) / m)),
        (1 - δ) * (((Fintype.card F - 1) / m : ℕ) : ℝ) ≤ (A.card : ℝ) ∧ ∀ i ∈ A, cw i ∈ S i) →
      𝓛.card ≤ Fintype.card F ^ s by
    apply key
    · exact Finset.filter_subset _ _
    · intro cw hcw
      rw [Finset.mem_filter] at hcw
      exact ⟨_, hcw.2, fun i hi => of_mem_filter_any _ _ _ i hi⟩
  intro 𝓛 h𝓛 hagree
  -- notation
  have hn1 : 1 ≤ Fintype.card F - 1 := by omega
  have hnpos : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hNm : (Fintype.card F - 1) / m * m = Fintype.card F - 1 := Nat.div_mul_cancel hm
  have hNreal : (((Fintype.card F - 1) / m : ℕ) : ℝ) = ((Fintype.card F - 1 : ℕ) : ℝ) / m := by
    rw [Nat.cast_div hm (by positivity)]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hαpos : (0 : ℝ) < α := by exact_mod_cast hα
  have hβpos : (0 : ℝ) < β := by exact_mod_cast hβ
  have he : (1 : ℝ) / ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  -- the real quantities `Y = (n α d^s)^{1/(s+1)}` and `Xr = (β + s) Y`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ,
      Y = (((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) :=
    ⟨_, rfl⟩
  rw [← hYdef] at h₁
  have hYpow : Y ^ (s + 1) = ((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s := by
    rw [hYdef, he]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hYpos : 0 < Y := by rw [hYdef]; apply Real.rpow_pos_of_pos; positivity
  obtain ⟨Xr, hXdef⟩ : ∃ Xr : ℝ, Xr = ((β : ℝ) + s) * Y := ⟨_, rfl⟩
  have hX0 : 0 < Xr := by rw [hXdef]; positivity
  -- `d < n`
  have hdn : d < Fintype.card F - 1 := by
    by_contra hcon
    push Not at hcon
    have hnd : ((Fintype.card F - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hcon
    have hYn : ((Fintype.card F - 1 : ℕ) : ℝ) ≤ Y := by
      have h1 : ((Fintype.card F - 1 : ℕ) : ℝ) ^ (s + 1) ≤
          ((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s := by
        rw [pow_succ']
        have h2 : ((Fintype.card F - 1 : ℕ) : ℝ) ^ s ≤ (d : ℝ) ^ s :=
          pow_le_pow_left₀ (by positivity) hnd s
        have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast hα
        calc ((Fintype.card F - 1 : ℕ) : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ) ^ s
            ≤ ((Fintype.card F - 1 : ℕ) : ℝ) * (d : ℝ) ^ s := by gcongr
          _ = ((Fintype.card F - 1 : ℕ) : ℝ) * 1 * (d : ℝ) ^ s := by ring
          _ ≤ ((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s := by gcongr
      calc ((Fintype.card F - 1 : ℕ) : ℝ)
          = (((Fintype.card F - 1 : ℕ) : ℝ) ^ (s + 1)) ^ (((s + 1 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
        _ ≤ Y := by
            rw [hYdef, he]; exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have hms : (0 : ℝ) < (m : ℝ) - s + 1 := by
      have : (s : ℝ) ≤ m := by exact_mod_cast hs
      linarith
    have hms' : (m : ℝ) - s + 1 ≤ m := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
      linarith
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    have hA : ((Fintype.card F - 1 : ℕ) : ℝ) / m ≤ (1 + (s : ℝ) / β) * Y / ((m : ℝ) - s + 1) := by
      rw [div_le_div_iff₀ hmr hms]
      have h3 : (1 : ℝ) ≤ 1 + (s : ℝ) / β := by
        have : (0 : ℝ) ≤ (s : ℝ) / β := by positivity
        linarith
      calc ((Fintype.card F - 1 : ℕ) : ℝ) * ((m : ℝ) - s + 1)
          ≤ Y * m := by
            have := mul_le_mul hYn hms' hms.le hYpos.le
            linarith
        _ ≤ (1 + (s : ℝ) / β) * Y * m := by
            have : Y ≤ (1 + (s : ℝ) / β) * Y := by nlinarith
            nlinarith
    have hB : (1 - δ) * ((Fintype.card F - 1 : ℕ) : ℝ) / m < ((Fintype.card F - 1 : ℕ) : ℝ) / m := by
      apply div_lt_div_of_pos_right _ hmr
      nlinarith
    linarith
  -- `Xr < d q`
  have hXdq : Xr < d * Fintype.card F := by
    obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ,
        Z = (((Fintype.card F - 1 : ℕ) : ℝ) * α / d) ^ ((1 : ℝ) / ((s : ℝ) + 1)) := ⟨_, rfl⟩
    rw [← hZdef] at h₂
    have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
    have hZpow : Z ^ (s + 1) = ((Fintype.card F - 1 : ℕ) : ℝ) * α / d := by
      rw [hZdef, he]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
    have hYZ : Y = d * Z := by
      have h1 : ((d : ℝ) * Z) ^ (s + 1) = ((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s := by
        rw [mul_pow, hZpow]; field_simp; ring
      rw [hYdef, he, ← h1]
      exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    rw [hXdef, hYZ]
    calc ((β : ℝ) + s) * (d * Z) = d * (((β : ℝ) + s) * Z) := by ring
      _ < d * Fintype.card F := mul_lt_mul_of_pos_left h₂ hdpos
  -- the degree bound `D = ⌈Xr⌉ - 1`
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = ⌈Xr⌉₊ - 1 := ⟨_, rfl⟩
  have hceil1 : 1 ≤ ⌈Xr⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr hX0))
  have hD1 : D + 1 = ⌈Xr⌉₊ := by omega
  have hD1r : (D : ℝ) + 1 = (⌈Xr⌉₊ : ℝ) := by exact_mod_cast hD1
  have hXD : Xr ≤ (D : ℝ) + 1 := by rw [hD1r]; exact Nat.le_ceil Xr
  have hDX : (D : ℝ) < Xr := by
    have := Nat.ceil_lt_add_one hX0.le
    linarith
  have hDdq : D < d * Fintype.card F := by
    have : (D : ℝ) < d * Fintype.card F := lt_trans hDX hXdq
    exact_mod_cast this
  -- index set of interpolation points
  obtain ⟨I0, hI0def⟩ : ∃ I0 : Finset (Σ _ : Fin ((Fintype.card F - 1) / m),
      (Fin m → F) × Fin (m - s + 1)),
      I0 = (Finset.univ : Finset (Fin ((Fintype.card F - 1) / m))).sigma
        (fun i => S i ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))) := ⟨_, rfl⟩
  have hI0 : ∀ i (w : Fin m → F) (j : Fin (m - s + 1)), w ∈ S i →
      (⟨i, (w, j)⟩ : Σ _ : Fin ((Fintype.card F - 1) / m), (Fin m → F) × Fin (m - s + 1)) ∈ I0 := by
    intro i w j hw
    rw [hI0def, Finset.mem_sigma, Finset.mem_product]
    exact ⟨Finset.mem_univ _, hw, Finset.mem_univ _⟩
  -- counting
  have hcount : Fintype.card {x // x ∈ I0} * (T s 1 (β - 1)).card < (T s d D).card := by
    have hI : Fintype.card {x // x ∈ I0} ≤ (Fintype.card F - 1) * α := by
      rw [Fintype.card_coe, hI0def, Finset.card_sigma]
      calc ∑ i : Fin ((Fintype.card F - 1) / m),
            (S i ×ˢ (Finset.univ : Finset (Fin (m - s + 1)))).card
          = ∑ i : Fin ((Fintype.card F - 1) / m), (S i).card * (m - s + 1) := by
            simp [Finset.card_product]
        _ ≤ ∑ i : Fin ((Fintype.card F - 1) / m), α * (m - s + 1) :=
            Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hS i))
        _ = (Fintype.card F - 1) / m * (α * (m - s + 1)) := by simp
        _ ≤ (Fintype.card F - 1) * α := by
            have h1 : m - s + 1 ≤ m := by omega
            calc (Fintype.card F - 1) / m * (α * (m - s + 1))
                ≤ (Fintype.card F - 1) / m * (α * m) := by gcongr
              _ = (Fintype.card F - 1) / m * m * α := by ring
              _ = (Fintype.card F - 1) * α := by rw [hNm]
    have hC := card_T_one s (β - 1)
    have hlt := Nat.ascFactorial_lt_pow_add (β - 1) (k := s + 1) (by omega)
    rw [show β - 1 + 1 = β by omega] at hC hlt
    rw [show β - 1 + (s + 1) = β + s by omega] at hlt
    have hMon := card_T_lower d hd1 s D
    have hIr : (Fintype.card {x // x ∈ I0} : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) * α := by
      exact_mod_cast hI
    have hCr : ((s + 1).factorial : ℝ) * (T s 1 (β - 1)).card < ((β : ℝ) + s) ^ (s + 1) := by
      have : (s + 1).factorial * (T s 1 (β - 1)).card < (β + s) ^ (s + 1) := hC ▸ hlt
      exact_mod_cast this
    have hXpow : Xr ^ (s + 1) = ((β : ℝ) + s) ^ (s + 1) *
        (((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s) := by rw [hXdef, mul_pow, hYpow]
    have hXD' : Xr ^ (s + 1) ≤ ((D : ℝ) + 1) ^ (s + 1) := pow_le_pow_left₀ hX0.le hXD _
    have hkey : ((s + 1).factorial : ℝ) * (d : ℝ) ^ s *
        ((Fintype.card {x // x ∈ I0} : ℝ) * (T s 1 (β - 1)).card)
        < ((s + 1).factorial : ℝ) * (d : ℝ) ^ s * (T s d D).card := by
      have hnα : (0 : ℝ) < ((Fintype.card F - 1 : ℕ) : ℝ) * α := by positivity
      calc ((s + 1).factorial : ℝ) * (d : ℝ) ^ s *
            ((Fintype.card {x // x ∈ I0} : ℝ) * (T s 1 (β - 1)).card)
          = (d : ℝ) ^ s * (Fintype.card {x // x ∈ I0} : ℝ) *
              (((s + 1).factorial : ℝ) * (T s 1 (β - 1)).card) := by ring
        _ ≤ (d : ℝ) ^ s * (((Fintype.card F - 1 : ℕ) : ℝ) * α) *
              (((s + 1).factorial : ℝ) * (T s 1 (β - 1)).card) := by gcongr
        _ < (d : ℝ) ^ s * (((Fintype.card F - 1 : ℕ) : ℝ) * α) * ((β : ℝ) + s) ^ (s + 1) := by
            gcongr
        _ = Xr ^ (s + 1) := by rw [hXpow]; ring
        _ ≤ ((D : ℝ) + 1) ^ (s + 1) := hXD'
        _ ≤ ((s + 1).factorial : ℝ) * (d : ℝ) ^ s * (T s d D).card := hMon
    have := lt_of_mul_lt_mul_left hkey (by positivity)
    exact_mod_cast this
  -- interpolation
  obtain ⟨c, hc0, hcons⟩ := interpolate (T s d D) (T s 1 (β - 1))
    (fun x : {x // x ∈ I0} => Pt γ m s x.1) hcount
  have hQdeg : ∀ μ ∈ (psi (T s d D) c).support, μ none + d * ∑ l, μ (some l) ≤ D := by
    intro μ hμ
    obtain ⟨x, hx, rfl⟩ := support_psi _ c μ hμ
    rw [toMon_none]
    simp only [toMon_some]
    exact (mem_T hd1 x).mp hx
  have hQmult : ∀ x : {x // x ∈ I0}, ∀ μ : Option (Fin s) →₀ ℕ, (∑ v, μ v) < β →
      MvPolynomial.coeff μ (shift (Pt γ m s x.1) (psi (T s d D) c)) = 0 := by
    intro x μ hμ
    have hmem : (μ none, fun l => μ (some l)) ∈ T s 1 (β - 1) := by
      rw [mem_T le_rfl]
      rw [Fintype.sum_option] at hμ
      simp only [one_mul]
      omega
    have := hcons x _ hmem
    rwa [toMon_of] at this
  -- polynomials of the codewords
  let pol : (Fin ((Fintype.card F - 1) / m) → Fin m → F) → F[X] := fun cw =>
    if h : ∃ f : F[X], f.natDegree ≤ d ∧ ∀ (i : Fin ((Fintype.card F - 1) / m)) (k : Fin m),
        cw i k = f.eval (γ ^ ((i : ℕ) * m + k)) then Classical.choose h else 0
  have hpol : ∀ cw ∈ TFNPRom.foldedRS γ m d, (pol cw).natDegree ≤ d ∧
      ∀ (i : Fin ((Fintype.card F - 1) / m)) (k : Fin m),
        cw i k = (pol cw).eval (γ ^ ((i : ℕ) * m + k)) := by
    intro cw hcw
    have h := rs_poly γ m d cw hcw
    simp only [pol, dif_pos h]
    exact Classical.choose_spec h
  have hinj : Set.InjOn pol (𝓛 : Set _) := by
    intro cw hcw cw' hcw' heq
    have h1 := (hpol cw (h𝓛 hcw)).2
    have h2 := (hpol cw' (h𝓛 hcw')).2
    funext i k
    rw [h1 i k, h2 i k, heq]
  rw [← Finset.card_image_of_injOn hinj]
  apply le_of_lt
  -- the root-counting step
  let Js : Finset (Fin s → ℕ) := (Finset.univ : Finset {x // x ∈ T s d D}).image (fun x => x.1.2)
  let cj : (Fin s → ℕ) → F[X] := fun j =>
    ∑ x ∈ (Finset.univ : Finset {x // x ∈ T s d D}).filter (fun x => x.1.2 = j),
      C (c x) * X ^ x.1.1
  have hJs : ∀ j ∈ Js, ∀ l, j l < Fintype.card F := by
    intro j hj l
    rw [Finset.mem_image] at hj
    obtain ⟨x, _, rfl⟩ := hj
    have hx := (mem_T hd1 x.1).mp x.2
    have h1 : x.1.2 l ≤ ∑ l, x.1.2 l :=
      Finset.single_le_sum (f := x.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : d * ∑ l, x.1.2 l < d * Fintype.card F :=
      lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hx) hDdq
    have h3 : ∑ l, x.1.2 l < Fintype.card F := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hcj : ∃ j ∈ Js, cj j ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hc0
    refine ⟨x₀.1.2, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => hx₀ ?_⟩
    have h2 := congrArg (fun p => Polynomial.coeff p x₀.1.1) h
    simp only [cj, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
    rw [Finset.sum_eq_single x₀] at h2
    · simpa using h2
    · intro y hy hne
      rw [Finset.mem_filter] at hy
      rw [if_neg]
      intro heq
      exact hne (Subtype.ext (Prod.ext heq.symm hy.2))
    · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
  apply root_count γ hγ s Js hJs cj hcj
  · intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨cw, hcw, rfl⟩ := hf
    have := (hpol cw (h𝓛 hcw)).1
    omega
  · intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨cw, hcw, rfl⟩ := hf
    obtain ⟨A, hA1, hA2⟩ := hagree cw hcw
    have hAt : D < A.card * (m - s + 1) * β := by
      rw [hDdef]
      have hceil : ⌈Xr⌉₊ ≤ A.card * (m - s + 1) * β := by
        rw [Nat.ceil_le]
        push_cast [Nat.cast_sub hs]
        have hms : (0 : ℝ) < (m : ℝ) - s + 1 := by
          have : (s : ℝ) ≤ m := by exact_mod_cast hs
          linarith
        have h3 : (1 + (s : ℝ) / β) * Y / ((m : ℝ) - s + 1) ≤ (A.card : ℝ) := by
          calc (1 + (s : ℝ) / β) * Y / ((m : ℝ) - s + 1)
              ≤ (1 - δ) * ((Fintype.card F - 1 : ℕ) : ℝ) / m := h₁
            _ = (1 - δ) * (((Fintype.card F - 1) / m : ℕ) : ℝ) := by rw [hNreal]; ring
            _ ≤ (A.card : ℝ) := hA1
        rw [div_le_iff₀ hms] at h3
        rw [hXdef]
        have h4 : ((β : ℝ) + s) * Y = β * ((1 + (s : ℝ) / β) * Y) := by
          field_simp
        rw [h4]
        calc (β : ℝ) * ((1 + (s : ℝ) / β) * Y) ≤ β * ((A.card : ℝ) * ((m : ℝ) - s + 1)) := by
              gcongr
          _ = (A.card : ℝ) * ((m : ℝ) - s + 1) * β := by ring
      omega
    have hR := agree_zero γ hγ m s β D d hs₁ hs hm S I0 hI0 (psi (T s d D) c) hQdeg hQmult
      (pol cw) (hpol cw (h𝓛 hcw)).1 cw (hpol cw (h𝓛 hcw)).2 A hA2 hAt
    rw [aeval_psi] at hR
    rw [← hR]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Js) (g := fun x => x.1.2)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro j _
    simp only [cj, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hx.2]

end FRSWork

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (γ : F)
    (hγ : orderOf γ = Fintype.card F - 1) (m d s α β : ℕ) (δ : ℝ)
    (hm : m ∣ Fintype.card F - 1) (hα : 0 < α) (hβ : 0 < β) (hs₁ : 1 ≤ s) (hs : s ≤ m)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h₁ : (1 + (s : ℝ) / β) *
        (((Fintype.card F - 1 : ℕ) : ℝ) * α * (d : ℝ) ^ s) ^ ((1 : ℝ) / ((s : ℝ) + 1)) /
          ((m : ℝ) - s + 1) ≤ (1 - δ) * ((Fintype.card F - 1 : ℕ) : ℝ) / m)
    (h₂ : ((β : ℝ) + s) * (((Fintype.card F - 1 : ℕ) : ℝ) * α / d) ^ ((1 : ℝ) / ((s : ℝ) + 1)) <
      (Fintype.card F : ℝ)) :
    TFNPRom.IsListRecoverable (TFNPRom.foldedRS γ m d) δ α (Fintype.card F ^ s) :=
  FRSWork.main_thm γ hγ m d s α β δ hm hα hβ hs₁ hs hδ₀ hδ₁ h₁ h₂
