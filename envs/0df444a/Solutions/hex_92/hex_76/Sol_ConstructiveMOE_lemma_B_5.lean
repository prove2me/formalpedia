-- Prove2me | solution 1 for ConstructiveMOE.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:40:32.356549+00:00
-- url     : https://prove2.me/submissions/b683c655-1d82-4bcf-8e95-6bf9ba1ee60b

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace ConstructiveMOE

noncomputable section

section GroupFacts

variable {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ]

private lemma lamG_mul (g h : Γ) : lamG g * lamG h = lamG (g * h) := by
  ext x y
  simp only [lamG, mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · by_cases hx : x = g * (h * y)
    · simp [hx, mul_assoc]
    · simp [hx, ← mul_assoc]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private lemma lamG_one : lamG (1 : Γ) = 1 := by
  ext x y
  simp [lamG, one_apply]

private def lamHom : Γ →* Matrix Γ Γ ℂ where
  toFun := lamG
  map_one' := lamG_one
  map_mul' g h := (lamG_mul g h).symm

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

end GroupFacts

section Words

variable (k γ ℓ m : ℕ) [NeZero k]

/-- The per-copy group element `a_{j,α}^{ξ}` placed in coordinate `α`. -/
private def gP (p : Fin k × Fin γ × Bool) : Fin γ → SLmod k m :=
  Pi.mulSingle p.2.1 (aMod k m p.1 ^ sgn p.2.2)

/-- The group element `w_s ∈ G` of a tuple. -/
private def wT (s : Tup k γ ℓ) : GB k γ ℓ m := fun β => gP k γ m (s β)

private lemma list_prod_ofFn_single {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M) (j : Fin n), (∀ i, i ≠ j → f i = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero =>
      have : (List.ofFn fun i : Fin n => f i.succ).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact h i.succ (Fin.succ_ne_zero i)
      rw [this, mul_one]
    | succ j' =>
      rw [h 0 (Fin.succ_ne_zero j').symm, one_mul]
      exact list_prod_ofFn_single (fun i => f i.succ) j' (fun i hi => h i.succ (by
        intro he; exact hi (Fin.succ_injective _ he)))

private lemma wT_spec (s : Tup k γ ℓ) :
    (List.ofFn fun β : Fin ℓ => aB (m := m) (s β).1 (s β).2.1 β ^ sgn (s β).2.2).prod =
      wT k γ ℓ m s := by
  funext β'
  rw [Pi.list_prod_apply, List.map_ofFn]
  rw [list_prod_ofFn_single _ β' (fun i hi => by
    simp only [Function.comp, aB]
    rw [← Pi.mulSingle_zpow, Pi.mulSingle_eq_of_ne' hi])]
  simp only [Function.comp, aB, wT, gP]
  rw [← Pi.mulSingle_zpow, Pi.mulSingle_eq_same, ← Pi.mulSingle_zpow]

private lemma Wtup_eq (s : Tup k γ ℓ) : Wtup k γ ℓ m s = lamG (wT k γ ℓ m s) := by
  unfold Wtup
  rw [← wT_spec]
  have := map_list_prod (lamHom (Γ := GB k γ ℓ m))
    (List.ofFn fun β : Fin ℓ => aB (m := m) (s β).1 (s β).2.1 β ^ sgn (s β).2.2)
  rw [List.map_ofFn] at this
  exact this.symm

/-- `h(s, s') = w_{s'} w_s⁻¹`. -/
private def hT (i : Tup k γ ℓ × Tup k γ ℓ) : GB k γ ℓ m := wT k γ ℓ m i.2 * (wT k γ ℓ m i.1)⁻¹

private lemma trace_mul_single {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (a b : n) : (A * Matrix.single a b 1 * B).trace = (B * A) b a := by
  rw [Matrix.trace_mul_cycle]
  set Cm := B * A with hC
  rw [Matrix.trace]
  simp only [diag_apply]
  have h1 : ∀ x, (Cm * (Matrix.single a b (1 : ℂ) : Matrix n n ℂ)) x x =
      if b = x then Cm x a else 0 := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hb : b = x <;> simp [Matrix.single_apply, hb]
    · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_ite_eq]
  simp

private lemma Psi0_single (a b : GB k γ ℓ m) (s t : Tup k γ ℓ) :
    Psi0 k γ ℓ m (Matrix.single a b 1) s t =
      (Fintype.card (Tup k γ ℓ) : ℂ)⁻¹ *
        (if b = (wT k γ ℓ m t)⁻¹ * wT k γ ℓ m s * a then 1 else 0) := by
  simp only [Psi0, Matrix.of_apply]
  rw [trace_mul_single, Wtup_eq, Wtup_eq, lamG_conjTranspose, lamG_mul, lamG_apply]

private lemma rho12_apply (a c b e : GB k γ ℓ m) :
    rho12 k γ ℓ m (a, c) (b, e) =
      if a = c ∧ b = e then ((Fintype.card (GB k γ ℓ m) : ℂ))⁻¹ else 0 := by
  unfold rho12 pureState bellVec
  rw [vecMulVec_apply, Pi.star_apply]
  set Dr : ℝ := (Fintype.card (GB k γ ℓ m) : ℝ) with hDr
  have hD : (0 : ℝ) < Dr := by rw [hDr]; exact_mod_cast Fintype.card_pos
  dsimp only
  by_cases h1 : a = c
  · by_cases h2 : b = e
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, hDr]
      push_cast; rfl
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(a = c ∧ b = e) from fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_neg (show ¬(a = c ∧ b = e) from fun h => h1 h.1)]; simp

private lemma Z0_apply (hγ : 1 ≤ γ) (i j : Tup k γ ℓ × Tup k γ ℓ) :
    Z0 k γ ℓ m i j =
      if hT k γ ℓ m i = hT k γ ℓ m j then ((Fintype.card (Tup k γ ℓ) : ℂ) ^ 2)⁻¹ else 0 := by
  set D : ℂ := (Fintype.card (GB k γ ℓ m) : ℂ) with hD
  set Nn : ℂ := (Fintype.card (Tup k γ ℓ) : ℂ) with hN
  have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast Fintype.card_ne_zero
  haveI : Nonempty (Tup k γ ℓ) := ⟨fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true)⟩
  have hN0 : Nn ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  unfold Z0 tensorMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, rho12_apply]
  rw [← hD]
  -- collapse c = a and e = b
  have step : ∀ a b : GB k γ ℓ m, ∑ c, ∑ e, (if a = c ∧ b = e then D⁻¹ else 0) *
      (Psi0 k γ ℓ m (Matrix.single a b 1) i.1 j.1 * Psi0 k γ ℓ m (Matrix.single c e 1) i.2 j.2) =
      D⁻¹ * (Psi0 k γ ℓ m (Matrix.single a b 1) i.1 j.1 *
        Psi0 k γ ℓ m (Matrix.single a b 1) i.2 j.2) := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero (fun e _ => ?_); simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step, Psi0_single]
  -- now: Σ_a Σ_b D⁻¹ * ((N⁻¹ [b = u a]) * (N⁻¹ [b = u' a]))
  set u := (wT k γ ℓ m j.1)⁻¹ * wT k γ ℓ m i.1 with hu
  set u' := (wT k γ ℓ m j.2)⁻¹ * wT k γ ℓ m i.2 with hu'
  have step2 : ∀ a : GB k γ ℓ m, ∑ b, D⁻¹ * (Nn⁻¹ * (if b = u * a then 1 else 0) *
      (Nn⁻¹ * (if b = u' * a then 1 else 0))) =
      if u * a = u' * a then D⁻¹ * (Nn ^ 2)⁻¹ else 0 := by
    intro a
    rw [Finset.sum_eq_single (u * a)]
    · by_cases h : u * a = u' * a
      · rw [if_pos h, if_pos rfl, if_pos h]; field_simp
      · rw [if_neg h, if_neg h]; simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [← hN]
  simp_rw [step2]
  have hiff : (u = u') ↔ hT k γ ℓ m i = hT k γ ℓ m j := by
    simp only [hu, hu', hT]
    constructor
    · intro h
      calc wT k γ ℓ m i.2 * (wT k γ ℓ m i.1)⁻¹
          = wT k γ ℓ m j.2 * ((wT k γ ℓ m j.2)⁻¹ * wT k γ ℓ m i.2) * (wT k γ ℓ m i.1)⁻¹ := by
            group
        _ = wT k γ ℓ m j.2 * ((wT k γ ℓ m j.1)⁻¹ * wT k γ ℓ m i.1) * (wT k γ ℓ m i.1)⁻¹ := by
            rw [h]
        _ = wT k γ ℓ m j.2 * (wT k γ ℓ m j.1)⁻¹ := by group
    · intro h
      calc (wT k γ ℓ m j.1)⁻¹ * wT k γ ℓ m i.1
          = (wT k γ ℓ m j.2)⁻¹ * (wT k γ ℓ m j.2 * (wT k γ ℓ m j.1)⁻¹) * wT k γ ℓ m i.1 := by
            group
        _ = (wT k γ ℓ m j.2)⁻¹ * (wT k γ ℓ m i.2 * (wT k γ ℓ m i.1)⁻¹) * wT k γ ℓ m i.1 := by
            rw [h]
        _ = (wT k γ ℓ m j.2)⁻¹ * wT k γ ℓ m i.2 := by group
  by_cases h : hT k γ ℓ m i = hT k γ ℓ m j
  · rw [if_pos h]
    have huu : u = u' := hiff.mpr h
    rw [Finset.sum_congr rfl (fun a _ => if_pos (by rw [huu]))]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hD]
    field_simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg (fun h' => h (hiff.mp (mul_right_cancel h')))]

/-- Fiber sizes of `h`. -/
private def nF (g : GB k γ ℓ m) : ℕ :=
  (Finset.univ.filter (fun i : Tup k γ ℓ × Tup k γ ℓ => hT k γ ℓ m i = g)).card

private def Vmat : Matrix (Tup k γ ℓ × Tup k γ ℓ) (GB k γ ℓ m) ℂ :=
  fun i g => if hT k γ ℓ m i = g then ((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹ else 0

private lemma Z0_eq_VVt (hγ : 1 ≤ γ) : Z0 k γ ℓ m = Vmat k γ ℓ m * (Vmat k γ ℓ m)ᵀ := by
  ext i j
  rw [Z0_apply k γ ℓ m hγ, mul_apply]
  simp only [Vmat, transpose_apply]
  rw [Finset.sum_eq_single (hT k γ ℓ m i)]
  · by_cases h : hT k γ ℓ m i = hT k γ ℓ m j
    · rw [if_pos h, if_pos rfl, if_pos h.symm]; ring
    · rw [if_neg h, if_pos rfl, if_neg (Ne.symm h), mul_zero]
  · intro g _ hg; rw [if_neg (Ne.symm hg), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma VtV_eq : (Vmat k γ ℓ m)ᵀ * Vmat k γ ℓ m =
    diagonal (fun g => ((nF k γ ℓ m g : ℂ)) * (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2) := by
  ext g g'
  rw [mul_apply, diagonal_apply]
  simp only [Vmat, transpose_apply]
  by_cases hg : g = g'
  · subst hg
    rw [if_pos rfl]
    rw [Finset.sum_congr rfl (g := fun i => if hT k γ ℓ m i = g then
      ((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹ * ((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹ else 0)
      (fun i _ => by split_ifs <;> simp)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [nF]
    ring
  · rw [if_neg hg]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases h1 : hT k γ ℓ m i = g
    · rw [if_pos h1, if_neg (fun h2 => hg (h1.symm.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma roots_eq (hγ : 1 ≤ γ) :
    Fintype.card (GB k γ ℓ m) • ({0} : Multiset ℂ) + (Z0 k γ ℓ m).charpoly.roots =
      Fintype.card (Tup k γ ℓ × Tup k γ ℓ) • ({0} : Multiset ℂ) +
        (Finset.univ : Finset (GB k γ ℓ m)).val.map
          (fun g => ((nF k γ ℓ m g : ℂ)) * (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2) := by
  have h := charpoly_mul_comm' (Vmat k γ ℓ m) (Vmat k γ ℓ m)ᵀ
  rw [← Z0_eq_VVt k γ ℓ m hγ, VtV_eq, charpoly_diagonal] at h
  have h1 := congrArg Polynomial.roots h
  have hne1 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card (GB k γ ℓ m) *
      (Z0 k γ ℓ m).charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
  have hne2 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card (Tup k γ ℓ × Tup k γ ℓ) *
      ∏ g, (Polynomial.X - Polynomial.C (((nF k γ ℓ m g : ℂ)) *
        (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2)) ≠ 0 := by
    rw [← h]; exact hne1
  rw [Polynomial.roots_mul hne1, Polynomial.roots_mul hne2, Polynomial.roots_X_pow,
    Polynomial.roots_X_pow, Finset.prod_eq_multiset_prod] at h1
  rw [show (Finset.univ : Finset (GB k γ ℓ m)).val.map (fun g => Polynomial.X - Polynomial.C
      (((nF k γ ℓ m g : ℂ)) * (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2)) =
      ((Finset.univ : Finset (GB k γ ℓ m)).val.map (fun g => ((nF k γ ℓ m g : ℂ)) *
        (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2)).map (fun a => Polynomial.X - Polynomial.C a) by
      rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C] at h1
  exact h1

private lemma spec_pos (hγ : 1 ≤ γ) :
    (spec (Z0 k γ ℓ m)).filter (fun x => 0 < x) =
      ((Finset.univ : Finset (GB k γ ℓ m)).val.map
        (fun g => (nF k γ ℓ m g : ℝ) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2)).filter
          (fun x => 0 < x) := by
  have h := congrArg (fun s => (s.map Complex.re).filter (fun x : ℝ => 0 < x)) (roots_eq k γ ℓ m hγ)
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Complex.zero_re,
    Multiset.filter_add, Multiset.filter_nsmul, Multiset.map_map, Function.comp] at h
  simp only [Multiset.filter_singleton, lt_irrefl, if_false, Multiset.empty_eq_zero, nsmul_zero,
    zero_add] at h
  unfold spec
  rw [h]
  congr 1
  refine Multiset.map_congr rfl (fun g _ => ?_)
  rw [show ((nF k γ ℓ m g : ℂ)) * (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2 =
    ((((nF k γ ℓ m g : ℝ)) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

private lemma spec_negMulLog (hγ : 1 ≤ γ) :
    ((spec (Z0 k γ ℓ m)).map Real.negMulLog).sum =
      ∑ g, Real.negMulLog ((nF k γ ℓ m g : ℝ) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2) := by
  have h := congrArg (fun s => ((s.map Complex.re).map Real.negMulLog).sum) (roots_eq k γ ℓ m hγ)
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Complex.zero_re,
    Real.negMulLog_zero, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton,
    smul_zero, zero_add, Multiset.map_map, Function.comp] at h
  unfold spec
  rw [Multiset.map_map]
  simp only [Function.comp_def]
  rw [h, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl (fun g _ => ?_)
  rw [show ((nF k γ ℓ m g : ℂ)) * (((Fintype.card (Tup k γ ℓ) : ℂ))⁻¹) ^ 2 =
    ((((nF k γ ℓ m g : ℝ)) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

end Words

section PerCopy

variable (k γ : ℕ)

/-- The class size of a pair of one-copy symbols. -/
private def csz (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) : ℕ :=
  if x.1 = x.2 then 2 * γ * k else if x.1.2.1 ≠ x.2.2.1 then 2 else 1

private lemma card_sameα (α : Fin γ) :
    (Finset.univ.filter (fun p : Fin k × Fin γ × Bool => p.2.1 = α)).card = 2 * k := by
  have : Finset.univ.filter (fun p : Fin k × Fin γ × Bool => p.2.1 = α) =
      (Finset.univ : Finset (Fin k)) ×ˢ (({α} : Finset (Fin γ)) ×ˢ (Finset.univ : Finset Bool)) := by
    ext ⟨j, a, b⟩; cases b <;> simp
  rw [this, Finset.card_product, Finset.card_product]
  simp
  ring

/-- The per-symbol sum of `f (csz)`. -/
private lemma sum_csz_row (f : ℕ → ℝ) (p : Fin k × Fin γ × Bool) :
    ∑ p' : Fin k × Fin γ × Bool, f (csz k γ (p, p')) =
      f (2 * γ * k) + ((2 * k : ℝ) - 1) * f 1 + ((2 * γ * k : ℝ) - 2 * k) * f 2 := by
  have hsplit : ∀ p' : Fin k × Fin γ × Bool, f (csz k γ (p, p')) =
      (if p' = p then f (2 * γ * k) else 0) +
      (if p'.2.1 = p.2.1 ∧ p' ≠ p then f 1 else 0) + (if p'.2.1 ≠ p.2.1 then f 2 else 0) := by
    intro p'
    unfold csz
    by_cases h1 : p' = p
    · subst h1; simp
    · by_cases h2 : p'.2.1 = p.2.1
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p,
    if_pos (Finset.mem_univ _), Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have hA : (Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1 ∧ p' ≠ p)).card =
      2 * k - 1 := by
    have : Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1 ∧ p' ≠ p) =
        (Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1)).erase p := by
      ext q; simp [and_comm]
    rw [this, Finset.card_erase_of_mem (by simp), card_sameα]
  have hB : (Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 ≠ p.2.1)).card =
      2 * γ * k - 2 * k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1)
    rw [card_sameα, Finset.card_univ] at h
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    have h' : (Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 ≠ p.2.1)).card =
        k * (γ * 2) - 2 * k := by simp only [ne_eq]; omega
    rw [h']
    ring_nf
  have hk1 : 1 ≤ 2 * k := by
    have := card_sameα k γ p.2.1
    have hp : p ∈ Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1) := by simp
    have := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hk2 : 2 * k ≤ 2 * γ * k := by
    have := card_sameα k γ p.2.1
    have h3 := Finset.card_le_univ (Finset.univ.filter (fun p' : Fin k × Fin γ × Bool => p'.2.1 = p.2.1))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3
    nlinarith
  rw [hA, hB, Nat.cast_sub hk1, Nat.cast_sub hk2]
  push_cast
  ring

private lemma card_P : Fintype.card (Fin k × Fin γ × Bool) = 2 * γ * k := by
  simp [Fintype.card_prod]; ring

private lemma sum_csz (f : ℕ → ℝ) :
    ∑ x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool), f (csz k γ x) =
      (2 * γ * k : ℝ) * (f (2 * γ * k) + ((2 * k : ℝ) - 1) * f 1 +
        ((2 * γ * k : ℝ) - 2 * k) * f 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_csz_row]
  rw [Finset.sum_const, Finset.card_univ, card_P, nsmul_eq_mul]
  push_cast; ring

private def flipP (p : Fin k × Fin γ × Bool) : Fin k × Fin γ × Bool := (p.1, p.2.1, !p.2.2)

/-- The class of a pair. -/
private def cls (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) :
    Finset ((Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) :=
  if x.1 = x.2 then Finset.univ.image (fun p => (p, p))
  else if x.1.2.1 ≠ x.2.2.1 then {x, (flipP k γ x.2, flipP k γ x.1)} else {x}

private lemma card_cls (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) :
    (cls k γ x).card = csz k γ x := by
  unfold cls csz
  by_cases h1 : x.1 = x.2
  · rw [if_pos h1, if_pos h1, Finset.card_image_of_injective _ (fun a b h => by
      simpa using congrArg Prod.fst h), Finset.card_univ, card_P]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x.1.2.1 ≠ x.2.2.1
    · rw [if_pos h2, if_pos h2, Finset.card_pair]
      intro h
      have := congrArg (fun y => y.1.2.1) h
      simp [flipP] at this
      exact h2 this
    · rw [if_neg h2, if_neg h2, Finset.card_singleton]

private lemma mem_cls_self (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) :
    x ∈ cls k γ x := by
  unfold cls
  by_cases h1 : x.1 = x.2
  · rw [if_pos h1]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨x.1, Prod.ext rfl h1⟩
  · rw [if_neg h1]
    by_cases h2 : x.1.2.1 ≠ x.2.2.1
    · rw [if_pos h2]; simp
    · rw [if_neg h2]; simp

variable (m : ℕ) [NeZero k]

private def phiP (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) : Fin γ → SLmod k m :=
  gP k γ m x.2 * (gP k γ m x.1)⁻¹

private lemma gP_flip (p : Fin k × Fin γ × Bool) : gP k γ m (flipP k γ p) = (gP k γ m p)⁻¹ := by
  unfold gP flipP
  simp only
  rw [← Pi.mulSingle_inv]
  congr 1
  cases p.2.2 <;> simp [sgn]

private lemma phiP_cls (x y : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool))
    (hy : y ∈ cls k γ x) : phiP k γ m y = phiP k γ m x := by
  unfold cls at hy
  by_cases h1 : x.1 = x.2
  · rw [if_pos h1] at hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨p, rfl⟩ := hy
    simp [phiP, h1]
  · rw [if_neg h1] at hy
    by_cases h2 : x.1.2.1 ≠ x.2.2.1
    · rw [if_pos h2] at hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]
      · rw [Finset.mem_singleton.mp h]
        simp only [phiP, gP_flip, inv_inv]
        have hc : Commute (gP k γ m x.2) (gP k γ m x.1)⁻¹ := by
          unfold gP
          rw [← Pi.mulSingle_inv]
          exact Pi.mulSingle_commute (fun h => h2 h.symm) _ _
        exact hc.eq.symm
    · rw [if_neg h2] at hy
      rw [Finset.mem_singleton.mp hy]

end PerCopy

section ClassTuples

variable (k γ ℓ m : ℕ) [NeZero k]

private def eT (f : Fin ℓ → (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) :
    Tup k γ ℓ × Tup k γ ℓ := (fun β => (f β).1, fun β => (f β).2)

private lemma eT_inj : Function.Injective (eT k γ ℓ) := by
  intro f g h
  funext β
  have h1 := congrFun (congrArg Prod.fst h) β
  have h2 := congrFun (congrArg Prod.snd h) β
  exact Prod.ext h1 h2

private def CT (i : Tup k γ ℓ × Tup k γ ℓ) : Finset (Tup k γ ℓ × Tup k γ ℓ) :=
  (Fintype.piFinset (fun β => cls k γ (i.1 β, i.2 β))).map ⟨eT k γ ℓ, eT_inj k γ ℓ⟩

private lemma card_CT (i : Tup k γ ℓ × Tup k γ ℓ) :
    (CT k γ ℓ i).card = ∏ β, csz k γ (i.1 β, i.2 β) := by
  unfold CT
  rw [Finset.card_map, Fintype.card_piFinset]
  simp_rw [card_cls]

private lemma hT_apply (i : Tup k γ ℓ × Tup k γ ℓ) (β : Fin ℓ) :
    hT k γ ℓ m i β = phiP k γ m (i.1 β, i.2 β) := by
  simp only [hT, Pi.mul_apply, Pi.inv_apply, wT, phiP]

private lemma CT_sub (i : Tup k γ ℓ × Tup k γ ℓ) :
    CT k γ ℓ i ⊆ Finset.univ.filter (fun j => hT k γ ℓ m j = hT k γ ℓ m i) := by
  intro j hj
  unfold CT at hj
  rw [Finset.mem_map] at hj
  obtain ⟨f, hf, rfl⟩ := hj
  rw [Fintype.mem_piFinset] at hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  funext β
  rw [hT_apply, hT_apply]
  exact phiP_cls k γ m _ _ (hf β)

private lemma prod_csz_le (i : Tup k γ ℓ × Tup k γ ℓ) :
    ∏ β, csz k γ (i.1 β, i.2 β) ≤ nF k γ ℓ m (hT k γ ℓ m i) := by
  rw [← card_CT]
  exact Finset.card_le_card (CT_sub k γ ℓ m i)

private lemma eT_bij : Function.Bijective (eT k γ ℓ) := by
  refine ⟨eT_inj k γ ℓ, fun i => ⟨fun β => (i.1 β, i.2 β), ?_⟩⟩
  rfl

private lemma sum_prod_T (F : Fin ℓ → (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool) → ℝ) :
    ∑ i : Tup k γ ℓ × Tup k γ ℓ, ∏ β, F β (i.1 β, i.2 β) = ∏ β, ∑ x, F β x := by
  rw [Fintype.prod_sum]
  symm
  exact Fintype.sum_bijective (eT k γ ℓ) (eT_bij k γ ℓ) _ _ (fun f => rfl)

private lemma card_T : Fintype.card (Tup k γ ℓ) = (2 * γ * k) ^ ℓ := by
  show Fintype.card (Fin ℓ → Fin k × Fin γ × Bool) = _
  rw [Fintype.card_fun, card_P, Fintype.card_fin]

end ClassTuples

section B1Side

variable (k γ : ℕ) [NeZero k]

private lemma Kpar_eq : (Kpar k γ : ℝ) = 2 * γ * k := by unfold Kpar; push_cast; ring

private lemma card_a (hγ : 1 ≤ γ) : (((γ - 1) * Kpar k γ ^ 2 / (2 * γ) : ℕ) : ℝ) =
    (2 * γ * k : ℝ) * ((2 * γ * k : ℝ) - 2 * k) / 2 := by
  have h : (γ - 1) * Kpar k γ ^ 2 / (2 * γ) = (γ - 1) * (2 * γ * k * k) := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    unfold Kpar; ring
  rw [h]
  push_cast [Nat.cast_sub hγ]
  ring

private lemma card_b (hγ : 1 ≤ γ) : ((Kpar k γ ^ 2 / γ - Kpar k γ : ℕ) : ℝ) =
    (2 * γ * k : ℝ) * ((2 * k : ℝ) - 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have h : Kpar k γ ^ 2 / γ = 4 * γ * k * k := by
    apply Nat.div_eq_of_eq_mul_left (by omega)
    unfold Kpar; ring
  rw [h]
  have hle : Kpar k γ ≤ 4 * γ * k * k := by
    unfold Kpar
    calc 2 * γ * k = 2 * γ * k * 1 := by ring
      _ ≤ 2 * γ * k * (2 * k) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * γ * k * k := by ring
  rw [Nat.cast_sub hle, Kpar_eq]
  push_cast
  ring

private lemma sum_b1 (hγ : 1 ≤ γ) (f : ℝ → ℝ) :
    ∑ i : B1Index k γ, f (b1 k γ i) =
      f (1 / (2 * γ * k)) + (2 * γ * k : ℝ) * ((2 * γ * k : ℝ) - 2 * k) / 2 * f (2 / (2 * γ * k) ^ 2) +
        (2 * γ * k : ℝ) * ((2 * k : ℝ) - 1) * f (1 / (2 * γ * k) ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [b1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Kpar_eq]
  rw [card_a k γ hγ, card_b k γ hγ]
  push_cast
  ring

end B1Side

section Analytic

variable (k γ ℓ m : ℕ) [NeZero k]

/-- The weight `Q(i) = ∏_β csz(i_β)/K²`. -/
private def Qw (i : Tup k γ ℓ × Tup k γ ℓ) : ℝ :=
  ∏ β, ((csz k γ (i.1 β, i.2 β) : ℝ) / (2 * γ * k : ℝ) ^ 2)

private lemma csz_pos (x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool)) (hγ : 1 ≤ γ) :
    (1 : ℝ) ≤ csz k γ x := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  unfold csz
  split_ifs
  · push_cast
    have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · norm_num
  · norm_num

private lemma K_pos (hγ : 1 ≤ γ) : (0 : ℝ) < 2 * γ * k := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  positivity

private lemma N_eq : ((Fintype.card (Tup k γ ℓ) : ℝ)) = (2 * γ * k : ℝ) ^ ℓ := by
  rw [card_T]; push_cast; ring

private lemma Qw_pos (hγ : 1 ≤ γ) (i : Tup k γ ℓ × Tup k γ ℓ) : 0 < Qw k γ ℓ i := by
  unfold Qw
  refine Finset.prod_pos (fun β _ => ?_)
  have := csz_pos k γ (i.1 β, i.2 β) hγ
  have := K_pos k γ hγ
  positivity

private lemma Qw_le (hγ : 1 ≤ γ) (i : Tup k γ ℓ × Tup k γ ℓ) :
    Qw k γ ℓ i ≤ (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 := by
  have hK := K_pos k γ hγ
  unfold Qw
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, N_eq,
    ← pow_mul, mul_comm 2 ℓ, pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := prod_csz_le k γ ℓ m i
  exact_mod_cast this

/-- Sum over pairs, grouped by fibers of `h`. -/
private lemma sum_fiber (G : GB k γ ℓ m → ℝ) :
    ∑ i : Tup k γ ℓ × Tup k γ ℓ, G (hT k γ ℓ m i) = ∑ g, (nF k γ ℓ m g : ℝ) * G g := by
  rw [← Finset.sum_fiberwise' Finset.univ (hT k γ ℓ m) G]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_prod_const (F : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool) → ℝ) :
    ∑ i : Tup k γ ℓ × Tup k γ ℓ, ∏ β, F (i.1 β, i.2 β) = (∑ x, F x) ^ ℓ := by
  rw [sum_prod_T k γ ℓ (fun _ => F), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma perCopy_R (hγ : 1 ≤ γ) (r : ℝ) :
    ∑ x, (1 / (2 * γ * k : ℝ) ^ 2) * ((csz k γ x : ℝ) / (2 * γ * k : ℝ) ^ 2) ^ (r - 1) =
      ∑ i : B1Index k γ, (b1 k γ i) ^ r := by
  have hK := K_pos k γ hγ
  set K : ℝ := 2 * γ * k with hKdef
  rw [sum_csz k γ (fun c => (1 / K ^ 2) * ((c : ℝ) / K ^ 2) ^ (r - 1)),
    sum_b1 k γ hγ (fun t => t ^ r)]
  beta_reduce
  have e1 : (((2 * γ * k : ℕ) : ℝ)) / K ^ 2 = 1 / K := by rw [hKdef]; push_cast; field_simp
  have e2 : ((1 : ℕ) : ℝ) / K ^ 2 = 1 / K ^ 2 := by push_cast; ring
  have e3 : ((2 : ℕ) : ℝ) / K ^ 2 = 2 / K ^ 2 := by push_cast; ring
  rw [e1, e2, e3, Real.rpow_sub_one (by positivity), Real.rpow_sub_one (by positivity),
    Real.rpow_sub_one (by positivity)]
  rw [← hKdef]
  field_simp
  ring

private lemma perCopy_rank (hγ : 1 ≤ γ) :
    ∑ x, (1 / (csz k γ x : ℝ)) = Q1 k γ := by
  have hK := K_pos k γ hγ
  rw [sum_csz k γ (fun c => 1 / (c : ℝ))]
  unfold Q1
  rw [Kpar_eq]
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  push_cast
  field_simp
  ring

private lemma perCopy_V (hγ : 1 ≤ γ) :
    ∑ x, (1 / (2 * γ * k : ℝ) ^ 2) * (- Real.log ((csz k γ x : ℝ) / (2 * γ * k : ℝ) ^ 2)) =
      ∑ i : B1Index k γ, Real.negMulLog (b1 k γ i) := by
  have hK := K_pos k γ hγ
  set K : ℝ := 2 * γ * k with hKdef
  rw [sum_csz k γ (fun c => (1 / K ^ 2) * (- Real.log ((c : ℝ) / K ^ 2))),
    sum_b1 k γ hγ Real.negMulLog]
  simp only [Real.negMulLog]
  have e1 : (((2 * γ * k : ℕ) : ℝ)) / K ^ 2 = 1 / K := by rw [hKdef]; push_cast; field_simp
  have e2 : ((1 : ℕ) : ℝ) / K ^ 2 = 1 / K ^ 2 := by push_cast; ring
  have e3 : ((2 : ℕ) : ℝ) / K ^ 2 = 2 / K ^ 2 := by push_cast; ring
  rw [e1, e2, e3, ← hKdef]
  field_simp
  ring

private lemma invN2_eq :
    1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 = ∏ _β : Fin ℓ, (1 / (2 * γ * k : ℝ) ^ 2) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, N_eq, _root_.one_div_pow,
    ← pow_mul, ← pow_mul, mul_comm ℓ 2]

private lemma sumQ_R (hγ : 1 ≤ γ) (r : ℝ) :
    ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * (Qw k γ ℓ i) ^ (r - 1) =
      (∑ i : B1Index k γ, (b1 k γ i) ^ r) ^ ℓ := by
  have hK := K_pos k γ hγ
  have h : ∀ i : Tup k γ ℓ × Tup k γ ℓ, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
      (Qw k γ ℓ i) ^ (r - 1) = ∏ β, ((1 / (2 * γ * k : ℝ) ^ 2) *
        ((csz k γ (i.1 β, i.2 β) : ℝ) / (2 * γ * k : ℝ) ^ 2) ^ (r - 1)) := by
    intro i
    rw [invN2_eq, Qw, ← Real.finsetProd_rpow _ _ (fun β _ => by positivity), ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [sum_prod_const k γ ℓ (fun x => (1 / (2 * γ * k : ℝ) ^ 2) *
    ((csz k γ x : ℝ) / (2 * γ * k : ℝ) ^ 2) ^ (r - 1)), perCopy_R k γ hγ]

private lemma sumQ_rank (hγ : 1 ≤ γ) :
    ∑ i, 1 / (((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i) = (Q1 k γ) ^ ℓ := by
  have hK := K_pos k γ hγ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have h : ∀ i : Tup k γ ℓ × Tup k γ ℓ, 1 / (((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i) =
      ∏ β, (1 / (csz k γ (i.1 β, i.2 β) : ℝ)) := by
    intro i
    have hNQ : ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i =
        ∏ β, (csz k γ (i.1 β, i.2 β) : ℝ) := by
      rw [Qw, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, N_eq,
        ← pow_mul, ← pow_mul, mul_comm ℓ 2]
      field_simp
    rw [hNQ, Finset.prod_div_distrib, Finset.prod_const_one]
  simp_rw [h]
  rw [sum_prod_const k γ ℓ (fun x => 1 / (csz k γ x : ℝ)), perCopy_rank k γ hγ]

private lemma sumQ_V (hγ : 1 ≤ γ) :
    ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * (- Real.log (Qw k γ ℓ i)) =
      ℓ * ∑ i : B1Index k γ, Real.negMulLog (b1 k γ i) := by
  have hK := K_pos k γ hγ
  set h : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool) → ℝ :=
    fun x => - Real.log ((csz k γ x : ℝ) / (2 * γ * k : ℝ) ^ 2) with hh
  have hlog : ∀ i : Tup k γ ℓ × Tup k γ ℓ, - Real.log (Qw k γ ℓ i) = ∑ β, h (i.1 β, i.2 β) := by
    intro i
    rw [Qw, Real.log_prod (fun β _ => by
      have := csz_pos k γ (i.1 β, i.2 β) hγ
      positivity), ← Finset.sum_neg_distrib]
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hone : ∑ _x : (Fin k × Fin γ × Bool) × (Fin k × Fin γ × Bool), 1 / (2 * γ * k : ℝ) ^ 2 = 1 := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    have hγ0 : (γ : ℝ) ≠ 0 := by have : (1:ℝ) ≤ γ := by exact_mod_cast hγ
                                 linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_P, nsmul_eq_mul]
    push_cast; field_simp
  have hβ : ∀ β : Fin ℓ, ∑ i : Tup k γ ℓ × Tup k γ ℓ,
      1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * h (i.1 β, i.2 β) =
      ∑ x, (1 / (2 * γ * k : ℝ) ^ 2) * h x := by
    intro β
    have e : ∀ i : Tup k γ ℓ × Tup k γ ℓ, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * h (i.1 β, i.2 β) =
        ∏ β', ((1 / (2 * γ * k : ℝ) ^ 2) * (if β' = β then h (i.1 β', i.2 β') else 1)) := by
      intro i
      rw [Finset.prod_mul_distrib, ← invN2_eq, Finset.prod_ite_eq' Finset.univ β]
      simp
    simp_rw [e]
    rw [sum_prod_T k γ ℓ (fun β' x => (1 / (2 * γ * k : ℝ) ^ 2) * (if β' = β then h x else 1))]
    have e2 : ∀ β' : Fin ℓ, ∑ x, (1 / (2 * γ * k : ℝ) ^ 2) * (if β' = β then h x else 1) =
        if β' = β then ∑ x, (1 / (2 * γ * k : ℝ) ^ 2) * h x else 1 := by
      intro β'
      by_cases hb : β' = β
      · simp [hb]
      · simp only [hb, if_false, mul_one]; exact hone
    simp_rw [e2]
    rw [Finset.prod_ite_eq' Finset.univ β]
    simp
  simp_rw [hβ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, perCopy_V k γ hγ,
    Finset.mul_sum]

private lemma N_pos (hγ : 1 ≤ γ) : (0 : ℝ) < (Fintype.card (Tup k γ ℓ) : ℝ) := by
  rw [N_eq]; have := K_pos k γ hγ; positivity

private lemma nF_hT_pos (i : Tup k γ ℓ × Tup k γ ℓ) : 0 < nF k γ ℓ m (hT k γ ℓ m i) := by
  unfold nF
  exact Finset.card_pos.mpr ⟨i, by simp⟩

private lemma SZ_R (hγ : 1 ≤ γ) (r : ℝ) :
    ∑ g, (if 0 < nF k γ ℓ m g then ((nF k γ ℓ m g : ℝ) *
        (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2) ^ r else 0) =
      ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
        ((nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2) ^ (r - 1) := by
  have hN := N_pos k γ ℓ hγ
  rw [sum_fiber k γ ℓ m (fun g => 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
    ((nF k γ ℓ m g : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2) ^ (r - 1))]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases h : 0 < nF k γ ℓ m g
  · rw [if_pos h]
    have hx : (0 : ℝ) < (nF k γ ℓ m g : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 := by
      have : (0 : ℝ) < nF k γ ℓ m g := by exact_mod_cast h
      positivity
    rw [Real.rpow_sub_one hx.ne', show (nF k γ ℓ m g : ℝ) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2 =
      (nF k γ ℓ m g : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 by ring]
    field_simp
  · rw [if_neg h]
    have : nF k γ ℓ m g = 0 := by omega
    rw [this]; simp

private lemma SZ_V :
    ∑ g, Real.negMulLog ((nF k γ ℓ m g : ℝ) * (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2) =
      ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
        (- Real.log ((nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2)) := by
  rw [sum_fiber k γ ℓ m (fun g => 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
    (- Real.log ((nF k γ ℓ m g : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2)))]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Real.negMulLog]
  ring_nf

private lemma SZ_rank :
    ((Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).card : ℝ) =
      ∑ i, 1 / (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) := by
  rw [sum_fiber k γ ℓ m (fun g => 1 / (nF k γ ℓ m g : ℝ)), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases h : 0 < nF k γ ℓ m g
  · rw [if_pos h]
    have : (0 : ℝ) < nF k γ ℓ m g := by exact_mod_cast h
    field_simp
  · rw [if_neg h]
    have : nF k γ ℓ m g = 0 := by omega
    rw [this]; simp

private lemma rank_Z0_le (hγ : 1 ≤ γ) :
    (Z0 k γ ℓ m).rank ≤ (Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).card := by
  set Img := Finset.univ.filter (fun g => 0 < nF k γ ℓ m g) with hImg
  let V' : Matrix (Tup k γ ℓ × Tup k γ ℓ) Img ℂ := fun i c => Vmat k γ ℓ m i c.1
  let Sel : Matrix Img (GB k γ ℓ m) ℂ := fun c g => if c.1 = g then 1 else 0
  have hfac : Vmat k γ ℓ m = V' * Sel := by
    ext i g
    rw [mul_apply]
    by_cases hg : g ∈ Img
    · rw [Finset.sum_eq_single ⟨g, hg⟩]
      · simp [V', Sel]
      · intro c _ hc
        have : c.1 ≠ g := fun h => hc (Subtype.ext h)
        simp [Sel, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : nF k γ ℓ m g = 0 := by
        simp only [hImg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hg
        omega
      have hV : Vmat k γ ℓ m i g = 0 := by
        unfold Vmat
        rw [if_neg]
        intro h
        have := nF_hT_pos k γ ℓ m i
        rw [h, hz] at this
        exact lt_irrefl _ this
      rw [hV]
      symm
      refine Finset.sum_eq_zero (fun c _ => ?_)
      have : c.1 ≠ g := fun h => hg (h ▸ c.2)
      simp [Sel, this]
  rw [Z0_eq_VVt k γ ℓ m hγ]
  calc (Vmat k γ ℓ m * (Vmat k γ ℓ m)ᵀ).rank ≤ (Vmat k γ ℓ m).rank := Matrix.rank_mul_le_left _ _
    _ = (V' * Sel).rank := by rw [← hfac]
    _ ≤ V'.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card Img := Matrix.rank_le_card_width _
    _ = Img.card := Fintype.card_coe _

private lemma nF_one_ge (hγ : 1 ≤ γ) :
    Fintype.card (Tup k γ ℓ) ≤ nF k γ ℓ m 1 := by
  unfold nF
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun s => (s, s)) ?_ ?_
  · intro s _
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, mul_inv_cancel (wT k γ ℓ m s)⟩
  · intro a _ b _ h
    exact congrArg Prod.fst h

private lemma opNorm_Z0_ge (hγ : 1 ≤ γ) :
    1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ≤ opNorm (Z0 k γ ℓ m) := by
  have hN := N_pos k γ ℓ hγ
  set v : Tup k γ ℓ × Tup k γ ℓ → ℂ := fun i => if hT k γ ℓ m i = 1 then 1 else 0 with hv
  set c : ℝ := (nF k γ ℓ m 1 : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 with hc
  have hZv : Z0 k γ ℓ m *ᵥ v = (c : ℂ) • v := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simp_rw [Z0_apply k γ ℓ m hγ]
    by_cases hi : hT k γ ℓ m i = 1
    · simp only [hv, hi, if_true, mul_one]
      rw [Finset.sum_congr rfl (g := fun j => if hT k γ ℓ m j = 1 then
        ((Fintype.card (Tup k γ ℓ) : ℂ) ^ 2)⁻¹ else 0) (fun j _ => by
          by_cases hj : hT k γ ℓ m j = 1
          · simp [hj]
          · simp [hj, Ne.symm hj])]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]
      simp only [nF]
      push_cast
      ring
    · simp only [hv, hi, if_false, mul_zero]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hj : hT k γ ℓ m j = 1
      · rw [if_neg (by rw [hj]; exact hi), zero_mul]
      · rw [if_neg hj, mul_zero]
  have hv0 : (WithLp.toLp 2 v : EuclideanSpace ℂ (Tup k γ ℓ × Tup k γ ℓ)) ≠ 0 := by
    intro h
    set s0 : Tup k γ ℓ := fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true)
    have := congrArg (fun x => (WithLp.ofLp x) (s0, s0)) h
    simp [hv, hT] at this
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Tup k γ ℓ × Tup k γ ℓ)
    (𝕜 := ℂ) (Z0 k γ ℓ m)) (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp, hZv, WithLp.toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hle
  have hpos : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Tup k γ ℓ × Tup k γ ℓ))‖ := norm_pos_iff.mpr hv0
  have hc_le : c ≤ opNorm (Z0 k γ ℓ m) := le_of_mul_le_mul_right hle hpos
  calc 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) = ((Fintype.card (Tup k γ ℓ) : ℝ)) /
        ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 := by field_simp
    _ ≤ c := by
        rw [hc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast nF_one_ge k γ ℓ m hγ
    _ ≤ _ := hc_le

end Analytic

section B1Spec

variable (k γ : ℕ) [NeZero k]

private lemma spec_diag (b : B1Index k γ → ℝ) :
    spec (diagonal (fun i => (b i : ℂ))) = (Finset.univ : Finset (B1Index k γ)).val.map b := by
  unfold spec
  rw [charpoly_diagonal, Finset.prod_eq_multiset_prod]
  rw [show (Finset.univ : Finset (B1Index k γ)).val.map (fun i => Polynomial.X - Polynomial.C ((b i : ℂ))) =
      ((Finset.univ : Finset (B1Index k γ)).val.map (fun i => (b i : ℂ))).map
        (fun a => Polynomial.X - Polynomial.C a) by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  refine Multiset.map_congr rfl (fun i _ => ?_)
  simp

private lemma b1_pos (hγ : 1 ≤ γ) (i : B1Index k γ) : 0 < b1 k γ i := by
  have hK : (0 : ℝ) < Kpar k γ := by rw [Kpar_eq]; exact K_pos k γ hγ
  rcases i with i | i | i <;> simp only [b1] <;> positivity

private lemma b1_le (hγ : 1 ≤ γ) (i : B1Index k γ) : b1 k γ i ≤ 1 / (2 * γ * k : ℝ) := by
  have hK := K_pos k γ hγ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hK2 : (2 : ℝ) ≤ 2 * γ * k := by nlinarith
  rcases i with i | i | i <;> simp only [b1, Kpar_eq]
  · exact le_refl _
  · rw [div_le_div_iff₀ (by positivity) hK]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hK]; nlinarith

private lemma Q1_eq_card (hγ : 1 ≤ γ) : Q1 k γ = (Fintype.card (B1Index k γ) : ℝ) := by
  have hK := K_pos k γ hγ
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  rw [card_a k γ hγ, card_b k γ hγ]
  unfold Q1
  rw [Kpar_eq]
  field_simp
  ring

private lemma Q1_ge_one (hγ : 1 ≤ γ) : 1 ≤ Q1 k γ := by
  rw [Q1_eq_card k γ hγ]
  have : 1 ≤ Fintype.card (B1Index k γ) := Fintype.card_pos_iff.mpr ⟨Sum.inl 0⟩
  exact_mod_cast this

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_diag_b1 (hγ : 1 ≤ γ) :
    0 < opNorm (diagonal (fun i => (b1 k γ i : ℂ))) ∧
      opNorm (diagonal (fun i => (b1 k γ i : ℂ))) ≤ 1 / (2 * γ * k : ℝ) := by
  have hK := K_pos k γ hγ
  unfold opNorm
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_diagonal]
  constructor
  · apply norm_pos_iff.mpr
    intro h
    have := congrFun h (Sum.inl 0)
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (b1_pos k γ hγ _).ne' this
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (b1_pos k γ hγ i).le]
    exact b1_le k γ hγ i

end B1Spec

end

end ConstructiveMOE

open ConstructiveMOE in
theorem solution (k γ ℓ m : ℕ) [NeZero k] (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    (Kpar k γ : ℝ) ^ 2 / 2 ≤ Q1 k γ ∧
    ((Z0 k γ ℓ m).rank : ℝ) ≤ Q1 k γ ^ ℓ ∧
    ∀ p : ℝ≥0∞, renyi p (Z0 k γ ℓ m) ≤ ℓ * renyiVec p (b1 k γ) := by
  have hK := K_pos k γ hγ
  have hN := N_pos k γ ℓ hγ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
  -- N² Q ≤ nF
  have hNQ : ∀ i, ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i ≤
      (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) := by
    intro i
    have := Qw_le k γ ℓ m hγ i
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hrank : ((Z0 k γ ℓ m).rank : ℝ) ≤ Q1 k γ ^ ℓ := by
    calc ((Z0 k γ ℓ m).rank : ℝ)
        ≤ ((Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).card : ℝ) := by
          exact_mod_cast rank_Z0_le k γ ℓ m hγ
      _ = ∑ i, 1 / (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) := SZ_rank k γ ℓ m
      _ ≤ ∑ i, 1 / (((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := Qw_pos k γ ℓ hγ i
          exact one_div_le_one_div_of_le (by positivity) (hNQ i)
      _ = Q1 k γ ^ ℓ := sumQ_rank k γ ℓ hγ
  refine ⟨?_, hrank, ?_⟩
  · have h : Q1 k γ - (Kpar k γ : ℝ) ^ 2 / 2 = 2 * γ * k * (k - 1) + 1 := by
      unfold Q1; rw [Kpar_eq]; field_simp; ring
    have : (0 : ℝ) ≤ 2 * γ * k * (k - 1) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  intro p
  simp only [renyiVec, renyi]
  by_cases hp0 : p = 0
  · rw [if_pos hp0, if_pos hp0, Matrix.rank_diagonal]
    have hcard : Fintype.card {i // ((b1 k γ i : ℝ) : ℂ) ≠ 0} = Fintype.card (B1Index k γ) := by
      rw [Fintype.card_subtype]
      rw [Finset.filter_true_of_mem (fun i _ => by
        rw [Ne, Complex.ofReal_eq_zero]; exact (b1_pos k γ hγ i).ne'), Finset.card_univ]
    rw [hcard, ← Q1_eq_card k γ hγ, ← Real.log_pow]
    by_cases hr : (Z0 k γ ℓ m).rank = 0
    · rw [hr]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ (Q1_ge_one k γ hγ))
    · exact Real.log_le_log (by positivity) hrank
  rw [if_neg hp0, if_neg hp0]
  by_cases hp1 : p = 1
  · rw [if_pos hp1, if_pos hp1]
    unfold vonNeumann
    rw [spec_negMulLog k γ ℓ m hγ, spec_diag k γ, Multiset.map_map, SZ_V k γ ℓ m]
    calc ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 *
          (- Real.log ((nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2))
        ≤ ∑ i, 1 / ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * (- Real.log (Qw k γ ℓ i)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply neg_le_neg
          exact Real.log_le_log (Qw_pos k γ ℓ hγ i) (Qw_le k γ ℓ m hγ i)
      _ = ℓ * ∑ i : B1Index k γ, Real.negMulLog (b1 k γ i) := sumQ_V k γ ℓ hγ
      _ = _ := by rw [Finset.sum_eq_multiset_sum]; rfl
  rw [if_neg hp1, if_neg hp1]
  by_cases hpT : p = ⊤
  · rw [if_pos hpT, if_pos hpT]
    obtain ⟨hD0, hD1⟩ := opNorm_diag_b1 k γ hγ
    have hZ := opNorm_Z0_ge k γ ℓ m hγ
    have h1 : - Real.log (opNorm (Z0 k γ ℓ m)) ≤ - Real.log (1 / ((Fintype.card (Tup k γ ℓ) : ℝ))) :=
      neg_le_neg (Real.log_le_log (by positivity) hZ)
    have h2 : - Real.log (1 / ((Fintype.card (Tup k γ ℓ) : ℝ))) = ℓ * Real.log (2 * γ * k) := by
      rw [one_div, Real.log_inv, neg_neg, N_eq, Real.log_pow]
    have h3 : Real.log (opNorm (diagonal fun i => ((b1 k γ i : ℝ) : ℂ))) ≤ - Real.log (2 * γ * k) := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log hD0 hD1
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  rw [if_neg hpT, if_neg hpT]
  -- general exponent
  set r := p.toReal with hrdef
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hpT
  have hr1 : r ≠ 1 := by
    intro h
    apply hp1
    rw [← ENNReal.ofReal_toReal hpT, ← hrdef, h, ENNReal.ofReal_one]
  rw [spec_pos k γ ℓ m hγ, spec_diag k γ]
  set Nn := ((Fintype.card (Tup k γ ℓ) : ℝ)) with hNn
  have hL : (((Finset.univ : Finset (GB k γ ℓ m)).val.map
      (fun g => (nF k γ ℓ m g : ℝ) * (Nn⁻¹) ^ 2)).filter (fun x => 0 < x)).map (fun x => x ^ r) =
      ((Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).val.map
        (fun g => ((nF k γ ℓ m g : ℝ) * (Nn⁻¹) ^ 2) ^ r)) := by
    rw [Multiset.filter_map, Multiset.map_map, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro g _
    simp only [Function.comp]
    constructor
    · intro h
      by_contra h'
      have : nF k γ ℓ m g = 0 := by omega
      rw [this] at h; simp at h
    · intro h
      have : (0 : ℝ) < nF k γ ℓ m g := by exact_mod_cast h
      positivity
  have hRv : (((Finset.univ : Finset (B1Index k γ)).val.map (b1 k γ)).filter
      (fun x => 0 < x)).map (fun x => x ^ r) =
      (Finset.univ : Finset (B1Index k γ)).val.map (fun i => (b1 k γ i) ^ r) := by
    rw [Multiset.filter_eq_self.mpr (fun x hx => by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact b1_pos k γ hγ i), Multiset.map_map]
    rfl
  rw [hL, hRv]
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Finset.sum_filter, SZ_R k γ ℓ m hγ r]
  set Sb := ∑ i : B1Index k γ, (b1 k γ i) ^ r with hSb
  have hSb_pos : 0 < Sb := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (b1_pos k γ hγ i) _)
    ⟨Sum.inl 0, Finset.mem_univ _⟩
  set SZ := ∑ i, 1 / Nn ^ 2 * ((nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / Nn ^ 2) ^ (r - 1) with hSZ
  have hne : (Finset.univ : Finset (Tup k γ ℓ × Tup k γ ℓ)).Nonempty := by
    refine ⟨((fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true)), (fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true))),
      Finset.mem_univ _⟩
  have hSZ_pos : 0 < SZ := by
    refine Finset.sum_pos (fun i _ => ?_) hne
    have : (0 : ℝ) < nF k γ ℓ m (hT k γ ℓ m i) := by exact_mod_cast nF_hT_pos k γ ℓ m i
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) / Nn ^ 2 by positivity) (r - 1)
    positivity
  have hQsum := sumQ_R k γ ℓ hγ r
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · -- r < 1: SZ ≤ Sb^ℓ
    have hle : SZ ≤ Sb ^ ℓ := by
      rw [← hQsum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (Qw_pos k γ ℓ hγ i) (Qw_le k γ ℓ m hγ i) (by linarith)
    have hlog : Real.log SZ ≤ ℓ * Real.log Sb := by
      rw [← Real.log_pow]; exact Real.log_le_log hSZ_pos hle
    have hc : 0 < (1 - r)⁻¹ := inv_pos.mpr (by linarith)
    calc (1 - r)⁻¹ * Real.log SZ ≤ (1 - r)⁻¹ * (ℓ * Real.log Sb) :=
          mul_le_mul_of_nonneg_left hlog hc.le
      _ = ℓ * ((1 - r)⁻¹ * Real.log Sb) := by ring
  · -- r > 1: SZ ≥ Sb^ℓ
    have hge : Sb ^ ℓ ≤ SZ := by
      rw [← hQsum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (Qw_pos k γ ℓ hγ i).le (Qw_le k γ ℓ m hγ i) (by linarith)
    have hlog : ℓ * Real.log Sb ≤ Real.log SZ := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hge
    have hc : (1 - r)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    calc (1 - r)⁻¹ * Real.log SZ ≤ (1 - r)⁻¹ * (ℓ * Real.log Sb) :=
          mul_le_mul_of_nonpos_left hlog hc.le
      _ = ℓ * ((1 - r)⁻¹ * Real.log Sb) := by ring

