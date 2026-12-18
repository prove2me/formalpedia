-- Prove2me | solution 1 for ConstructiveMOE.proposition_B_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:23:23.855044+00:00
-- url     : https://prove2.me/submissions/76b809a5-52eb-4834-8eae-cbd8ce8b9201

import Mathlib
import Definitions.hex_8f.hex_f7.Def_ConstructiveMOE_ConstructionB

open Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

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

section General

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty D]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

variable (R : Matrix D D ℂ) (hR : R.PosSemidef)

include hR

private lemma oPR_posDef : (1 + R).PosDef := Matrix.PosDef.add_posSemidef Matrix.PosDef.one hR

private lemma gF_posDef : ((1 + R)⁻¹).PosDef := (oPR_posDef R hR).inv

private lemma gF_herm : ((1 + R)⁻¹).IsHermitian := (gF_posDef R hR).isHermitian

private lemma gF_mul : (1 + R)⁻¹ * (1 + R) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (oPR_posDef R hR).det_pos.ne')

private lemma mul_gF : (1 + R) * (1 + R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (oPR_posDef R hR).det_pos.ne')

private lemma one_sub_gF_psd : (1 - (1 + R)⁻¹).PosSemidef := by
  set F := (1 + R)⁻¹
  have h1 := gF_mul R hR
  have h2 := mul_gF R hR
  have e : 1 - F = F * (R + R * R) * F := by
    have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
    rw [e1, h2, mul_one]
    have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
    rw [e2]; noncomm_ring
  rw [e]
  have hRR : (R * R).PosSemidef := by
    have : R * R = Rᴴ * R := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same F
  rwa [(gF_herm R hR).eq] at this

private lemma one_sub_gFF_psd : (1 - (1 + R)⁻¹ * (1 + R)⁻¹).PosSemidef := by
  set F := (1 + R)⁻¹
  have h1 := gF_mul R hR
  have h2 := mul_gF R hR
  have e : 1 - F * F = F * (2 • R + R * R) * F := by
    have e1 : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
      simp only [two_nsmul]; noncomm_ring
    rw [e1, h1, h2, one_mul]
  rw [e]
  have hRR : (R * R).PosSemidef := by
    have : R * R = Rᴴ * R := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • R).PosSemidef := by rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same F
  rwa [(gF_herm R hR).eq] at this

private lemma gF_le_one : (1 + R)⁻¹ ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_gF_psd R hR

private lemma gF_nonneg : 0 ≤ (1 + R)⁻¹ := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (gF_posDef R hR).posSemidef

private lemma gF_norm_le_one : ‖(1 + R)⁻¹‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (gF_nonneg R hR) (gF_le_one R hR)
  rwa [norm_one] at this

end General

section Channel

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty D]

private lemma dc_apply (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (s t : ι) :
    dampedChannel W F ρ s t =
      (Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
        if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0 := by
  simp [dampedChannel]

private lemma trace_WXW (W : Matrix D D ℂ) (hW : Wᴴ * W = 1) (X : Matrix D D ℂ) :
    (W * X * Wᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hW, one_mul]

private lemma dc_diag (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1) (F ρ : Matrix D D ℂ)
    (htr : ρ.trace = 1) (s : ι) : dampedChannel W F ρ s s = (Fintype.card ι : ℂ)⁻¹ := by
  rw [dc_apply, if_pos rfl]
  have h1 : (W s * F * ρ * F * (W s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show W s * F * ρ * F * (W s)ᴴ = W s * (F * ρ * F) * (W s)ᴴ by
      simp only [mul_assoc], trace_WXW _ (hW s), Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr]
  ring

private lemma psd_factor (ρ : Matrix D D ℂ) (hρ : ρ.PosSemidef) : ∃ B : Matrix D D ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix D D ℂ) (hρ : ρ.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  exact (Complex.nonneg_iff.mp hp.trace_nonneg).1

private lemma trace_le_norm (ρ X : Matrix D D ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix D D ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma dc_psd (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (hFh : F.IsHermitian)
    (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) : (dampedChannel W F ρ).PosSemidef := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ
  set Wv : ι → Matrix D D ℂ := fun s => W s * F * Bᴴ with hWv
  set M : Matrix (D × D) ι ℂ := fun z s => Wv s z.1 z.2 with hM
  set c : ℂ := (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hΛ : ∀ s t, (W s * F * ρ * F * (W t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (W s * F * (Bᴴ * B) * F * (W t)ᴴ).trace = ((Wv t)ᴴ * Wv s).trace := by
      rw [hWv]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh.eq]
      rw [show W s * F * (Bᴴ * B) * F * (W t)ᴴ = (W s * F * Bᴴ) * (B * F * (W t)ᴴ) by
        simp only [mul_assoc], Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : dampedChannel W F ρ = (Fintype.card ι : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix ι ι ℂ) := by
    ext s t
    rw [dc_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (Fintype.card ι : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg ρ (1 - F * F) hρ h1FF
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, h1FF.1.eq, Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

/-- `T_A := Σ_{s,t} A_st W_s* W_t`. -/
private def TW (W : ι → Matrix D D ℂ) (A : Matrix ι ι ℂ) : Matrix D D ℂ :=
  ∑ s, ∑ t, A s t • ((W s)ᴴ * W t)

/-- `L_v := Σ_s v_s W_s`. -/
private def LW (W : ι → Matrix D D ℂ) (v : ι → ℂ) : Matrix D D ℂ := ∑ s, v s • W s

private lemma key_identity [Nonempty ι] (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1)
    (F ρ : Matrix D D ℂ)
    (hFh : F.IsHermitian) (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (ρ * (F * TW W (dampedChannel W F ρ - (Fintype.card ι : ℂ)⁻¹ • 1) * F)).trace =
      (Fintype.card ι : ℂ) * ∑ a, ∑ b,
        (((‖(dampedChannel W F ρ - (Fintype.card ι : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := dampedChannel W F ρ with hσdef
  set Dm : Matrix ι ι ℂ := σ - (Fintype.card ι : ℂ)⁻¹ • 1 with hDdef
  have hN0 : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hσH : σ.IsHermitian := (dc_psd W F ρ hFh h1FF hρ).1
  have hDH : ∀ a b, Dm b a = star (Dm a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (W a * F * ρ * F * (W b)ᴴ).trace = (Fintype.card ι : ℂ) * Dm a b := by
    intro a b hab
    have hσab : σ a b = (Fintype.card ι : ℂ)⁻¹ * (W a * F * ρ * F * (W b)ᴴ).trace := by
      rw [hσdef, dc_apply, if_neg hab, add_zero]
    have hDab : Dm a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, Dm a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, dc_diag W hW F ρ htr a, sub_self]
  unfold TW
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [hDdiag]
    simp
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((W a)ᴴ * W b) * F)).trace = (W b * F * ρ * F * (W a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (W b * F * ρ * F) (W a)ᴴ]
      rw [show (W a)ᴴ * (W b * F * ρ * F) = ((W a)ᴴ * W b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖Dm a b‖ ^ 2 : ℝ)) : ℂ) = Dm a b * star (Dm a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

private lemma trace_LW (W : ι → Matrix D D ℂ) (a b : ι → ℂ) (M : Matrix D D ℂ) :
    (LW W a * M * (LW W b)ᴴ).trace = ∑ s, ∑ t, a s * star (b t) * (W s * M * (W t)ᴴ).trace := by
  unfold LW
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma quad_form (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (dampedChannel W F ρ *ᵥ x) =
      (Fintype.card ι : ℂ)⁻¹ * (LW W (star x) * (F * ρ * F) * (LW W (star x))ᴴ).trace +
        (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace * ∑ s, star (x s) * x s := by
  rw [trace_LW]
  simp only [dotProduct, mulVec, dc_apply, Pi.star_apply, star_star]
  have e : ∀ s, star (x s) * ∑ t, ((Fintype.card ι : ℂ)⁻¹ * (W s * F * ρ * F * (W t)ᴴ).trace +
      (if s = t then (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace else 0)) * x t =
      (Fintype.card ι : ℂ)⁻¹ * ∑ t, star (x s) * x t * (W s * (F * ρ * F) * (W t)ᴴ).trace +
        (Fintype.card ι : ℂ)⁻¹ * ((1 - F * F) * ρ).trace * (star (x s) * x s) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [add_mul, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show W s * F * ρ * F * (W t)ᴴ = W s * (F * ρ * F) * (W t)ᴴ by simp only [mul_assoc]]
      ring
    · rw [Finset.sum_eq_single s]
      · simp; ring
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma quad_bound [Nonempty ι] (W : ι → Matrix D D ℂ) (F ρ : Matrix D D ℂ)
    (hFh : F.IsHermitian) (h1FF : (1 - F * F).PosSemidef) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (c : ℝ) (hc : 0 ≤ c) (hLF : ∀ v : ι → ℂ, ‖LW W v * F‖ ≤ vecNorm v * c) (y : ι → ℂ) :
    (star y ⬝ᵥ (dampedChannel W F ρ *ᵥ y)).re ≤ (c ^ 2 + 1) / Fintype.card ι * ∑ s, ‖y s‖ ^ 2 := by
  rw [quad_form]
  set Lm := LW W (star y) with hLm
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hny : vecNorm (star y) ^ 2 = ∑ s, ‖y s‖ ^ 2 := by
    unfold vecNorm; rw [Real.sq_sqrt (by positivity)]; simp
  have hT1 : (Lm * (F * ρ * F) * Lmᴴ).trace.re ≤ c ^ 2 * ∑ s, ‖y s‖ ^ 2 := by
    have e : (Lm * (F * ρ * F) * Lmᴴ).trace = (ρ * (F * (Lmᴴ * Lm) * F)).trace := by
      rw [Matrix.trace_mul_cycle, ← Matrix.trace_mul_comm]
      simp only [mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e]
    have hSA2 : IsSelfAdjoint (F * (Lmᴴ * Lm) * F) := by
      have h0 : IsSelfAdjoint (Lmᴴ * Lm) := by
        show star (Lmᴴ * Lm) = Lmᴴ * Lm
        rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
      have := IsSelfAdjoint.conjugate h0 F
      rw [show star F = F from hFh.eq] at this
      simpa [mul_assoc] using this
    refine (trace_le_norm ρ _ hρ htr hSA2).trans ?_
    have hC : ‖F * (Lmᴴ * Lm) * F‖ = ‖Lm * F‖ * ‖Lm * F‖ := by
      rw [← CStarRing.norm_star_mul_self, star_eq_conjTranspose, conjTranspose_mul, hFh.eq]
      simp only [mul_assoc]
    rw [hC]
    have hLF2 := hLF (star y)
    rw [← hLm] at hLF2
    have hnn : 0 ≤ ‖Lm * F‖ := norm_nonneg _
    calc ‖Lm * F‖ * ‖Lm * F‖ ≤ (vecNorm (star y) * c) * (vecNorm (star y) * c) :=
          mul_le_mul hLF2 hLF2 hnn (mul_nonneg (Real.sqrt_nonneg _) hc)
      _ = c ^ 2 * ∑ s, ‖y s‖ ^ 2 := by rw [← hny]; ring
  have hT2 : ((1 - F * F) * ρ).trace.re ≤ 1 := by
    have hFF : (F * F).PosSemidef := by
      have : F * F = Fᴴ * F := by rw [hFh.eq]
      rw [this]; exact posSemidef_conjTranspose_mul_self _
    have := trace_psd_mul_nonneg ρ (F * F) hρ hFF
    rw [Matrix.trace_mul_comm] at this
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr, Complex.sub_re, Complex.one_re]
    linarith
  have hsy : ∑ s, star (y s) * y s = ((∑ s, ‖y s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  rw [hsy]
  set T1 := (Lm * (F * ρ * F) * Lmᴴ).trace with hT1def
  set T2 := ((1 - F * F) * ρ).trace with hT2def
  set sy := ∑ s, ‖y s‖ ^ 2 with hsydef
  have hNinv : ((Fintype.card ι : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by rw [hNdef]; push_cast; rfl
  rw [hNinv, Complex.add_re, Complex.re_ofReal_mul, mul_assoc, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal]
  have hsum0 : 0 ≤ sy := by positivity
  have hNi : 0 < N⁻¹ := inv_pos.mpr hN0
  have h1 : N⁻¹ * T1.re ≤ N⁻¹ * (c ^ 2 * sy) := mul_le_mul_of_nonneg_left hT1 hNi.le
  have h2 : N⁻¹ * (T2.re * sy) ≤ N⁻¹ * (1 * sy) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT2 hsum0) hNi.le
  have e2 : (c ^ 2 + 1) / N * sy = N⁻¹ * (c ^ 2 * sy) + N⁻¹ * (1 * sy) := by
    field_simp
    try ring
  rw [e2]
  linarith

private lemma eig_bound (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) (c : ℝ) (hc : 0 ≤ c)
    (hq : ∀ y : ι → ℂ, (star y ⬝ᵥ (σ *ᵥ y)).re ≤ c * ∑ s, ‖y s‖ ^ 2) :
    (∀ i, hσ.1.eigenvalues i ≤ c) ∧ opNorm σ ≤ c := by
  have hlam : ∀ i, hσ.1.eigenvalues i ≤ c := by
    intro i
    rw [hσ.1.eigenvalues_eq]
    have hqi := hq (⇑(hσ.1.eigenvectorBasis i))
    have hn : ∑ s, ‖(⇑(hσ.1.eigenvectorBasis i)) s‖ ^ 2 = 1 := by
      have h1 := (hσ.1.eigenvectorBasis.orthonormal).1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := Real.sq_sqrt (show 0 ≤ ∑ s, ‖(hσ.1.eigenvectorBasis i) s‖ ^ 2 by positivity)
      rw [h1] at h2
      linarith
    rw [hn, mul_one] at hqi
    exact hqi
  refine ⟨hlam, ?_⟩
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  have h0 : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.mpr hσ
  rw [CStarAlgebra.norm_le_iff_le_algebraMap σ hc h0,
    le_algebraMap_iff_spectrum_le (ha := hσ.1), hσ.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hlam i

end Channel

section Unitary

variable (k γ ℓ m : ℕ) [NeZero k]

private lemma Wtup_unitary (s : Tup k γ ℓ) : (Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m s = 1 := by
  rw [Wtup_eq, lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma Wtup_unitary' (s : Tup k γ ℓ) : Wtup k γ ℓ m s * (Wtup k γ ℓ m s)ᴴ = 1 := by
  rw [Wtup_eq, lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

private lemma Wtup_mem_unitary (s : Tup k γ ℓ) :
    Wtup k γ ℓ m s ∈ unitary (Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) :=
  Unitary.mem_iff.mpr ⟨Wtup_unitary k γ ℓ m s, Wtup_unitary' k γ ℓ m s⟩

private lemma Wtup_norm (s : Tup k γ ℓ) : ‖Wtup k γ ℓ m s‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Wtup_mem_unitary k γ ℓ m s)

private lemma WW_norm_le (s t : Tup k γ ℓ) : ‖(Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m t‖ ≤ 1 := by
  have h1 : (Wtup k γ ℓ m s)ᴴ * Wtup k γ ℓ m t ∈ unitary (Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ) :=
    Submonoid.mul_mem _ (Unitary.star_mem (Wtup_mem_unitary k γ ℓ m s)) (Wtup_mem_unitary k γ ℓ m t)
  rw [CStarRing.norm_of_mem_unitary h1]

end Unitary

section NetFacts

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma ER_hermitian (a b : ι) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : ι) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs ι → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs ι → ℤ × ℤ) (i : ι) : Aq q i i = 0 := by
  unfold Aq
  rw [Matrix.smul_apply]
  convert smul_zero _
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, ER, EI, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h1 : p.1.1 = i
  · have h2 : ¬ p.1.2 = i := fun h => hne (h1.trans h.symm)
    simp [h1, h2]
  · simp [h1]

end NetFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push Not at ht
    have h3 : t ^ 2 ≤ t ^ (2 * m) := by
      rw [pow_mul]
      have : 1 ≤ t ^ 2 := by nlinarith [abs_mul_abs_self t, sq_abs t]
      exact le_self_pow₀ this (by omega)
    have h4 : |t| ≤ t ^ 2 := by
      rw [← sq_abs]; nlinarith
    linarith

private lemma self_le_one_add_pow (S : Matrix n n ℂ) (hS : IsSelfAdjoint S) (m : ℕ) (hm : 1 ≤ m) :
    S ≤ 1 + S ^ (2 * m) ∧ -S ≤ 1 + S ^ (2 * m) := by
  have e1 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S = 1 + S ^ (2 * m) - S := by
    rw [cfc_sub (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t) S,
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have e2 : cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S = 1 + S ^ (2 * m) + S := by
    rw [cfc_add S (fun t : ℝ => 1 + t ^ (2 * m)) (fun t : ℝ => t),
      cfc_add S (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ (2 * m)), cfc_const_one ℝ S,
      cfc_pow (fun t : ℝ => t) (2 * m) S, cfc_id' ℝ S]
  have h1 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) - t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := le_abs_self t; linarith)
  have h2 : 0 ≤ cfc (fun t : ℝ => (1 + t ^ (2 * m)) + t) S :=
    cfc_nonneg (fun t _ => by have := real_ineq t m hm; have := neg_abs_le t; linarith)
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · exact sub_nonneg.mp h1
  · rw [← sub_nonneg, sub_neg_eq_add]; exact h2

private lemma norm_le_of_bounds (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (c : ℝ)
    (h1 : X ≤ (c : ℂ) • 1) (h2 : -X ≤ (c : ℂ) • 1) : ‖X‖ ≤ c := by
  have e : ∀ r : ℝ, algebraMap ℝ (Matrix n n ℂ) r = (r : ℂ) • 1 := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    rw [← Complex.coe_smul]
  have h1' : X ≤ algebraMap ℝ (Matrix n n ℂ) c := by rw [e]; exact h1
  have h2' : algebraMap ℝ (Matrix n n ℂ) (-c) ≤ X := by
    rw [e]; push_cast
    rw [neg_smul]; exact neg_le.mp h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := X) hX with h | h
  · exact (le_algebraMap_iff_spectrum_le (ha := hX)).mp h1' _ h
  · have := (algebraMap_le_iff_le_spectrum (ha := hX)).mp h2' _ h
    linarith

/-- If `S` is self-adjoint and `S^{2m} ≤ R`, then `‖F S F‖ ≤ 1` for `F = (1 + R)⁻¹`. -/
private lemma FSF_le (R : Matrix n n ℂ) (hR : R.PosSemidef) (S : Matrix n n ℂ) (hS : IsSelfAdjoint S)
    (m : ℕ) (hm : 1 ≤ m) (hSR : S ^ (2 * m) ≤ R) : ‖(1 + R)⁻¹ * S * (1 + R)⁻¹‖ ≤ 1 := by
  set F := (1 + R)⁻¹ with hFdef
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (gF_herm R hR).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, gF_mul R hR, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := gF_le_one R hR
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  apply norm_le_of_bounds _ hX 1
  · simpa using hc1.trans hF1
  · have : -(F * S * F) = F * -S * F := by noncomm_ring
    rw [this]; simpa using hc2.trans hF1

end CStar

section FC

variable (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ)

private lemma TAB_herm (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) (hA : A.IsHermitian) :
    (TAB k γ ℓ m A).IsHermitian := by
  unfold TAB IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  have := congrFun (congrFun hA i) j
  simp only [conjTranspose_apply] at this
  rw [← this]

private lemma XA_herm (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ) (hA : A ∈ netSet (Tup k γ ℓ) h) :
    ((L : ℂ)⁻¹ • TAB k γ ℓ m A).IsHermitian := by
  unfold netSet at hA
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA
  unfold IsHermitian
  rw [conjTranspose_smul, (TAB_herm k γ ℓ m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma XV_herm (v : Tup k γ ℓ → ℂ) :
    ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp [Complex.conj_ofReal]

private lemma RB_psd : (RB k γ ℓ m h L B).PosSemidef := by
  unfold RB
  exact (Matrix.posSemidef_sum _ (fun A hA => pow_even_psd _ (XA_herm k γ ℓ m h L A hA) m)).add
    (Matrix.posSemidef_sum _ (fun v _ => pow_even_psd _ (XV_herm k γ ℓ m B v) m))

private lemma FTF_net (hL : 0 < L) (hm : 1 ≤ m) (A : Matrix (Tup k γ ℓ) (Tup k γ ℓ) ℂ)
    (hA : A ∈ netSet (Tup k γ ℓ) h) :
    ‖FB k γ ℓ m h L B * TAB k γ ℓ m A * FB k γ ℓ m h L B‖ ≤ L := by
  set S := (L : ℂ)⁻¹ • TAB k γ ℓ m A with hSdef
  have hSR : S ^ (2 * m) ≤ RB k γ ℓ m h L B := by
    rw [Matrix.le_iff, RB, ← Finset.add_sum_erase _ _ hA]
    rw [show S ^ (2 * m) + ∑ x ∈ (netSet (Tup k γ ℓ) h).erase A, ((L : ℂ)⁻¹ • TAB k γ ℓ m x) ^ (2 * m) +
      ∑ v ∈ Mnet (Tup k γ ℓ) h, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)) ^ (2 * m) - S ^ (2 * m) =
      ∑ x ∈ (netSet (Tup k γ ℓ) h).erase A, ((L : ℂ)⁻¹ • TAB k γ ℓ m x) ^ (2 * m) +
      ∑ v ∈ Mnet (Tup k γ ℓ) h, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v)) ^ (2 * m) by abel]
    exact (Matrix.posSemidef_sum _ (fun x hx => pow_even_psd _
      (XA_herm k γ ℓ m h L x (Finset.mem_of_mem_erase hx)) m)).add
      (Matrix.posSemidef_sum _ (fun v _ => pow_even_psd _ (XV_herm k γ ℓ m B v) m))
  have hb := FSF_le _ (RB_psd k γ ℓ m h L B) S (XA_herm k γ ℓ m h L A hA) m hm hSR
  have hT : TAB k γ ℓ m A = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  unfold FB
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖(1 + RB k γ ℓ m h L B)⁻¹ * S * (1 + RB k γ ℓ m h L B)⁻¹‖ ≤ L * 1 :=
        mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

private lemma FLLF_net (hB : 0 < B) (hm : 1 ≤ m) (v : Tup k γ ℓ → ℂ) (hv : v ∈ Mnet (Tup k γ ℓ) h) :
    ‖FB k γ ℓ m h L B * ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v) * FB k γ ℓ m h L B‖ ≤ B := by
  set S := (B : ℂ)⁻¹ • ((LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v) with hSdef
  have hSR : S ^ (2 * m) ≤ RB k γ ℓ m h L B := by
    rw [Matrix.le_iff, RB, ← Finset.add_sum_erase _ _ hv]
    rw [show ∑ A ∈ netSet (Tup k γ ℓ) h, ((L : ℂ)⁻¹ • TAB k γ ℓ m A) ^ (2 * m) + (S ^ (2 * m) +
      ∑ x ∈ (Mnet (Tup k γ ℓ) h).erase v, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m x)ᴴ * LvB k γ ℓ m x)) ^ (2 * m)) -
      S ^ (2 * m) = ∑ A ∈ netSet (Tup k γ ℓ) h, ((L : ℂ)⁻¹ • TAB k γ ℓ m A) ^ (2 * m) +
      ∑ x ∈ (Mnet (Tup k γ ℓ) h).erase v, ((B : ℂ)⁻¹ • ((LvB k γ ℓ m x)ᴴ * LvB k γ ℓ m x)) ^ (2 * m) by abel]
    exact (Matrix.posSemidef_sum _ (fun A hA => pow_even_psd _ (XA_herm k γ ℓ m h L A hA) m)).add
      (Matrix.posSemidef_sum _ (fun x _ => pow_even_psd _ (XV_herm k γ ℓ m B x) m))
  have hb := FSF_le _ (RB_psd k γ ℓ m h L B) S (XV_herm k γ ℓ m B v) m hm hSR
  have hT : (LvB k γ ℓ m v)ᴴ * LvB k γ ℓ m v = (B : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hB.ne'), one_smul]
  unfold FB
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  calc B * ‖(1 + RB k γ ℓ m h L B)⁻¹ * S * (1 + RB k γ ℓ m h L B)⁻¹‖ ≤ B * 1 :=
        mul_le_mul_of_nonneg_left hb hB.le
    _ = B := mul_one B

end FC

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma diag_conj_eig (Z : Matrix n n ℂ) (hZ : Z.IsHermitian) (V : Matrix n n ℂ) (j : n) :
    (star V * Z * V) j j = ∑ i, ((hZ.eigenvalues i : ℝ) : ℂ) *
      ((‖(star (hZ.eigenvectorUnitary : Matrix n n ℂ) * V) i j‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix n n ℂ := (hZ.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hst := hZ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hst
  have e : star V * Z * V = star (star U * V) * diagonal (RCLike.ofReal ∘ hZ.eigenvalues) * (star U * V) := by
    conv_lhs => rw [hst]
    rw [star_mul, star_star]
    simp only [mul_assoc, hU]
  rw [e, mul_apply]
  simp only [mul_diagonal, Function.comp, star_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def, hU]
  have : ∀ x : ℝ, (RCLike.ofReal x : ℂ) = (x : ℂ) := fun x => rfl
  rw [this]
  ring

private lemma unitary_col_sum (M : Matrix n n ℂ) (hM : M ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, ‖M i j‖ ^ 2 = 1 := by
  have h : (star M * M) j j = (1 : Matrix n n ℂ) j j := by rw [Unitary.star_mul_self_of_mem hM]
  rw [mul_apply, one_apply_eq] at h
  have h' : ((∑ i, ‖M i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact_mod_cast h'

private lemma unitary_row_sum (M : Matrix n n ℂ) (hM : M ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, ‖M i j‖ ^ 2 = 1 := by
  have h : (M * star M) i i = (1 : Matrix n n ℂ) i i := by rw [Unitary.mul_star_self_of_mem hM]
  rw [mul_apply, one_apply_eq] at h
  have h' : ((∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  exact_mod_cast h'

private lemma diag_conj_re (Z : Matrix n n ℂ) (hZ : Z.IsHermitian) (V : Matrix n n ℂ) (j : n) :
    ((star V * Z * V) j j).re = ∑ i, hZ.eigenvalues i *
      ‖(star (hZ.eigenvectorUnitary : Matrix n n ℂ) * V) i j‖ ^ 2 := by
  rw [diag_conj_eig Z hZ V j, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

private lemma jensen_convex (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (V : Matrix n n ℂ)
    (hV : V ∈ unitary (Matrix n n ℂ)) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ∑ j, f ((star V * Z * V) j j).re ≤ ∑ i, f (hZ.1.eigenvalues i) := by
  set U : Matrix n n ℂ := (hZ.1.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hM : star U * V ∈ unitary (Matrix n n ℂ) :=
    Submonoid.mul_mem _ (Unitary.star_mem (hZ.1.eigenvectorUnitary).2) hV
  have h0 : ∀ i, 0 ≤ hZ.1.eigenvalues i := hZ.eigenvalues_nonneg
  calc ∑ j, f ((star V * Z * V) j j).re
      = ∑ j, f (∑ i, ‖(star U * V) i j‖ ^ 2 * hZ.1.eigenvalues i) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [diag_conj_re Z hZ.1 V j]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ ≤ ∑ j, ∑ i, ‖(star U * V) i j‖ ^ 2 * f (hZ.1.eigenvalues i) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hf.map_sum_le (t := Finset.univ) (w := fun i => ‖(star U * V) i j‖ ^ 2)
          (p := fun i => hZ.1.eigenvalues i) (fun i _ => by positivity)
          (unitary_col_sum _ hM j) (fun i _ => h0 i)
        simpa [smul_eq_mul] using this
    _ = ∑ i, (∑ j, ‖(star U * V) i j‖ ^ 2) * f (hZ.1.eigenvalues i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
    _ = ∑ i, f (hZ.1.eigenvalues i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [unitary_row_sum _ hM i, one_mul]

private lemma jensen_concave (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (V : Matrix n n ℂ)
    (hV : V ∈ unitary (Matrix n n ℂ)) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Set.Ici 0) f) :
    ∑ i, f (hZ.1.eigenvalues i) ≤ ∑ j, f ((star V * Z * V) j j).re := by
  have := jensen_convex Z hZ V hV (fun x => - f x) hf.neg
  simp only [Finset.sum_neg_distrib] at this
  linarith

end Spectral

section Forms

private def vn2 {α : Type*} [Fintype α] (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

private lemma vn2_nonneg {α : Type*} [Fintype α] (x : α → ℂ) : 0 ≤ vn2 x := by
  unfold vn2; positivity

private lemma vn2_eq_dot {α : Type*} [Fintype α] (x : α → ℂ) : ((vn2 x : ℝ) : ℂ) = star x ⬝ᵥ x := by
  unfold vn2 dotProduct
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']

private lemma parseval {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℂ)
    (hV : V ∈ unitary (Matrix n n ℂ)) (x : n → ℂ) : vn2 (star V *ᵥ x) = vn2 x := by
  have h : ((vn2 (star V *ᵥ x) : ℝ) : ℂ) = ((vn2 x : ℝ) : ℂ) := by
    rw [vn2_eq_dot, vn2_eq_dot, star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec,
      mulVec_mulVec, Unitary.mul_star_self_of_mem hV, one_mulVec]
  exact_mod_cast h

private lemma tp_sum {P α β : Type*} [Fintype P] [Fintype α] [Fintype β] [DecidableEq β]
    (A : P → Matrix α β ℂ) (hA : ∑ p, (A p)ᴴ * A p = 1) (u : β → ℂ) :
    ∑ p, vn2 (A p *ᵥ u) = vn2 u := by
  have h1 : ∀ p, star (A p *ᵥ u) ⬝ᵥ (A p *ᵥ u) = star u ⬝ᵥ (((A p)ᴴ * A p) *ᵥ u) := by
    intro p
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h : ((∑ p, vn2 (A p *ᵥ u) : ℝ) : ℂ) = ((vn2 u : ℝ) : ℂ) := by
    push_cast
    simp_rw [vn2_eq_dot, h1]
    rw [← dotProduct_sum, ← sum_mulVec, hA, one_mulVec]
  exact_mod_cast h

private lemma sub_sq_norm_le (a b : ℂ) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma kb_bound {P α n : Type*} [Fintype P] [Fintype α] [DecidableEq α] [Fintype n]
    [DecidableEq n] (A : P → Matrix n α ℂ) (hA : ∑ p, (A p)ᴴ * A p = 1) (V : Matrix n n ℂ)
    (hV : V ∈ unitary (Matrix n n ℂ)) (w Ω : α → ℂ) (T : Finset n) :
    |∑ j ∈ T, ∑ p, (‖(star V *ᵥ (A p *ᵥ w)) j‖ ^ 2 - ‖(star V *ᵥ (A p *ᵥ Ω)) j‖ ^ 2)| ≤
      Real.sqrt (vn2 (w - Ω)) * (Real.sqrt (vn2 w) + Real.sqrt (vn2 Ω)) := by
  set a : n × P → ℂ := fun x => (star V *ᵥ (A x.2 *ᵥ w)) x.1 with ha
  set b : n × P → ℂ := fun x => (star V *ᵥ (A x.2 *ᵥ Ω)) x.1 with hb
  have hd : ∀ x : n × P, a x - b x = (star V *ᵥ (A x.2 *ᵥ (w - Ω))) x.1 := by
    intro x; simp only [ha, hb, mulVec_sub, Pi.sub_apply]
  have hsumall : ∀ u : α → ℂ, ∑ x : n × P, ‖(star V *ᵥ (A x.2 *ᵥ u)) x.1‖ ^ 2 = vn2 u := by
    intro u
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← tp_sum A hA u]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← parseval V hV (A p *ᵥ u)]
    rfl
  set S := T ×ˢ (Finset.univ : Finset P) with hS
  have hT : ∑ j ∈ T, ∑ p, (‖(star V *ᵥ (A p *ᵥ w)) j‖ ^ 2 - ‖(star V *ᵥ (A p *ᵥ Ω)) j‖ ^ 2) =
      ∑ x ∈ S, (‖a x‖ ^ 2 - ‖b x‖ ^ 2) := by
    rw [hS, Finset.sum_product]
  have hsub : ∀ f : n × P → ℝ, (∀ x, 0 ≤ f x) → ∑ x ∈ S, f x ≤ ∑ x, f x :=
    fun f hf => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)
  rw [hT]
  calc |∑ x ∈ S, (‖a x‖ ^ 2 - ‖b x‖ ^ 2)|
      ≤ ∑ x ∈ S, |‖a x‖ ^ 2 - ‖b x‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, (‖a x - b x‖ * ‖a x‖ + ‖a x - b x‖ * ‖b x‖) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        have := sub_sq_norm_le (a x) (b x)
        linarith [this]
    _ = ∑ x ∈ S, ‖a x - b x‖ * ‖a x‖ + ∑ x ∈ S, ‖a x - b x‖ * ‖b x‖ := Finset.sum_add_distrib
    _ ≤ Real.sqrt (∑ x ∈ S, ‖a x - b x‖ ^ 2) * Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) +
        Real.sqrt (∑ x ∈ S, ‖a x - b x‖ ^ 2) * Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2) :=
        add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    _ ≤ Real.sqrt (vn2 (w - Ω)) * Real.sqrt (vn2 w) + Real.sqrt (vn2 (w - Ω)) * Real.sqrt (vn2 Ω) := by
        have e1 : ∑ x ∈ S, ‖a x - b x‖ ^ 2 ≤ vn2 (w - Ω) := by
          rw [← hsumall (w - Ω)]
          refine (Finset.sum_congr rfl (fun x _ => by rw [hd x])).trans_le ?_
          exact hsub (fun x => ‖(star V *ᵥ (A x.2 *ᵥ (w - Ω))) x.1‖ ^ 2) (fun x => by positivity)
        have e2 : ∑ x ∈ S, ‖a x‖ ^ 2 ≤ vn2 w := by
          rw [← hsumall w]; exact hsub (fun x => ‖a x‖ ^ 2) (fun x => by positivity)
        have e3 : ∑ x ∈ S, ‖b x‖ ^ 2 ≤ vn2 Ω := by
          rw [← hsumall Ω]; exact hsub (fun x => ‖b x‖ ^ 2) (fun x => by positivity)
        gcongr
    _ = _ := by ring

private lemma single_conj_apply {X α n : Type*} [Fintype α] [DecidableEq α] [Fintype n]
    (K : Matrix n α ℂ) (a b : α) (z w : n) :
    (K * Matrix.single a b (1 : ℂ) * Kᴴ) z w = K z a * star (K w b) := by
  rw [mul_apply]
  simp only [mul_apply, Matrix.single_apply, conjTranspose_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    have : ∀ d, (if a = d ∧ b = c then (1 : ℂ) else 0) = 0 := fun d => by simp [Ne.symm hc]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensor_kraus {X α n : Type*} [Fintype X] [Fintype α] [DecidableEq α] [Fintype n]
    [DecidableEq n] (Φ : Matrix α α ℂ → Matrix n n ℂ) (K : X → Matrix n α ℂ)
    (hK : ∀ a b, Φ (Matrix.single a b 1) = ∑ x, K x * Matrix.single a b (1 : ℂ) * (K x)ᴴ)
    (u v : α × α → ℂ) (z w : n × n) :
    tensorMap Φ Φ (vecMulVec u (star v)) z w =
      ∑ x, ∑ x', ((K x ⊗ₖ K x') *ᵥ u) z * star (((K x ⊗ₖ K x') *ᵥ v) w) := by
  have hΦ' : ∀ a b z1 w1, Φ (Matrix.single a b 1) z1 w1 = ∑ x, K x z1 a * star (K x w1 b) := by
    intro a b z1 w1
    rw [hK, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact single_conj_apply (X := X) (K x) a b z1 w1
  unfold tensorMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, vecMulVec_apply,
    hΦ', Pi.star_apply]
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- LHS order: a b c e x x'; target: x x' a c b e
  conv_lhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, x', 2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, x', 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, x']; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, x', 2, b, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x, 2, x', 2, b]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl
    (fun b _ => Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun c _ => ?_))))))
  ring

end Forms

section KrausGen

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

private def sN (ι : Type*) [Fintype ι] : ℂ := (((Real.sqrt (Fintype.card ι) : ℝ) : ℂ))⁻¹

private lemma sN_sq : sN ι * star (sN ι) = ((Fintype.card ι : ℂ))⁻¹ := by
  unfold sN
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

private def K0D (W : ι → Matrix D D ℂ) : D → Matrix ι D ℂ := fun y s a => sN ι * W s y a

private def KrD (W : ι → Matrix D D ℂ) (F G : Matrix D D ℂ) : D ⊕ (D × ι) → Matrix ι D ℂ
  | Sum.inl y => fun s a => sN ι * (W s * F) y a
  | Sum.inr (y, s0) => fun s a => if s = s0 then sN ι * G y a else 0

private lemma trace_mul_single'' (A B : Matrix D D ℂ) (a b : D) :
    (A * Matrix.single a b 1 * B).trace = (B * A) b a := by
  rw [Matrix.trace_mul_cycle]
  set Cm := B * A with hC
  rw [Matrix.trace]
  simp only [diag_apply]
  have h1 : ∀ x, (Cm * (Matrix.single a b (1 : ℂ) : Matrix D D ℂ)) x x =
      if b = x then Cm x a else 0 := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hb : b = x <;> simp [Matrix.single_apply, hb]
    · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  rw [Finset.sum_ite_eq]
  simp

private lemma psi0_kraus (W : ι → Matrix D D ℂ) (a b : D) :
    (Matrix.of fun s t => ((Fintype.card ι : ℂ))⁻¹ * (W s * Matrix.single a b 1 * (W t)ᴴ).trace) =
      ∑ y, K0D W y * Matrix.single a b (1 : ℂ) * (K0D W y)ᴴ := by
  ext s t
  rw [Matrix.of_apply, Matrix.sum_apply]
  simp_rw [single_conj_apply (X := D)]
  rw [trace_mul_single'', mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [K0D, conjTranspose_apply, star_mul']
  rw [← sN_sq (ι := ι)]
  ring

private lemma dc_kraus (W : ι → Matrix D D ℂ) (F G : Matrix D D ℂ) (hFh : Fᴴ = F)
    (hG : 1 - F * F = Gᴴ * G) (a b : D) :
    dampedChannel W F (Matrix.single a b 1) =
      ∑ x, KrD W F G x * Matrix.single a b (1 : ℂ) * (KrD W F G x)ᴴ := by
  ext s t
  rw [Matrix.sum_apply]
  simp_rw [single_conj_apply (X := D)]
  unfold dampedChannel
  rw [Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [KrD]
  have e1 : (W s * F * Matrix.single a b 1 * F * (W t)ᴴ).trace =
      ∑ y, (W s * F) y a * star ((W t * F) y b) := by
    rw [show W s * F * Matrix.single a b 1 * F * (W t)ᴴ =
      (W s * F) * Matrix.single a b 1 * (F * (W t)ᴴ) by simp only [mul_assoc],
      trace_mul_single'', mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_comm]
    congr 1
    have : F * (W t)ᴴ = (W t * F)ᴴ := by rw [conjTranspose_mul, hFh]
    rw [this, conjTranspose_apply]
  have e2 : ((1 - F * F) * Matrix.single a b 1).trace = ∑ y, G y a * star (G y b) := by
    rw [show (1 - F * F) * Matrix.single a b 1 = (1 - F * F) * Matrix.single a b 1 * 1 by rw [mul_one],
      trace_mul_single'', one_mul, hG, mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [conjTranspose_apply, mul_comm]
  rw [e1, e2]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [star_mul', ← sN_sq (ι := ι)]
    ring
  · by_cases hij : s = t
    · subst hij
      rw [if_pos rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single s]
      · simp only [if_true, star_mul']
        rw [← sN_sq (ι := ι)]; ring
      · intro i0 _ hi0; simp [Ne.symm hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hij]
      symm
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun i0 _ => ?_))
      by_cases h1 : s = i0
      · subst h1; simp [hij, Ne.symm hij]
      · simp [h1]

private lemma K0D_complete [Nonempty ι] (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1) :
    ∑ y, (K0D W y)ᴴ * K0D W y = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [mul_apply, conjTranspose_apply, K0D, star_mul']
  have h : ∀ s, ∑ y, star (W s y a) * W s y b = (1 : Matrix D D ℂ) a b := by
    intro s
    rw [← hW s, mul_apply]
    rfl
  calc ∑ y, ∑ s, star (sN ι) * star (W s y a) * (sN ι * W s y b)
      = ∑ s, (sN ι * star (sN ι)) * ∑ y, star (W s y a) * W s y b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring
    _ = (1 : Matrix D D ℂ) a b := by
        simp_rw [h, sN_sq (ι := ι)]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        field_simp

private lemma KrD_inl (W : ι → Matrix D D ℂ) (F G : Matrix D D ℂ) (y : D) :
    KrD W F G (Sum.inl y) = K0D W y * F := by
  ext s a
  simp only [KrD, K0D, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

private lemma KrD_complete [Nonempty ι] (W : ι → Matrix D D ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1)
    (F G : Matrix D D ℂ) (hFh : Fᴴ = F) (hG : 1 - F * F = Gᴴ * G) :
    ∑ x, (KrD W F G x)ᴴ * KrD W F G x = 1 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ y, (KrD W F G (Sum.inl y))ᴴ * KrD W F G (Sum.inl y) = F * F := by
    simp_rw [KrD_inl, conjTranspose_mul, hFh]
    have : ∀ y, F * (K0D W y)ᴴ * (K0D W y * F) = F * ((K0D W y)ᴴ * K0D W y) * F := by
      intro y; simp only [Matrix.mul_assoc]
    simp_rw [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, K0D_complete W hW, mul_one]
  have h2 : ∑ p : D × ι, (KrD W F G (Sum.inr p))ᴴ * KrD W F G (Sum.inr p) = Gᴴ * G := by
    ext a b
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [KrD, mul_apply, conjTranspose_apply]
    calc ∑ y, ∑ s0, ∑ s, star (if s = s0 then sN ι * G y a else 0) * (if s = s0 then sN ι * G y b else 0)
        = ∑ y, ∑ s0 : ι, (sN ι * star (sN ι)) * (star (G y a) * G y b) := by
          refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun s0 _ => ?_))
          rw [Finset.sum_eq_single s0]
          · simp only [if_true, star_mul']; ring
          · intro s _ hs; simp [hs]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ y, star (G y a) * G y b := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sN_sq (ι := ι), ← mul_assoc]
          have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          field_simp
  rw [h1, h2, ← hG]
  abel

end KrausGen

section Bell

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]

private lemma vn2_add_le {α : Type*} [Fintype α] (x y : α → ℂ) :
    Real.sqrt (vn2 (x + y)) ≤ Real.sqrt (vn2 x) + Real.sqrt (vn2 y) := by
  have h : ∀ z : α → ℂ, Real.sqrt (vn2 z) = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ α)‖ := by
    intro z; rw [EuclideanSpace.norm_eq]; rfl
  rw [h, h, h]
  have := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ α) (WithLp.toLp 2 y)
  rwa [← WithLp.toLp_add] at this

private lemma bell_kron_apply (X Y : Matrix D D ℂ) (a : D × D) :
    ((X ⊗ₖ Y) *ᵥ bellVec D) a = sN D * ∑ j, X a.1 j * Y a.2 j := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, bellVec, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp only [if_true, sN]; ring
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma vn2_bell_kron (X Y : Matrix D D ℂ) :
    vn2 ((X ⊗ₖ Y) *ᵥ bellVec D) = ((Fintype.card D : ℝ))⁻¹ * ∑ a1, ∑ a2, ‖∑ j, X a1 j * Y a2 j‖ ^ 2 := by
  unfold vn2
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a1 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a2 _ => ?_)
  rw [bell_kron_apply, norm_mul, mul_pow]
  congr 1
  have h1 : ‖sN D‖ ^ 2 = ((Fintype.card D : ℝ))⁻¹ := by
    unfold sN
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h1

private lemma vn2_bell : vn2 (bellVec D) = 1 := by
  have h := vn2_bell_kron (1 : Matrix D D ℂ) 1
  rw [one_kronecker_one, one_mulVec] at h
  rw [h]
  have : ∀ a1 a2 : D, ‖∑ j, (1 : Matrix D D ℂ) a1 j * (1 : Matrix D D ℂ) a2 j‖ ^ 2 = if a1 = a2 then 1 else 0 := by
    intro a1 a2
    rw [Finset.sum_eq_single a1]
    · by_cases h : a1 = a2
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro c _ hc; simp [one_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [this]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private lemma vn2_contract (F : Matrix D D ℂ) (hFh : F.IsHermitian) (h1FF : (1 - F * F).PosSemidef)
    (c : D → ℂ) : vn2 (F *ᵥ c) ≤ vn2 c := by
  have e1 : ((vn2 (F *ᵥ c) : ℝ) : ℂ) = star c ⬝ᵥ ((F * F) *ᵥ c) := by
    rw [vn2_eq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    congr 2
    rw [← star_eq_conjTranspose]; exact congrArg (· * F) hFh.eq
  have e2 := h1FF.dotProduct_mulVec_nonneg c
  rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, ← e1, ← vn2_eq_dot] at e2
  have e3 : (0 : ℂ) ≤ ((vn2 c - vn2 (F *ᵥ c) : ℝ) : ℂ) := by push_cast; exact e2
  have := Complex.zero_le_real.mp e3
  linarith

private lemma w_sub_bound (F R : Matrix D D ℂ) (hR : R.PosSemidef) (hFh : F.IsHermitian)
    (h1FF : (1 - F * F).PosSemidef) (hF1 : F * (1 + R) = 1) (hF2 : (1 + R) * F = 1) :
    Real.sqrt (vn2 ((F ⊗ₖ F) *ᵥ bellVec D - bellVec D)) ≤
      2 * Real.sqrt (((Fintype.card D : ℝ))⁻¹ * (R.trace).re) := by
  set Dn : ℝ := (Fintype.card D : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast Fintype.card_pos
  -- decomposition
  have hdec : (F ⊗ₖ F) *ᵥ bellVec D - bellVec D =
      ((F - 1) ⊗ₖ F) *ᵥ bellVec D + ((1 : Matrix D D ℂ) ⊗ₖ (F - 1)) *ᵥ bellVec D := by
    have hk : F ⊗ₖ F - (1 : Matrix D D ℂ) ⊗ₖ (1 : Matrix D D ℂ) = (F - 1) ⊗ₖ F + (1 : Matrix D D ℂ) ⊗ₖ (F - 1) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
      ring
    rw [← add_mulVec, ← hk, sub_mulVec, one_kronecker_one, one_mulVec]
  -- the HS quantity
  set S : ℝ := ∑ a, ∑ j, ‖(F - 1) a j‖ ^ 2 with hS
  have hT1 : vn2 (((F - 1) ⊗ₖ F) *ᵥ bellVec D) ≤ Dn⁻¹ * S := by
    rw [vn2_bell_kron]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum (fun a1 _ => ?_)
    have := vn2_contract F hFh h1FF (fun j => (F - 1) a1 j)
    unfold vn2 at this
    simp only [mulVec, dotProduct] at this
    calc ∑ a2, ‖∑ j, (F - 1) a1 j * F a2 j‖ ^ 2 = ∑ a2, ‖∑ j, F a2 j * (F - 1) a1 j‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a2 _ => ?_)
          congr 2
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ ≤ ∑ j, ‖(F - 1) a1 j‖ ^ 2 := this
  have hT2 : vn2 (((1 : Matrix D D ℂ) ⊗ₖ (F - 1)) *ᵥ bellVec D) = Dn⁻¹ * S := by
    rw [vn2_bell_kron, hS, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun a2 _ => Finset.sum_congr rfl (fun a1 _ => ?_))
    rw [Finset.sum_eq_single a1]
    · simp
    · intro c _ hc; simp [one_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- S ≤ Tr R
  have hSR : S ≤ (R.trace).re := by
    have e1 : (F - 1)ᴴ * (F - 1) = F * (R * R) * F := by
      have h1 : 1 - F = F * R := by
        have := hF1; rw [Matrix.mul_add, Matrix.mul_one] at this
        rw [← this]; abel
      have h2 : 1 - F = R * F := by
        have := hF2; rw [Matrix.add_mul, Matrix.one_mul] at this
        rw [← this]; abel
      rw [conjTranspose_sub, hFh.eq, conjTranspose_one]
      calc (F - 1) * (F - 1) = (1 - F) * (1 - F) := by noncomm_ring
        _ = (F * R) * (R * F) := by rw [← h1, ← h2]
        _ = F * (R * R) * F := by simp only [Matrix.mul_assoc]
    have e2 : R - F * (R * R) * F = F * (R + R * R + R * R * R) * F := by
      have : F * (R + R * R + R * R * R) * F = (F * (1 + R)) * R * ((1 + R) * F) - F * (R * R) * F := by
        noncomm_ring
      rw [this, hF1, hF2]; noncomm_ring
    have hpsd : (F * (R + R * R + R * R * R) * F).PosSemidef := by
      have hR2 : (R * R).PosSemidef := by
        have := posSemidef_conjTranspose_mul_self R; rwa [hR.1.eq] at this
      have hR3 : (R * R * R).PosSemidef := by
        have := hR.conjTranspose_mul_mul_same R; rwa [hR.1.eq] at this
      have := ((hR.add hR2).add hR3).conjTranspose_mul_mul_same F
      rwa [hFh.eq] at this
    have hS' : (S : ℂ) = ((F - 1)ᴴ * (F - 1)).trace := by
      rw [hS, Matrix.trace]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [diag_apply, mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have htr := hpsd.trace_nonneg
    rw [← e2, Matrix.trace_sub, ← e1, ← hS'] at htr
    have := Complex.nonneg_iff.mp htr
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [this.1]
  have hS0 : 0 ≤ S := by positivity
  rw [hdec]
  refine (vn2_add_le _ _).trans ?_
  have h1 : Real.sqrt (vn2 (((F - 1) ⊗ₖ F) *ᵥ bellVec D)) ≤ Real.sqrt (Dn⁻¹ * (R.trace).re) :=
    Real.sqrt_le_sqrt (hT1.trans (mul_le_mul_of_nonneg_left hSR (by positivity)))
  have h2 : Real.sqrt (vn2 (((1 : Matrix D D ℂ) ⊗ₖ (F - 1)) *ᵥ bellVec D)) ≤ Real.sqrt (Dn⁻¹ * (R.trace).re) :=
    Real.sqrt_le_sqrt (hT2.le.trans (mul_le_mul_of_nonneg_left hSR (by positivity)))
  linarith

end Bell

section RenyiGen

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spec_eig (Z : Matrix n n ℂ) (hZ : Z.IsHermitian) :
    spec Z = (Finset.univ : Finset n).val.map hZ.eigenvalues := by
  unfold spec
  rw [hZ.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  refine Multiset.map_congr rfl (fun i _ => ?_)
  simp

private lemma renyi_eig (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (p : ℝ) (hp : 0 < p) (hp1 : p ≠ 1) :
    renyi (ENNReal.ofReal p) Z = (1 - p)⁻¹ * Real.log (∑ i, hZ.1.eigenvalues i ^ p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1' : ENNReal.ofReal p ≠ 1 := by
    intro h; apply hp1
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one] at this; exact this
  unfold renyi
  rw [if_neg hp0, if_neg hp1', if_neg hpT, ENNReal.toReal_ofReal hp.le, spec_eig Z hZ.1,
    Multiset.filter_map, Multiset.map_map]
  congr 2
  show (Finset.univ.filter (fun i => 0 < hZ.1.eigenvalues i)).sum (fun i => hZ.1.eigenvalues i ^ p) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · rfl
  · have h2 := hZ.eigenvalues_nonneg i
    have : hZ.1.eigenvalues i = 0 := by push Not at h; linarith
    rw [this, Real.zero_rpow hp.ne']

private lemma renyi_eig_one (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) :
    renyi (ENNReal.ofReal 1) Z = ∑ i, Real.negMulLog (hZ.1.eigenvalues i) := by
  unfold renyi
  rw [ENNReal.ofReal_one, if_neg one_ne_zero, if_pos rfl]
  unfold vonNeumann
  rw [spec_eig Z hZ.1, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private lemma renyi_eig_top (Z : Matrix n n ℂ) : renyi ⊤ Z = - Real.log ‖Z‖ := by
  unfold renyi
  rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM]

private lemma log_jensen (T : Finset n) (w x : n → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) (hw1 : ∑ i ∈ T, w i = 1)
    (hx : ∀ i ∈ T, 0 < x i) : ∑ i ∈ T, w i * Real.log (x i) ≤ Real.log (∑ i ∈ T, w i * x i) := by
  have h := Real.geom_mean_le_arith_mean_weighted T w x hw hw1 (fun i hi => (hx i hi).le)
  have hpos : 0 < ∏ i ∈ T, x i ^ w i := Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (hx i hi) _)
  have := Real.log_le_log hpos h
  rw [Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hx i hi) _).ne')] at this
  calc ∑ i ∈ T, w i * Real.log (x i) = ∑ i ∈ T, Real.log (x i ^ w i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Real.log_rpow (hx i hi)]
    _ ≤ _ := this

private lemma H_mono (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (q p : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) :
    (if p = 1 then ∑ i, Real.negMulLog (lam i) else (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p)) ≤
      (1 - q)⁻¹ * Real.log (∑ i, lam i ^ q) := by
  set T := Finset.univ.filter (fun i => 0 < lam i) with hT
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have hsumT : ∀ r : ℝ, 0 < r → ∑ i, lam i ^ r = ∑ i ∈ T, lam i * lam i ^ (r - 1) := by
    intro r hr
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < lam i)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < lam i), lam i ^ r = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have h1 := (Finset.mem_filter.mp hi).2
      have : lam i = 0 := by have := h0 i; push Not at h1; linarith
      rw [this, Real.zero_rpow hr.ne']
    rw [hz, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
    rw [Real.rpow_sub_one hi'.ne']; field_simp
  have hT1 : ∑ i ∈ T, lam i = 1 := by
    rw [hT, Finset.sum_filter, ← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have := h0 i; push Not at hi; linarith
  have hTw : ∀ i ∈ T, 0 ≤ lam i := fun i _ => h0 i
  have hTpos : ∀ i ∈ T, 0 < lam i := fun i hi => (Finset.mem_filter.mp hi).2
  have hvN : ∑ i, Real.negMulLog (lam i) = - ∑ i ∈ T, lam i * Real.log (lam i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < lam i)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < lam i), Real.negMulLog (lam i) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have h1 := (Finset.mem_filter.mp hi).2
      have : lam i = 0 := by have := h0 i; push Not at h1; linarith
      rw [this]; simp
    rw [hz, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.negMulLog]; ring
  -- log-Jensen: Σ_T λ log λ^(r-1) ≤ log Σ_T λ λ^(r-1)
  have hLJ : ∀ r : ℝ, (r - 1) * ∑ i ∈ T, lam i * Real.log (lam i) ≤
      Real.log (∑ i ∈ T, lam i * lam i ^ (r - 1)) := by
    intro r
    have := log_jensen T lam (fun i => lam i ^ (r - 1)) hTw hT1
      (fun i hi => Real.rpow_pos_of_pos (hTpos i hi) _)
    refine le_trans (le_of_eq ?_) this
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Real.log_rpow (hTpos i hi)]; ring
  have hq_vN : ∑ i, Real.negMulLog (lam i) ≤ (1 - q)⁻¹ * Real.log (∑ i, lam i ^ q) := by
    rw [hvN, hsumT q hq]
    have := hLJ q
    have hc : 0 < (1 - q)⁻¹ := inv_pos.mpr (by linarith)
    have e : - ∑ i ∈ T, lam i * Real.log (lam i) = (1 - q)⁻¹ * ((q - 1) * ∑ i ∈ T, lam i * Real.log (lam i)) := by
      have : (1 - q) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this hc.le
  by_cases hp1 : p = 1
  · rw [if_pos hp1]; exact hq_vN
  rw [if_neg hp1]
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · -- q ≤ p < 1
    rcases eq_or_lt_of_le hqp with heq | hqp'
    · rw [heq]
    rw [hsumT p hp, hsumT q hq]
    set r := q - 1 with hr
    set s' := p - 1 with hs'
    have hr0 : r < 0 := by linarith
    have hs0 : s' < 0 := by linarith
    have hrs : r < s' := by linarith
    have ha : 1 ≤ r / s' := by rw [le_div_iff_of_neg hs0]; linarith
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow T lam (fun i => lam i ^ s') hTw hT1
      (fun i hi => Real.rpow_nonneg (h0 i) _) ha
    have e1 : ∑ i ∈ T, lam i * (lam i ^ s') ^ (r / s') = ∑ i ∈ T, lam i * lam i ^ r := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [← Real.rpow_mul (h0 i), mul_div_cancel₀ _ hs0.ne]
    rw [e1] at hJ
    set A := ∑ i ∈ T, lam i * lam i ^ s' with hA
    set B := ∑ i ∈ T, lam i * lam i ^ r with hB
    have hApos : 0 < A := by
      obtain ⟨i, hi⟩ : T.Nonempty := by
        by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne] at hT1; simp at hT1
      exact lt_of_lt_of_le (mul_pos (hTpos i hi) (Real.rpow_pos_of_pos (hTpos i hi) _))
        (Finset.single_le_sum (f := fun i => lam i * lam i ^ s')
          (fun j hj => mul_nonneg (h0 j) (Real.rpow_nonneg (h0 j) _)) hi)
    have hBpos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hApos _) hJ
    have hlog : (r / s') * Real.log A ≤ Real.log B := by
      rw [← Real.log_rpow hApos]; exact Real.log_le_log (Real.rpow_pos_of_pos hApos _) hJ
    -- (1 - p)⁻¹ log A ≤ (1 - q)⁻¹ log B
    have e2 : (1 - p)⁻¹ = (-s')⁻¹ := by rw [hs']; ring_nf
    have e3 : (1 - q)⁻¹ = (-r)⁻¹ := by rw [hr]; ring_nf
    rw [e2, e3]
    have h1' : 0 < -s' := by linarith
    have h2' : 0 < -r := by linarith
    rw [inv_mul_le_iff₀ h1']
    have : -s' * ((-r)⁻¹ * Real.log B) = (s' / r) * Real.log B := by field_simp
    rw [this]
    have hsr : 0 < s' / r := div_pos_of_neg_of_neg hs0 hr0
    have hone : (s' / r) * (r / s') = 1 := by
      rw [div_mul_div_comm, mul_comm s' r]; exact div_self (mul_ne_zero hr0.ne hs0.ne)
    calc Real.log A = (s' / r) * ((r / s') * Real.log A) := by rw [← mul_assoc, hone, one_mul]
      _ ≤ (s' / r) * Real.log B := mul_le_mul_of_nonneg_left hlog hsr.le
  · -- p > 1
    refine le_trans ?_ hq_vN
    rw [hvN, hsumT p hp]
    have := hLJ p
    have hc : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have e : - ∑ i ∈ T, lam i * Real.log (lam i) = (1 - p)⁻¹ * ((p - 1) * ∑ i ∈ T, lam i * Real.log (lam i)) := by
      have : (1 - p) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonpos_left this hc.le

private lemma powmean_subset (S : Finset n) (z : n → ℝ) (hz : ∀ j, 0 ≤ z j) (q : ℝ) (hq : 0 < q)
    (hq1 : q ≤ 1) : ∑ j ∈ S, z j ^ q ≤ (S.card : ℝ) ^ (1 - q) * (∑ j ∈ S, z j) ^ q := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow S (fun _ => 1 / (S.card : ℝ)) (fun j => z j ^ q)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun j _ => Real.rpow_nonneg (hz j) _) (show 1 ≤ 1 / q by rw [le_div_iff₀ hq]; linarith)
  have e1 : ∑ j ∈ S, 1 / (S.card : ℝ) * (z j ^ q) ^ (1 / q) = 1 / (S.card : ℝ) * ∑ j ∈ S, z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Real.rpow_mul (hz j), mul_one_div_cancel hq.ne', Real.rpow_one]
  rw [e1, ← Finset.mul_sum] at hJ
  have hA : 0 ≤ 1 / (S.card : ℝ) * ∑ j ∈ S, z j ^ q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hz j) _))
  have hJ2 : 1 / (S.card : ℝ) * ∑ j ∈ S, z j ^ q ≤ (1 / (S.card : ℝ) * ∑ j ∈ S, z j) ^ q := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hJ hq.le
    rwa [← Real.rpow_mul hA, one_div_mul_cancel hq.ne', Real.rpow_one] at this
  have hsum0 : 0 ≤ ∑ j ∈ S, z j := Finset.sum_nonneg (fun j _ => hz j)
  rw [Real.mul_rpow (by positivity) hsum0] at hJ2
  have e2 : (S.card : ℝ) ^ (1 - q) = (S.card : ℝ) * (1 / (S.card : ℝ)) ^ q := by
    rw [Real.rpow_sub hc, Real.rpow_one, Real.div_rpow zero_le_one hc.le, Real.one_rpow]; ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hJ2 hc.le
  rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
  calc ∑ j ∈ S, z j ^ q ≤ (S.card : ℝ) * ((1 / (S.card : ℝ)) ^ q * (∑ j ∈ S, z j) ^ q) := this
    _ = _ := by ring

private lemma neg_log_one_sub_le (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : - Real.log (1 - x) ≤ 2 * x := by
  have h1 : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at this
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one h1.ne', div_le_iff₀ h1]; nlinarith
  linarith

private lemma diag_self_eig (Z0 : Matrix n n ℂ) (hZ0 : Z0.IsHermitian) (j : n) :
    ((star (hZ0.eigenvectorUnitary : Matrix n n ℂ) * Z0 * (hZ0.eigenvectorUnitary : Matrix n n ℂ)) j j).re =
      hZ0.eigenvalues j := by
  rw [diag_conj_re Z0 hZ0, Unitary.coe_star_mul_self]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [one_apply, hij]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_diag_conj (Z : Matrix n n ℂ) (V : Matrix n n ℂ) (hV : V ∈ unitary (Matrix n n ℂ)) :
    ∑ j, (star V * Z * V) j j = Z.trace := by
  have : ∑ j, (star V * Z * V) j j = (star V * Z * V).trace := rfl
  rw [this, Matrix.trace_mul_cycle, Unitary.mul_star_self_of_mem hV, Matrix.one_mul]

private lemma diag_conj_nonneg (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (V : Matrix n n ℂ) (j : n) :
    0 ≤ ((star V * Z * V) j j).re := by
  rw [diag_conj_re Z hZ.1]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hZ.eigenvalues_nonneg i) (by positivity))

private lemma diag_conj_le_norm [Nonempty n] (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (V : Matrix n n ℂ)
    (hV : V ∈ unitary (Matrix n n ℂ)) (j : n) : ((star V * Z * V) j j).re ≤ ‖Z‖ := by
  rw [diag_conj_re Z hZ.1]
  have hM : star (hZ.1.eigenvectorUnitary : Matrix n n ℂ) * V ∈ unitary (Matrix n n ℂ) :=
    Submonoid.mul_mem _ (Unitary.star_mem (hZ.1.eigenvectorUnitary).2) hV
  have hle : ∀ i, hZ.1.eigenvalues i ≤ ‖Z‖ := by
    intro i
    have hmem := hZ.1.eigenvalues_mem_spectrum_real i
    have h1 := spectrum.norm_le_norm_of_mem (𝕜 := ℝ) hmem
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  calc ∑ i, hZ.1.eigenvalues i * ‖(star (hZ.1.eigenvectorUnitary : Matrix n n ℂ) * V) i j‖ ^ 2
      ≤ ∑ i, ‖Z‖ * ‖(star (hZ.1.eigenvectorUnitary : Matrix n n ℂ) * V) i j‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hle i) (by positivity))
    _ = ‖Z‖ := by rw [← Finset.mul_sum, unitary_col_sum _ hM j, mul_one]

private lemma norm_le_max_eig [Nonempty n] (Z0 : Matrix n n ℂ) (hZ0 : Z0.PosSemidef) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, hZ0.1.eigenvalues i ≤ c) : ‖Z0‖ ≤ c := by
  have h0 : 0 ≤ Z0 := Matrix.nonneg_iff_posSemidef.mpr hZ0
  rw [CStarAlgebra.norm_le_iff_le_algebraMap Z0 hc h0,
    le_algebraMap_iff_spectrum_le (ha := hZ0.1), hZ0.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact h i

set_option maxHeartbeats 1000000 in
private lemma b4_part1 [Nonempty n] (Z Z0 : Matrix n n ℂ) (hZ : Z.PosSemidef) (hZtr : Z.trace = 1)
    (hZ0 : Z0.PosSemidef) (η r Nn p0 : ℝ) (ℓ : ℕ) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hNn : 0 < Nn)
    (hηN : η * Nn ≤ 1 / 2) (hp0 : 0 < p0) (hr1 : 1 ≤ r)
    (hcard_pos : ((Finset.univ.filter (fun j => 0 < hZ0.1.eigenvalues j)).card : ℝ) ≤ r)
    (hcard_all : (Fintype.card n : ℝ) ≤ 2 ^ ℓ * r)
    (hZ0n : 1 / Nn ≤ ‖Z0‖)
    (hA : ∀ T : Finset n, ∑ j ∈ T, (hZ0.1.eigenvalues j -
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re) ≤ η / 2)
    (hB : ∑ j ∈ Finset.univ.filter (fun j => hZ0.1.eigenvalues j = 0),
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re ≤ η) :
    (∀ p : ℝ, p0 ≤ p → p ≤ 2 → renyi (ENNReal.ofReal p) Z ≤ Real.log r + 2 * 2 ^ ℓ * η ^ (min p0 (1 / 2))) := by
  set V : Matrix n n ℂ := (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  have hV : V ∈ unitary (Matrix n n ℂ) := (hZ0.1.eigenvectorUnitary).2
  set μ := hZ0.1.eigenvalues with hμ
  set lam := hZ.1.eigenvalues with hlam
  set z : n → ℝ := fun j => ((star V * Z * V) j j).re with hz
  have hz0 : ∀ j, 0 ≤ z j := fun j => diag_conj_nonneg Z hZ V j
  have hzsum : ∑ j, z j = 1 := by
    have := sum_diag_conj Z V hV
    rw [hZtr] at this
    have h' := congrArg Complex.re this
    rw [Complex.re_sum] at h'
    simpa using h'
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hZ.eigenvalues_nonneg i
  have hlam1 : ∑ i, lam i = 1 := by
    have := hZ.1.trace_eq_sum_eigenvalues
    rw [hZtr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; try push_cast; try rfl
    exact_mod_cast h'
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => hZ0.eigenvalues_nonneg j
  obtain ⟨js, hjs⟩ := Finite.exists_max μ
  have hZ0le : ‖Z0‖ ≤ μ js := norm_le_max_eig Z0 hZ0 (μ js) (hμ0 js) hjs
  have hμs : 1 / Nn ≤ μ js := hZ0n.trans hZ0le
  have hμspos : 0 < μ js := lt_of_lt_of_le (by positivity) hμs
  have hηs : η / 2 < μ js := by
    have : η / 2 < 1 / Nn := by
      rw [lt_div_iff₀ hNn]; linarith
    linarith
  intro p hpp hp2
  set q := min p0 (1 / 2) with hqdef
  have hq0 : 0 < q := lt_min hp0 (by norm_num)
  have hq12 : q ≤ 1 / 2 := min_le_right _ _
  have hq1 : q < 1 := by linarith
  have hqp : q ≤ p := (min_le_left _ _).trans hpp
  have hp : 0 < p := lt_of_lt_of_le hq0 hqp
  have hR : renyi (ENNReal.ofReal p) Z =
      (if p = 1 then ∑ i, Real.negMulLog (lam i) else (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p)) := by
    by_cases hp1 : p = 1
    · rw [if_pos hp1, hp1]; exact renyi_eig_one Z hZ
    · rw [if_neg hp1]; exact renyi_eig Z hZ p hp hp1
  rw [hR]
  refine (H_mono lam hlam0 hlam1 q p hq0 hq1 hqp).trans ?_
  -- bound Σ lam^q
  have hJ : ∑ i, lam i ^ q ≤ ∑ j, z j ^ q :=
    jensen_concave Z hZ V hV (fun x => x ^ q) (Real.concaveOn_rpow hq0.le hq1.le)
  set T1 := Finset.univ.filter (fun j => 0 < μ j) with hT1
  set T0 := Finset.univ.filter (fun j => μ j = 0) with hT0
  have hsplit : ∑ j, z j ^ q = ∑ j ∈ T1, z j ^ q + ∑ j ∈ T0, z j ^ q := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < μ j)]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT0]
    constructor
    · intro h; have := hμ0 j; push Not at h; linarith
    · intro h; rw [h]; exact lt_irrefl 0
  have h1 : ∑ j ∈ T1, z j ^ q ≤ r ^ (1 - q) := by
    refine (powmean_subset T1 z hz0 q hq0 hq1.le).trans ?_
    have hs1 : ∑ j ∈ T1, z j ≤ 1 := by
      rw [← hzsum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hz0 j)
    have hs0 : 0 ≤ ∑ j ∈ T1, z j := Finset.sum_nonneg (fun j _ => hz0 j)
    have e1 : (∑ j ∈ T1, z j) ^ q ≤ 1 := Real.rpow_le_one hs0 hs1 hq0.le
    have e2 : (T1.card : ℝ) ^ (1 - q) ≤ r ^ (1 - q) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_pos (by linarith)
    calc (T1.card : ℝ) ^ (1 - q) * (∑ j ∈ T1, z j) ^ q ≤ r ^ (1 - q) * 1 :=
          mul_le_mul e2 e1 (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg (by linarith) _)
      _ = r ^ (1 - q) := mul_one _
  have h0 : ∑ j ∈ T0, z j ^ q ≤ 2 ^ ℓ * r ^ (1 - q) * η ^ q := by
    refine (powmean_subset T0 z hz0 q hq0 hq1.le).trans ?_
    have hs0 : 0 ≤ ∑ j ∈ T0, z j := Finset.sum_nonneg (fun j _ => hz0 j)
    have e1 : (∑ j ∈ T0, z j) ^ q ≤ η ^ q := Real.rpow_le_rpow hs0 hB hq0.le
    have hc0 : (T0.card : ℝ) ≤ 2 ^ ℓ * r := by
      refine le_trans ?_ hcard_all
      exact_mod_cast Finset.card_le_univ T0
    have e2 : (T0.card : ℝ) ^ (1 - q) ≤ 2 ^ ℓ * r ^ (1 - q) := by
      calc (T0.card : ℝ) ^ (1 - q) ≤ (2 ^ ℓ * r) ^ (1 - q) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hc0 (by linarith)
        _ = (2 ^ ℓ : ℝ) ^ (1 - q) * r ^ (1 - q) := Real.mul_rpow (by positivity) (by linarith)
        _ ≤ 2 ^ ℓ * r ^ (1 - q) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
            have h2 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
            calc (2 ^ ℓ : ℝ) ^ (1 - q) ≤ (2 ^ ℓ : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
              _ = 2 ^ ℓ := Real.rpow_one _
    calc (T0.card : ℝ) ^ (1 - q) * (∑ j ∈ T0, z j) ^ q ≤ (2 ^ ℓ * r ^ (1 - q)) * η ^ q :=
          mul_le_mul e2 e1 (Real.rpow_nonneg hs0 _) (by positivity)
      _ = _ := rfl
  have hsum_le : ∑ i, lam i ^ q ≤ r ^ (1 - q) * (1 + 2 ^ ℓ * η ^ q) := by
    rw [mul_add, mul_one]
    calc ∑ i, lam i ^ q ≤ ∑ j, z j ^ q := hJ
      _ ≤ r ^ (1 - q) + 2 ^ ℓ * r ^ (1 - q) * η ^ q := by rw [hsplit]; linarith
      _ = r ^ (1 - q) + r ^ (1 - q) * (2 ^ ℓ * η ^ q) := by ring
  have hpos : 0 < ∑ i, lam i ^ q := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < lam i := by
      by_contra hcon; push Not at hcon
      have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
      linarith
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi q) (Finset.single_le_sum
      (f := fun i => lam i ^ q) (fun j _ => Real.rpow_nonneg (hlam0 j) _) (Finset.mem_univ i))
  have hr0 : 0 < r := by linarith
  have hx0 : 0 ≤ 2 ^ ℓ * η ^ q := by positivity
  have hlog := Real.log_le_log hpos hsum_le
  rw [Real.log_mul (Real.rpow_pos_of_pos hr0 _).ne' (by positivity), Real.log_rpow hr0] at hlog
  have hc : 0 < (1 - q)⁻¹ := inv_pos.mpr (by linarith)
  have hc2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hl1 : Real.log (1 + 2 ^ ℓ * η ^ q) ≤ 2 ^ ℓ * η ^ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 ^ ℓ * η ^ q by positivity)
    linarith
  have hl0 : 0 ≤ Real.log (1 + 2 ^ ℓ * η ^ q) := Real.log_nonneg (by linarith)
  calc (1 - q)⁻¹ * Real.log (∑ i, lam i ^ q)
      ≤ (1 - q)⁻¹ * ((1 - q) * Real.log r + Real.log (1 + 2 ^ ℓ * η ^ q)) :=
        mul_le_mul_of_nonneg_left hlog hc.le
    _ = Real.log r + (1 - q)⁻¹ * Real.log (1 + 2 ^ ℓ * η ^ q) := by
        have : (1 - q) ≠ 0 := by linarith
        field_simp
    _ ≤ Real.log r + 2 * (2 ^ ℓ * η ^ q) := by
        have := mul_le_mul hc2 hl1 hl0 (by norm_num)
        linarith
    _ = Real.log r + 2 * 2 ^ ℓ * η ^ min p0 (1 / 2) := by ring

set_option maxHeartbeats 1000000 in
private lemma b4_part2 [Nonempty n] (Z Z0 : Matrix n n ℂ) (hZ : Z.PosSemidef) (hZtr : Z.trace = 1)
    (hZ0 : Z0.PosSemidef) (η r Nn p0 : ℝ) (ℓ : ℕ) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hNn : 0 < Nn)
    (hηN : η * Nn ≤ 1 / 2) (hp0 : 0 < p0) (hr1 : 1 ≤ r)
    (hcard_pos : ((Finset.univ.filter (fun j => 0 < hZ0.1.eigenvalues j)).card : ℝ) ≤ r)
    (hcard_all : (Fintype.card n : ℝ) ≤ 2 ^ ℓ * r)
    (hZ0n : 1 / Nn ≤ ‖Z0‖)
    (hA : ∀ T : Finset n, ∑ j ∈ T, (hZ0.1.eigenvalues j -
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re) ≤ η / 2)
    (hB : ∑ j ∈ Finset.univ.filter (fun j => hZ0.1.eigenvalues j = 0),
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re ≤ η) :
    (∀ p : ℝ, 2 ≤ p → renyi (ENNReal.ofReal p) Z ≤ renyi (ENNReal.ofReal p) Z0 + 4 * η * Nn) := by
  set V : Matrix n n ℂ := (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  have hV : V ∈ unitary (Matrix n n ℂ) := (hZ0.1.eigenvectorUnitary).2
  set μ := hZ0.1.eigenvalues with hμ
  set lam := hZ.1.eigenvalues with hlam
  set z : n → ℝ := fun j => ((star V * Z * V) j j).re with hz
  have hz0 : ∀ j, 0 ≤ z j := fun j => diag_conj_nonneg Z hZ V j
  have hzsum : ∑ j, z j = 1 := by
    have := sum_diag_conj Z V hV
    rw [hZtr] at this
    have h' := congrArg Complex.re this
    rw [Complex.re_sum] at h'
    simpa using h'
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hZ.eigenvalues_nonneg i
  have hlam1 : ∑ i, lam i = 1 := by
    have := hZ.1.trace_eq_sum_eigenvalues
    rw [hZtr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; try push_cast; try rfl
    exact_mod_cast h'
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => hZ0.eigenvalues_nonneg j
  obtain ⟨js, hjs⟩ := Finite.exists_max μ
  have hZ0le : ‖Z0‖ ≤ μ js := norm_le_max_eig Z0 hZ0 (μ js) (hμ0 js) hjs
  have hμs : 1 / Nn ≤ μ js := hZ0n.trans hZ0le
  have hμspos : 0 < μ js := lt_of_lt_of_le (by positivity) hμs
  have hηs : η / 2 < μ js := by
    have : η / 2 < 1 / Nn := by
      rw [lt_div_iff₀ hNn]; linarith
    linarith
  intro p hp2
  have hp : 0 < p := by linarith
  have hp1 : p ≠ 1 := by linarith
  rw [renyi_eig Z hZ p hp hp1, renyi_eig Z0 hZ0 p hp hp1]
  have hJ : ∑ j, z j ^ p ≤ ∑ i, lam i ^ p :=
    jensen_convex Z hZ V hV (fun x => x ^ p) (convexOn_rpow (by linarith))
  set m : n → ℝ := fun j => min (z j) (μ j) with hm
  set d : n → ℝ := fun j => max (μ j - z j) 0 with hd
  have hm0 : ∀ j, 0 ≤ m j := fun j => le_min (hz0 j) (hμ0 j)
  have hd0 : ∀ j, 0 ≤ d j := fun j => le_max_right _ _
  have hμmd : ∀ j, μ j = m j + d j := by
    intro j; simp only [hm, hd]
    rcases le_total (z j) (μ j) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hdsum : ∑ j, d j ≤ η / 2 := by
    have := hA (Finset.univ.filter (fun j => z j < μ j))
    refine le_trans (le_of_eq ?_) this
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hd]
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by push Not at h; linarith)
  have hp1' : (1 : ℝ) ≤ p := by linarith
  have hMink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := m) (g := d) hp1'
    (fun j _ => hm0 j) (fun j _ => hd0 j)
  have hμeq : ∑ j, μ j ^ p = ∑ j, (m j + d j) ^ p :=
    Finset.sum_congr rfl (fun j _ => by rw [hμmd j])
  rw [← hμeq] at hMink
  -- ℓ^p norm of d ≤ ℓ^1 norm
  have hdp : (∑ j, d j ^ p) ^ (1 / p) ≤ ∑ j, d j := by
    set S := ∑ j, d j with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hd0 j)
    have hle : ∑ j, d j ^ p ≤ S ^ p := by
      calc ∑ j, d j ^ p = ∑ j, d j * d j ^ (p - 1) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rcases (hd0 j).lt_or_eq with h | h
            · rw [Real.rpow_sub_one h.ne']; field_simp
            · rw [← h, Real.zero_rpow hp.ne', zero_mul]
        _ ≤ ∑ j, d j * S ^ (p - 1) := by
            refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hd0 j))
            exact Real.rpow_le_rpow (hd0 j) (Finset.single_le_sum (f := d) (fun i _ => hd0 i)
              (Finset.mem_univ j)) (by linarith)
        _ = S * S ^ (p - 1) := by rw [← Finset.sum_mul]
        _ = S ^ p := by
            rcases hS0.lt_or_eq with h | h
            · rw [Real.rpow_sub_one h.ne']; field_simp
            · rw [← h, Real.zero_rpow hp.ne', zero_mul]
    calc (∑ j, d j ^ p) ^ (1 / p) ≤ (S ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hd0 j) _)) hle (by positivity)
      _ = S := by rw [← Real.rpow_mul hS0, mul_one_div_cancel hp.ne', Real.rpow_one]
  set Mμ := (∑ j, μ j ^ p) ^ (1 / p) with hMμ
  have hMμs : μ js ≤ Mμ := by
    have h1 : μ js ^ p ≤ ∑ j, μ j ^ p := Finset.single_le_sum (f := fun j => μ j ^ p)
      (fun j _ => Real.rpow_nonneg (hμ0 j) _) (Finset.mem_univ js)
    have := Real.rpow_le_rpow (Real.rpow_nonneg (hμ0 js) _) h1 (show 0 ≤ 1 / p by positivity)
    rwa [← Real.rpow_mul (hμ0 js), mul_one_div_cancel hp.ne', Real.rpow_one] at this
  have hMpos : 0 < Mμ := lt_of_lt_of_le hμspos hMμs
  set c := Mμ - η / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hm_ge : c ≤ (∑ j, m j ^ p) ^ (1 / p) := by rw [hc]; linarith
  have hm_sum : c ^ p ≤ ∑ j, m j ^ p := by
    have hS0 : 0 ≤ ∑ j, m j ^ p := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hm0 j) _)
    have := Real.rpow_le_rpow hcpos.le hm_ge hp.le
    rwa [← Real.rpow_mul hS0, one_div_mul_cancel hp.ne', Real.rpow_one] at this
  have hzm : ∑ j, m j ^ p ≤ ∑ j, z j ^ p :=
    Finset.sum_le_sum (fun j _ => Real.rpow_le_rpow (hm0 j) (min_le_left _ _) hp.le)
  have hlamc : c ^ p ≤ ∑ i, lam i ^ p := hm_sum.trans (hzm.trans hJ)
  have hlog1 : p * Real.log c ≤ Real.log (∑ i, lam i ^ p) := by
    rw [← Real.log_rpow hcpos]; exact Real.log_le_log (Real.rpow_pos_of_pos hcpos _) hlamc
  have hsumμ : ∑ j, μ j ^ p = Mμ ^ p := by
    rw [hMμ, ← Real.rpow_mul (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (hμ0 j) _)),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hsumμ, Real.log_rpow hMpos]
  have hneg : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have step1 : (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ (1 - p)⁻¹ * (p * Real.log c) :=
    mul_le_mul_of_nonpos_left hlog1 hneg.le
  -- log c = log Mμ + log (1 - η/(2Mμ))
  have hx : η / (2 * Mμ) ≤ 1 / 2 := by
    have h1 : 1 ≤ Nn * Mμ := by
      have := hμs.trans hMμs
      rw [div_le_iff₀ hNn] at this; linarith
    have h2 : η * 1 ≤ η * (Nn * Mμ) := mul_le_mul_of_nonneg_left h1 hη0.le
    have h3 : η * Nn * Mμ ≤ 1 / 2 * Mμ := mul_le_mul_of_nonneg_right hηN hMpos.le
    have h4 : η ≤ Mμ / 2 := by nlinarith [h2, h3]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx0 : 0 ≤ η / (2 * Mμ) := by positivity
  have hcM : c = Mμ * (1 - η / (2 * Mμ)) := by rw [hc]; field_simp
  have hlogc : Real.log c = Real.log Mμ + Real.log (1 - η / (2 * Mμ)) := by
    rw [hcM, Real.log_mul hMpos.ne' (by linarith)]
  have hnl := neg_log_one_sub_le _ hx0 hx
  have hfrac : p / (p - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hfrac0 : 0 ≤ p / (p - 1) := div_nonneg hp.le (by linarith)
  have hMinv : 1 / Mμ ≤ Nn := by
    rw [div_le_iff₀ hMpos]
    have := hμs.trans hMμs
    rw [div_le_iff₀ hNn] at this; linarith
  have e : (1 - p)⁻¹ * (p * Real.log c) =
      (1 - p)⁻¹ * (p * Real.log Mμ) + (p / (p - 1)) * (- Real.log (1 - η / (2 * Mμ))) := by
    rw [hlogc]
    have : (1 - p) ≠ 0 := by linarith
    have : (p - 1) ≠ 0 := by linarith
    field_simp; ring
  have hbound : (p / (p - 1)) * (- Real.log (1 - η / (2 * Mμ))) ≤ 4 * η * Nn := by
    have hnl0 : 0 ≤ - Real.log (1 - η / (2 * Mμ)) := by
      have : Real.log (1 - η / (2 * Mμ)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    calc (p / (p - 1)) * (- Real.log (1 - η / (2 * Mμ))) ≤ 2 * (2 * (η / (2 * Mμ))) :=
          mul_le_mul hfrac hnl hnl0 (by norm_num)
      _ = 2 * η * (1 / Mμ) := by field_simp
      _ ≤ 2 * η * Nn := mul_le_mul_of_nonneg_left hMinv (by positivity)
      _ ≤ 4 * η * Nn := by have := mul_nonneg hη0.le hNn.le; linarith
  linarith

set_option maxHeartbeats 1000000 in
private lemma b4_part3 [Nonempty n] (Z Z0 : Matrix n n ℂ) (hZ : Z.PosSemidef) (hZtr : Z.trace = 1)
    (hZ0 : Z0.PosSemidef) (η r Nn p0 : ℝ) (ℓ : ℕ) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hNn : 0 < Nn)
    (hηN : η * Nn ≤ 1 / 2) (hp0 : 0 < p0) (hr1 : 1 ≤ r)
    (hcard_pos : ((Finset.univ.filter (fun j => 0 < hZ0.1.eigenvalues j)).card : ℝ) ≤ r)
    (hcard_all : (Fintype.card n : ℝ) ≤ 2 ^ ℓ * r)
    (hZ0n : 1 / Nn ≤ ‖Z0‖)
    (hA : ∀ T : Finset n, ∑ j ∈ T, (hZ0.1.eigenvalues j -
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re) ≤ η / 2)
    (hB : ∑ j ∈ Finset.univ.filter (fun j => hZ0.1.eigenvalues j = 0),
      ((star (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) * Z * (hZ0.1.eigenvectorUnitary : Matrix n n ℂ)) j j).re ≤ η) :
    renyi ⊤ Z ≤ renyi ⊤ Z0 + 4 * η * Nn := by
  set V : Matrix n n ℂ := (hZ0.1.eigenvectorUnitary : Matrix n n ℂ) with hVdef
  have hV : V ∈ unitary (Matrix n n ℂ) := (hZ0.1.eigenvectorUnitary).2
  set μ := hZ0.1.eigenvalues with hμ
  set lam := hZ.1.eigenvalues with hlam
  set z : n → ℝ := fun j => ((star V * Z * V) j j).re with hz
  have hz0 : ∀ j, 0 ≤ z j := fun j => diag_conj_nonneg Z hZ V j
  have hzsum : ∑ j, z j = 1 := by
    have := sum_diag_conj Z V hV
    rw [hZtr] at this
    have h' := congrArg Complex.re this
    rw [Complex.re_sum] at h'
    simpa using h'
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hZ.eigenvalues_nonneg i
  have hlam1 : ∑ i, lam i = 1 := by
    have := hZ.1.trace_eq_sum_eigenvalues
    rw [hZtr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; try push_cast; try rfl
    exact_mod_cast h'
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => hZ0.eigenvalues_nonneg j
  obtain ⟨js, hjs⟩ := Finite.exists_max μ
  have hZ0le : ‖Z0‖ ≤ μ js := norm_le_max_eig Z0 hZ0 (μ js) (hμ0 js) hjs
  have hμs : 1 / Nn ≤ μ js := hZ0n.trans hZ0le
  have hμspos : 0 < μ js := lt_of_lt_of_le (by positivity) hμs
  have hηs : η / 2 < μ js := by
    have : η / 2 < 1 / Nn := by
      rw [lt_div_iff₀ hNn]; linarith
    linarith
  rw [renyi_eig_top, renyi_eig_top]
  have hzs : μ js - η / 2 ≤ z js := by
    have := hA {js}
    rw [Finset.sum_singleton] at this
    linarith
  have hZn : z js ≤ ‖Z‖ := diag_conj_le_norm Z hZ V hV js
  have hpos : 0 < μ js - η / 2 := by linarith
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le hpos (hzs.trans hZn)
  have h1 : - Real.log ‖Z‖ ≤ - Real.log (μ js - η / 2) :=
    neg_le_neg (Real.log_le_log hpos (hzs.trans hZn))
  have hZ0pos : 0 < ‖Z0‖ := lt_of_lt_of_le (by positivity) hZ0n
  have h2 : - Real.log (μ js) ≤ - Real.log ‖Z0‖ := neg_le_neg (Real.log_le_log hZ0pos hZ0le)
  have hx : η / (2 * μ js) ≤ 1 / 2 := by
    have h1' : 1 ≤ Nn * μ js := by rw [div_le_iff₀ hNn] at hμs; linarith
    have h2 : η * 1 ≤ η * (Nn * μ js) := mul_le_mul_of_nonneg_left h1' hη0.le
    have h3 : η * Nn * μ js ≤ 1 / 2 * μ js := mul_le_mul_of_nonneg_right hηN hμspos.le
    have h4 : η ≤ μ js / 2 := by nlinarith [h2, h3]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx0 : 0 ≤ η / (2 * μ js) := by positivity
  have e : μ js - η / 2 = μ js * (1 - η / (2 * μ js)) := by field_simp
  have h3 : - Real.log (μ js - η / 2) = - Real.log (μ js) + (- Real.log (1 - η / (2 * μ js))) := by
    rw [e, Real.log_mul hμspos.ne' (by linarith)]; ring
  have hnl := neg_log_one_sub_le _ hx0 hx
  have h4 : 2 * (η / (2 * μ js)) ≤ η * Nn := by
    have hinv : 1 / μ js ≤ Nn := by
      rw [div_le_iff₀ hμspos]; rw [div_le_iff₀ hNn] at hμs; linarith
    calc 2 * (η / (2 * μ js)) = η * (1 / μ js) := by field_simp
      _ ≤ η * Nn := mul_le_mul_of_nonneg_left hinv hη0.le
  have h5 := mul_nonneg hη0.le hNn.le
  linarith

end RenyiGen

section GramGen

variable {P n : Type*} [Fintype P] [Fintype n] [DecidableEq n]

private lemma gram_eq (M : Matrix n n ℂ) (a : P → n → ℂ) (hM : ∀ z w, M z w = ∑ p, a p z * star (a p w)) :
    M = ∑ p, vecMulVec (a p) (star (a p)) := by
  ext z w
  rw [hM, Matrix.sum_apply]
  rfl

private lemma gram_psd (M : Matrix n n ℂ) (a : P → n → ℂ) (hM : ∀ z w, M z w = ∑ p, a p z * star (a p w)) :
    M.PosSemidef := by
  rw [gram_eq M a hM]
  exact Matrix.posSemidef_sum _ (fun p _ => Matrix.posSemidef_vecMulVec_self_star (a p))

private lemma gram_trace (M : Matrix n n ℂ) (a : P → n → ℂ) (hM : ∀ z w, M z w = ∑ p, a p z * star (a p w)) :
    M.trace = ((∑ p, vn2 (a p) : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [diag_apply, hM]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [vn2_eq_dot, dotProduct]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Pi.star_apply, mul_comm]

private lemma gram_diag (M : Matrix n n ℂ) (a : P → n → ℂ) (hM : ∀ z w, M z w = ∑ p, a p z * star (a p w))
    (V : Matrix n n ℂ) (j : n) : ((star V * M * V) j j).re = ∑ p, ‖(star V *ᵥ a p) j‖ ^ 2 := by
  rw [gram_eq M a hM, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have e : (star V * vecMulVec (a p) (star (a p)) * V) j j = (star V *ᵥ a p) j * star ((star V *ᵥ a p) j) := by
    simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
      star_apply, star_star]
    conv_rhs => rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [e, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma kron_complete {X α β : Type*} [Fintype X] [Fintype α] [DecidableEq α] [Fintype β]
    (K : X → Matrix β α ℂ) (hK : ∑ x, (K x)ᴴ * K x = 1) :
    ∑ p : X × X, (K p.1 ⊗ₖ K p.2)ᴴ * (K p.1 ⊗ₖ K p.2) = 1 := by
  have e : ∀ p : X × X, (K p.1 ⊗ₖ K p.2)ᴴ * (K p.1 ⊗ₖ K p.2) = ((K p.1)ᴴ * K p.1) ⊗ₖ ((K p.2)ᴴ * K p.2) := by
    intro p; rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  simp_rw [e]
  rw [← one_kronecker_one, ← hK]
  ext a b
  simp only [Matrix.sum_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

end GramGen

end

end ConstructiveMOE

set_option maxHeartbeats 2000000 in
open ConstructiveMOE in
theorem solution (k γ ℓ m h : ℕ) [NeZero k] (L B : ℝ) (hγ : 1 ≤ γ) (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) (hh : Real.sqrt (rB k γ ℓ : ℝ) < (h : ℝ)) (hL : Jconst k γ ℓ < L)
    (hB : (4 * (γ : ℝ)) ^ ℓ < B) (p0 η : ℝ) (hp0 : 0 < p0) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hηN : η * Npar k γ ℓ ≤ 1 / 2) (hR : (ntr (RB k γ ℓ m h L B)).re ≤ η ^ 2 / 64) :
    (∀ p : ℝ, p0 ≤ p → p ≤ 2 →
      renyi (ENNReal.ofReal p)
          (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
        ℓ * Real.log (Q1 k γ) + 2 * 2 ^ ℓ * η ^ (min p0 (1 / 2))) ∧
    (∀ p : ℝ, 2 ≤ p →
      renyi (ENNReal.ofReal p)
          (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
        renyi (ENNReal.ofReal p) (Z0 k γ ℓ m) + 4 * η * Npar k γ ℓ) ∧
    renyi ⊤ (tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m)) ≤
      renyi ⊤ (Z0 k γ ℓ m) + 4 * η * Npar k γ ℓ := by
  haveI hιne : Nonempty (Tup k γ ℓ) := ⟨fun _ => (⟨0, NeZero.pos k⟩, ⟨0, hγ⟩, true)⟩
  haveI hDne : Nonempty (GB k γ ℓ m) := ⟨1⟩
  set W := Wtup k γ ℓ m with hWdef
  have hWu : ∀ s, (W s)ᴴ * W s = 1 := Wtup_unitary k γ ℓ m
  set R := RB k γ ℓ m h L B with hRdef
  have hRpsd : R.PosSemidef := RB_psd k γ ℓ m h L B
  set F := FB k γ ℓ m h L B with hFdef
  have hFeq : F = (1 + R)⁻¹ := rfl
  have hFh : F.IsHermitian := by rw [hFeq]; exact gF_herm R hRpsd
  have h1FF : (1 - F * F).PosSemidef := by rw [hFeq]; exact one_sub_gFF_psd R hRpsd
  have hF1 : F * (1 + R) = 1 := by rw [hFeq]; exact gF_mul R hRpsd
  have hF2 : (1 + R) * F = 1 := by rw [hFeq]; exact mul_gF R hRpsd
  obtain ⟨G, hG⟩ : ∃ G : Matrix (GB k γ ℓ m) (GB k γ ℓ m) ℂ, 1 - F * F = Gᴴ * G := by
    have h0 : 0 ≤ 1 - F * F := Matrix.nonneg_iff_posSemidef.mpr h1FF
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
    exact ⟨b, hb⟩
  set Ω := bellVec (GB k γ ℓ m) with hΩ
  set w := (F ⊗ₖ F) *ᵥ Ω with hw
  set K := KrD W F G with hKdef
  set K0 := K0D (ι := Tup k γ ℓ) W with hK0def
  have hK : ∀ a b, Psi k γ ℓ m h L B (Matrix.single a b 1) =
      ∑ x, K x * Matrix.single a b (1 : ℂ) * (K x)ᴴ := fun a b => dc_kraus W F G hFh.eq hG a b
  have hK0 : ∀ a b, Psi0 k γ ℓ m (Matrix.single a b 1) =
      ∑ y, K0 y * Matrix.single a b (1 : ℂ) * (K0 y)ᴴ := fun a b => psi0_kraus W a b
  set A := fun p : (GB k γ ℓ m ⊕ (GB k γ ℓ m × Tup k γ ℓ)) × (GB k γ ℓ m ⊕ (GB k γ ℓ m × Tup k γ ℓ)) =>
    K p.1 ⊗ₖ K p.2 with hAdef
  set A0 := fun q : GB k γ ℓ m × GB k γ ℓ m => K0 q.1 ⊗ₖ K0 q.2 with hA0def
  have hKc : ∑ x, (K x)ᴴ * K x = 1 := KrD_complete W hWu F G hFh.eq hG
  have hK0c : ∑ y, (K0 y)ᴴ * K0 y = 1 := K0D_complete W hWu
  have hAc : ∑ p, (A p)ᴴ * A p = 1 := kron_complete K hKc
  have hA0c : ∑ q, (A0 q)ᴴ * A0 q = 1 := kron_complete K0 hK0c
  set Z := tensorMap (Psi k γ ℓ m h L B) (Psi k γ ℓ m h L B) (rho12 k γ ℓ m) with hZdef
  have hZe : ∀ z w', Z z w' = ∑ p, (A p *ᵥ Ω) z * star ((A p *ᵥ Ω) w') := by
    intro z w'
    rw [hZdef, show rho12 k γ ℓ m = vecMulVec Ω (star Ω) from rfl, tensor_kraus _ K hK Ω Ω z w',
      ← Fintype.sum_prod_type']
  have hZ0e : ∀ z w', Z0 k γ ℓ m z w' = ∑ q, (A0 q *ᵥ Ω) z * star ((A0 q *ᵥ Ω) w') := by
    intro z w'
    rw [show Z0 k γ ℓ m = tensorMap (Psi0 k γ ℓ m) (Psi0 k γ ℓ m) (vecMulVec Ω (star Ω)) from rfl,
      tensor_kraus _ K0 hK0 Ω Ω z w', ← Fintype.sum_prod_type']
  have hZpsd : Z.PosSemidef := gram_psd Z _ hZe
  have hZtr : Z.trace = 1 := by
    rw [gram_trace Z _ hZe, tp_sum A hAc Ω, vn2_bell]; simp
  have hZ0psd : (Z0 k γ ℓ m).PosSemidef := gram_psd _ _ hZ0e
  set V : Matrix (Tup k γ ℓ × Tup k γ ℓ) (Tup k γ ℓ × Tup k γ ℓ) ℂ :=
    (hZ0psd.1.eigenvectorUnitary : Matrix (Tup k γ ℓ × Tup k γ ℓ) (Tup k γ ℓ × Tup k γ ℓ) ℂ) with hVdef
  have hVu : V ∈ unitary (Matrix (Tup k γ ℓ × Tup k γ ℓ) (Tup k γ ℓ × Tup k γ ℓ) ℂ) :=
    (hZ0psd.1.eigenvectorUnitary).2
  set μ := hZ0psd.1.eigenvalues with hμdef
  set z : Tup k γ ℓ × Tup k γ ℓ → ℝ := fun j => ((star V * Z * V) j j).re with hzdef
  have hz : ∀ j, z j = ∑ p, ‖(star V *ᵥ (A p *ᵥ Ω)) j‖ ^ 2 := fun j => gram_diag Z _ hZe V j
  have hμ : ∀ j, μ j = ∑ q, ‖(star V *ᵥ (A0 q *ᵥ Ω)) j‖ ^ 2 := by
    intro j
    rw [hμdef, ← diag_self_eig _ hZ0psd.1 j]
    exact gram_diag _ _ hZ0e V j
  set zF : Tup k γ ℓ × Tup k γ ℓ → ℝ := fun j => ∑ q, ‖(star V *ᵥ (A0 q *ᵥ w)) j‖ ^ 2 with hzFdef
  have hAinl : ∀ q : GB k γ ℓ m × GB k γ ℓ m, A (Sum.inl q.1, Sum.inl q.2) *ᵥ Ω = A0 q *ᵥ w := by
    intro q
    simp only [hAdef, hA0def, hKdef, KrD_inl]
    rw [mul_kronecker_mul, ← mulVec_mulVec]
  have hzF_le : ∀ j, zF j ≤ z j := by
    intro j
    rw [hz j]
    let emb : (GB k γ ℓ m × GB k γ ℓ m) ↪
        ((GB k γ ℓ m ⊕ (GB k γ ℓ m × Tup k γ ℓ)) × (GB k γ ℓ m ⊕ (GB k γ ℓ m × Tup k γ ℓ))) :=
      ⟨fun q => (Sum.inl q.1, Sum.inl q.2), fun a b hab => by
        simp only [Prod.mk.injEq, Sum.inl.injEq] at hab; exact Prod.ext hab.1 hab.2⟩
    have h1 : zF j = ∑ p ∈ Finset.univ.map emb, ‖(star V *ᵥ (A p *ᵥ Ω)) j‖ ^ 2 := by
      rw [Finset.sum_map, hzFdef]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      show _ = ‖(star V *ᵥ (A (Sum.inl q.1, Sum.inl q.2) *ᵥ Ω)) j‖ ^ 2
      rw [hAinl q]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => by positivity)
  have hsumz : ∑ j, z j = 1 := by
    have := sum_diag_conj Z V hVu
    rw [hZtr] at this
    have h' := congrArg Complex.re this
    rw [Complex.re_sum] at h'
    simpa using h'
  have hsumzF : ∑ j, zF j = vn2 w := by
    simp only [hzFdef]
    rw [Finset.sum_comm, ← tp_sum A0 hA0c w]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← parseval V hVu (A0 q *ᵥ w)]
    rfl
  have hvw : vn2 w ≤ 1 := by
    rw [← hsumzF, ← hsumz]; exact Finset.sum_le_sum (fun j _ => hzF_le j)
  have hwΩ : Real.sqrt (vn2 (w - Ω)) ≤ η / 4 := by
    have h1 := w_sub_bound F R hRpsd hFh h1FF hF1 hF2
    have h2 : ((Fintype.card (GB k γ ℓ m) : ℝ))⁻¹ * (R.trace).re ≤ η ^ 2 / 64 := by
      have : (ntr R).re = ((Fintype.card (GB k γ ℓ m) : ℝ))⁻¹ * (R.trace).re := by
        unfold ntr; rw [Complex.div_natCast_re]; ring
      rw [← this]; exact hR
    have h3 : Real.sqrt (((Fintype.card (GB k γ ℓ m) : ℝ))⁻¹ * (R.trace).re) ≤ η / 8 := by
      rw [show η / 8 = Real.sqrt ((η / 8) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hkb : ∀ T : Finset (Tup k γ ℓ × Tup k γ ℓ), |∑ j ∈ T, (zF j - μ j)| ≤ η / 2 := by
    intro T
    have h1 := kb_bound A0 hA0c V hVu w Ω T
    have e : ∑ j ∈ T, (zF j - μ j) = ∑ j ∈ T, ∑ q, (‖(star V *ᵥ (A0 q *ᵥ w)) j‖ ^ 2 -
        ‖(star V *ᵥ (A0 q *ᵥ Ω)) j‖ ^ 2) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hμ j, ← Finset.sum_sub_distrib]
    rw [e]
    refine h1.trans ?_
    have hs1 : Real.sqrt (vn2 w) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hvw
    rw [vn2_bell, Real.sqrt_one]
    have := mul_le_mul hwΩ (show Real.sqrt (vn2 w) + 1 ≤ 2 by linarith) (by positivity) (by positivity)
    linarith
  have hA : ∀ T : Finset (Tup k γ ℓ × Tup k γ ℓ), ∑ j ∈ T, (μ j - z j) ≤ η / 2 := by
    intro T
    have h1 := hkb T
    have h2 : ∑ j ∈ T, (μ j - z j) ≤ ∑ j ∈ T, (μ j - zF j) :=
      Finset.sum_le_sum (fun j _ => by linarith [hzF_le j])
    have h3 : ∑ j ∈ T, (μ j - zF j) = - ∑ j ∈ T, (zF j - μ j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [abs_le] at h1
    linarith
  have hB' : ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), z j ≤ η := by
    set T0 := Finset.univ.filter (fun j => μ j = 0) with hT0
    have h1 : ∑ j ∈ T0, (z j - zF j) ≤ ∑ j, (z j - zF j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by linarith [hzF_le j])
    have h2 : ∑ j, (z j - zF j) ≤ η / 2 := by
      rw [Finset.sum_sub_distrib, hsumz, hsumzF]
      have := hkb Finset.univ
      rw [Finset.sum_sub_distrib, hsumzF] at this
      have hsμ : ∑ j, μ j = 1 := by
        have := hZ0psd.1.trace_eq_sum_eigenvalues
        have htr : (Z0 k γ ℓ m).trace = 1 := by
          rw [gram_trace _ _ hZ0e, tp_sum A0 hA0c Ω, vn2_bell]; simp
        rw [htr] at this
        have h' : ((∑ i, μ i : ℝ) : ℂ) = 1 := by rw [this, hμdef]; try push_cast; try rfl
        exact_mod_cast h'
      rw [hsμ, abs_le] at this
      linarith
    have h3 : ∑ j ∈ T0, (zF j - μ j) ≤ η / 2 := (le_abs_self _).trans (hkb T0)
    have h4 : ∑ j ∈ T0, z j = ∑ j ∈ T0, (z j - zF j) + ∑ j ∈ T0, (zF j - μ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have : μ j = 0 := (Finset.mem_filter.mp hj).2
      rw [this]; ring
    linarith
  -- counting
  have hNpar : ((Npar k γ ℓ : ℕ) : ℝ) = (Fintype.card (Tup k γ ℓ) : ℝ) := by
    rw [N_eq]; unfold Npar Kpar; push_cast; ring
  have hN0 : (0 : ℝ) < (Fintype.card (Tup k γ ℓ) : ℝ) := N_pos k γ ℓ hγ
  have hQ1 : 1 ≤ Q1 k γ := Q1_ge_one k γ hγ
  have hr1 : (1 : ℝ) ≤ Q1 k γ ^ ℓ := one_le_pow₀ hQ1
  have hcount : (Finset.univ.filter (fun j => 0 < μ j)).card =
      (Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).card := by
    have h1 := spec_pos k γ ℓ m hγ
    rw [spec_eig _ hZ0psd.1] at h1
    have h2 := congrArg Multiset.card h1
    rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_map, Multiset.card_map] at h2
    have e1 : (Finset.univ.filter (fun j => 0 < μ j)).card =
        Multiset.card (Multiset.filter ((fun x => 0 < x) ∘ hZ0psd.1.eigenvalues) Finset.univ.val) := rfl
    rw [e1, h2]
    show Multiset.card (Multiset.filter _ Finset.univ.val) = Multiset.card (Multiset.filter _ Finset.univ.val)
    congr 1
    apply Multiset.filter_congr
    intro g _
    simp only [Function.comp]
    have hNi : (0 : ℝ) < (((Fintype.card (Tup k γ ℓ) : ℝ))⁻¹) ^ 2 := by positivity
    constructor
    · intro hpos
      by_contra hz
      have : nF k γ ℓ m g = 0 := by omega
      rw [this] at hpos; simp at hpos
    · intro hpos
      have : (0 : ℝ) < nF k γ ℓ m g := by exact_mod_cast hpos
      positivity
  have hNQ : ∀ i, ((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i ≤
      (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) := by
    intro i
    have := Qw_le k γ ℓ m hγ i
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hcard_pos : ((Finset.univ.filter (fun j => 0 < μ j)).card : ℝ) ≤ Q1 k γ ^ ℓ := by
    rw [hcount]
    calc ((Finset.univ.filter (fun g => 0 < nF k γ ℓ m g)).card : ℝ)
        = ∑ i, 1 / (nF k γ ℓ m (hT k γ ℓ m i) : ℝ) := SZ_rank k γ ℓ m
      _ ≤ ∑ i, 1 / (((Fintype.card (Tup k γ ℓ) : ℝ)) ^ 2 * Qw k γ ℓ i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := Qw_pos k γ ℓ hγ i
          exact one_div_le_one_div_of_le (by positivity) (hNQ i)
      _ = Q1 k γ ^ ℓ := sumQ_rank k γ ℓ hγ
  have hKQ : (2 * γ * k : ℝ) ^ 2 ≤ 2 * Q1 k γ := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
    have h : Q1 k γ - (Kpar k γ : ℝ) ^ 2 / 2 = 2 * γ * k * (k - 1) + 1 := by
      unfold Q1; rw [Kpar_eq]; field_simp; ring
    have : (0 : ℝ) ≤ 2 * γ * k * (k - 1) := by
      apply mul_nonneg (by positivity); linarith
    rw [Kpar_eq] at h
    nlinarith
  have hcard_all : (Fintype.card (Tup k γ ℓ × Tup k γ ℓ) : ℝ) ≤ 2 ^ ℓ * Q1 k γ ^ ℓ := by
    rw [Fintype.card_prod]
    push_cast
    rw [N_eq, ← mul_pow, ← mul_pow]
    have : (2 * γ * k : ℝ) * (2 * γ * k) ≤ 2 * Q1 k γ := by nlinarith [hKQ]
    exact pow_le_pow_left₀ (by positivity) this ℓ
  have hZ0n : 1 / (Fintype.card (Tup k γ ℓ) : ℝ) ≤ ‖Z0 k γ ℓ m‖ := by
    have := opNorm_Z0_ge k γ ℓ m hγ
    unfold opNorm at this
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at this
  have hηN' : η * (Fintype.card (Tup k γ ℓ) : ℝ) ≤ 1 / 2 := by rw [← hNpar]; exact hηN
  have r1 := b4_part1 Z (Z0 k γ ℓ m) hZpsd hZtr hZ0psd η (Q1 k γ ^ ℓ) (Fintype.card (Tup k γ ℓ) : ℝ) p0 ℓ
    hη0 hη hN0 hηN' hp0 hr1 hcard_pos hcard_all hZ0n hA hB'
  have r2 := b4_part2 Z (Z0 k γ ℓ m) hZpsd hZtr hZ0psd η (Q1 k γ ^ ℓ) (Fintype.card (Tup k γ ℓ) : ℝ) p0 ℓ
    hη0 hη hN0 hηN' hp0 hr1 hcard_pos hcard_all hZ0n hA hB'
  have r3 := b4_part3 Z (Z0 k γ ℓ m) hZpsd hZtr hZ0psd η (Q1 k γ ^ ℓ) (Fintype.card (Tup k γ ℓ) : ℝ) p0 ℓ
    hη0 hη hN0 hηN' hp0 hr1 hcard_pos hcard_all hZ0n hA hB'
  rw [Real.log_pow] at r1
  rw [hNpar]
  exact ⟨r1, r2, r3⟩
