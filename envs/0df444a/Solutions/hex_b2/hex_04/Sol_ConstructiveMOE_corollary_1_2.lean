-- Prove2me | solution 1 for ConstructiveMOE.corollary_1_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:34:55.416117+00:00
-- url     : https://prove2.me/submissions/03402de2-6023-4d55-9a4f-52db06d23457

import Mathlib
import Definitions.hex_b1.hex_e6.Def_ConstructiveMOE_Net
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_34.hex_27.Def_ConstructiveMOE_Params11
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping
import Theorems.hex_3e.hex_34.Thm_ConstructiveMOE_proposition_4_3
import Theorems.hex_c9.hex_d4.Thm_ConstructiveMOE_lemma_3_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Matrix
open scoped MatrixGroups ComplexOrder

namespace CSL
end CSL

namespace NET

open ConstructiveMOE

section

variable {k : ℕ}

lemma sum_split {R : Type*} [AddCommMonoid R] (f : Fin k × Fin k → R) :
    ∑ x, f x = ∑ p : Pairs (Fin k), (f p.1 + f (p.1.2, p.1.1)) + ∑ i, f (i, i) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k × Fin k => x.1 < x.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun x : Fin k × Fin k => ¬ x.1 < x.2)
    (fun x : Fin k × Fin k => x.2 < x.1)]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  · rw [Finset.sum_subtype (Finset.univ.filter fun x : Fin k × Fin k => x.1 < x.2) (p := fun x => x.1 < x.2)
      (fun x => by simp)]
  · congr 1
    · refine Finset.sum_bij' (fun x hx => ⟨(x.2, x.1), ?_⟩) (fun p _ => (p.1.2, p.1.1)) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2
      · intro x hx; simp
      · intro p _; simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨not_lt.mpr p.2.le, p.2⟩
      · intro x _; rfl
      · intro p _; rfl
      · intro x _; rfl
    · refine Finset.sum_bij' (fun x _ => x.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro i _; simp
      · intro x hx
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact Prod.ext rfl (le_antisymm hx.2 hx.1)
      · intro i _; rfl
      · intro x hx
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have : x.1 = x.2 := le_antisymm hx.2 hx.1
        show f x = f (x.1, x.1)
        rw [show (x.1, x.1) = x from Prod.ext rfl this]

lemma card_pairs : 2 * Fintype.card (Pairs (Fin k)) = k * (k - 1) := by
  have h := sum_split (k := k) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
    Fintype.card_fin] at h
  have : Fintype.card (Pairs (Fin k)) * 2 + k = k * k := by
    rw [h]
  have hk : k * k = k * (k - 1) + k := by
    cases k with
    | zero => simp
    | succ n => simp; ring
  omega


/-- the matrix with coordinates `c₁, c₂` in the basis `E^R, E^I` -/
noncomputable def Mc (c1 c2 : Pairs (Fin k) → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ p : Pairs (Fin k), (c1 p • ER p.1.1 p.1.2 + c2 p • EI p.1.1 p.1.2)

lemma Mc_entry (c1 c2 : Pairs (Fin k) → ℂ) (p : Pairs (Fin k)) :
    Mc c1 c2 p.1.1 p.1.2 = (c1 p + c2 p * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
    Mc c1 c2 p.1.2 p.1.1 = (c1 p - c2 p * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  have other : ∀ p' : Pairs (Fin k), p' ≠ p →
      ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) ∧ ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) ∧
      ¬ (p'.1.1 = p.1.2 ∧ p'.1.2 = p.1.1) ∧ ¬ (p'.1.2 = p.1.2 ∧ p'.1.1 = p.1.1) := by
    intro p' hp'
    have e1 : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := fun h => hp' (Subtype.ext (Prod.ext h.1 h.2))
    have e2 : ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) := by
      intro h
      have h3 : p.1.2 < p.1.1 := by have := p'.2; rw [h.1, h.2] at this; exact this
      exact lt_asymm p.2 h3
    refine ⟨e1, e2, fun h => e2 ⟨h.2, h.1⟩, fun h => e1 ⟨h.2, h.1⟩⟩
  constructor
  · unfold Mc
    rw [Matrix.sum_apply, Finset.sum_eq_single p]
    · simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      have h2 : ¬ (p.1.2 = p.1.1 ∧ p.1.1 = p.1.2) := fun h => hne h.2
      simp only [and_self, if_true, h2, if_false]
      field_simp
      ring
    · intro p' _ hp'
      obtain ⟨e1, e2, _, _⟩ := other p' hp'
      simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      simp [e1, e2]
    · simp
  · unfold Mc
    rw [Matrix.sum_apply, Finset.sum_eq_single p]
    · simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      have h2 : ¬ (p.1.1 = p.1.2 ∧ p.1.2 = p.1.1) := fun h => hne h.1
      simp only [and_self, if_true, h2, if_false]
      field_simp
      ring
    · intro p' _ hp'
      obtain ⟨_, _, e3, e4⟩ := other p' hp'
      simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      simp [e3, e4]
    · simp

lemma Mc_diag (c1 c2 : Pairs (Fin k) → ℂ) (i : Fin k) : Mc c1 c2 i i = 0 := by
  unfold Mc
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero; intro p _
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs with h1 h2 <;> simp_all

/-- real coordinates -/
lemma hs_Mc_real (w : Pairs (Fin k) → ℝ × ℝ) :
    hsNorm (Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ))) ^ 2 = ∑ p, ((w p).1 ^ 2 + (w p).2 ^ 2) := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))]
  rw [← Fintype.sum_prod_type' (fun i j => ‖Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) i j‖ ^ 2)]
  rw [sum_split (fun x : Fin k × Fin k => ‖Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) x.1 x.2‖ ^ 2)]
  simp only [Mc_diag, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl; intro p _
  obtain ⟨e1, e2⟩ := Mc_entry (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) p
  rw [e1, e2]
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow,
    Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [show ((w p).1 : ℂ) - ((w p).2 : ℂ) * Complex.I = ((w p).1 : ℂ) + ((-(w p).2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.normSq_add_mul_I]
  ring

end

end NET

namespace NET

open ConstructiveMOE

section net

variable {k : ℕ}

noncomputable def toE (w : Pairs (Fin k) → ℝ × ℝ) : EuclideanSpace ℝ (Pairs (Fin k) × Fin 2) :=
  WithLp.toLp 2 (fun x => if x.2 = 0 then (w x.1).1 else (w x.1).2)

lemma toE_norm_sq (w : Pairs (Fin k) → ℝ × ℝ) : ‖toE w‖ ^ 2 = ∑ p, ((w p).1 ^ 2 + (w p).2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p _
  rw [Fin.sum_univ_two]
  simp [toE]

lemma toE_sub (w w' : Pairs (Fin k) → ℝ × ℝ) : toE w - toE w' = toE (fun p => ((w p).1 - (w' p).1, (w p).2 - (w' p).2)) := by
  ext x; simp only [toE, PiLp.sub_apply, WithLp.ofLp_toLp]; split_ifs <;> rfl

lemma toE_smul (c : ℝ) (w : Pairs (Fin k) → ℝ × ℝ) : c • toE w = toE (fun p => (c * (w p).1, c * (w p).2)) := by
  ext x; simp only [toE, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]; split_ifs <;> rfl

lemma Mc_sub_smul (c1 c2 d1 d2 : Pairs (Fin k) → ℂ) (t : ℂ) :
    Mc c1 c2 - t • Mc d1 d2 = Mc (fun p => c1 p - t * d1 p) (fun p => c2 p - t * d2 p) := by
  unfold Mc
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [smul_add, smul_smul, smul_smul, sub_smul, sub_smul]
  abel

lemma A_eq_Mc (A : Matrix (Fin k) (Fin k) ℂ) (hH : A.IsHermitian) (hd : ∀ i, A i i = 0) :
    A = Mc (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨e1, _⟩ := Mc_entry (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) ⟨(i, j), h⟩
    simp only at e1
    rw [e1]
    field_simp
    push_cast
    rw [mul_assoc, ← mul_add, mul_comm]
    congr 1
    exact (Complex.re_add_im (A i j)).symm
  · subst h; rw [hd, Mc_diag]
  · obtain ⟨_, e2⟩ := Mc_entry (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) ⟨(j, i), h⟩
    simp only at e2
    rw [e2]
    have hji : A i j = star (A j i) := by
      have := congrFun (congrFun hH i) j
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [hji]
    field_simp
    push_cast
    rw [show (Real.sqrt 2 : ℂ) * ((A j i).re : ℂ) - (Real.sqrt 2 : ℂ) * ((A j i).im : ℂ) * Complex.I =
      (Real.sqrt 2 : ℂ) * (((A j i).re : ℂ) - ((A j i).im : ℂ) * Complex.I) by ring]
    rw [mul_comm]
    congr 1
    apply Complex.ext <;> simp

end net

end NET

namespace NET

open ConstructiveMOE

section net2

variable {k : ℕ}

lemma round_bound (x : ℝ) (η : ℕ) (hx : |x| ≤ η) : -(η : ℤ) ≤ round x ∧ round x ≤ η := by
  have h := abs_sub_round x
  rw [abs_le] at h hx
  constructor
  · have : (-(η : ℝ)) - 1 / 2 ≤ (round x : ℝ) := by linarith
    have h2 : (-(η : ℤ) : ℝ) - 1 < (round x : ℝ) := by push_cast; linarith
    have h3 : -(η : ℤ) - 1 < round x := by exact_mod_cast h2
    omega
  · have h2 : (round x : ℝ) < (η : ℤ) + 1 := by push_cast; linarith
    have h3 : round x < (η : ℤ) + 1 := by exact_mod_cast h2
    omega

lemma isEpsNet (η : ℕ) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < η) :
    IsEpsNet (Fin k) η (Real.sqrt ((k * (k - 1) : ℕ) : ℝ) / η) := by
  intro A ⟨hH, hn1, hd⟩
  set r : ℝ := ((k * (k - 1) : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hηpos : (0 : ℝ) < η := lt_of_le_of_lt (Real.sqrt_nonneg _) hη
  set v : Pairs (Fin k) → ℝ × ℝ := fun p => (Real.sqrt 2 * (A p.1.1 p.1.2).re, Real.sqrt 2 * (A p.1.1 p.1.2).im)
    with hv
  have hA : A = Mc (fun p => (((v p).1 : ℝ) : ℂ)) (fun p => (((v p).2 : ℝ) : ℂ)) := A_eq_Mc A hH hd
  have hv1 : ∑ p, ((v p).1 ^ 2 + (v p).2 ^ 2) = 1 := by
    rw [← hs_Mc_real v, ← hA, hn1]; norm_num
  have hcoord : ∀ p, |(v p).1| ≤ 1 ∧ |(v p).2| ≤ 1 := by
    intro p
    have hle : (v p).1 ^ 2 + (v p).2 ^ 2 ≤ 1 := by
      rw [← hv1]
      exact Finset.single_le_sum (f := fun p => (v p).1 ^ 2 + (v p).2 ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ p)
    constructor
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v p).2)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v p).1)]
  set q : Pairs (Fin k) → ℤ × ℤ := fun p => (round ((η : ℝ) * (v p).1), round ((η : ℝ) * (v p).2)) with hq
  set w : Pairs (Fin k) → ℝ × ℝ := fun p => (((q p).1 : ℝ), ((q p).2 : ℝ)) with hw
  have hbox : ∀ p, (q p).1 ∈ Finset.Icc (-(η : ℤ)) η ∧ (q p).2 ∈ Finset.Icc (-(η : ℤ)) η := by
    intro p
    have b1 : |(η : ℝ) * (v p).1| ≤ η := by
      rw [abs_mul, abs_of_nonneg hηpos.le]; nlinarith [(hcoord p).1, abs_nonneg ((v p).1)]
    have b2 : |(η : ℝ) * (v p).2| ≤ η := by
      rw [abs_mul, abs_of_nonneg hηpos.le]; nlinarith [(hcoord p).2, abs_nonneg ((v p).2)]
    exact ⟨Finset.mem_Icc.mpr (round_bound _ η b1), Finset.mem_Icc.mpr (round_bound _ η b2)⟩
  -- the Euclidean picture
  set V := toE v
  set Wv := toE w
  have hV : ‖V‖ = 1 := by
    have := toE_norm_sq v; rw [hv1] at this
    nlinarith [norm_nonneg V]
  set δ := Real.sqrt r / 2 with hδ
  have herr : ‖(η : ℝ) • V - Wv‖ ≤ δ := by
    rw [toE_smul, toE_sub]
    have hsq := toE_norm_sq (fun p => ((η : ℝ) * (v p).1 - (w p).1, (η : ℝ) * (v p).2 - (w p).2))
    have hb : ∑ p : Pairs (Fin k), (((η : ℝ) * (v p).1 - (w p).1) ^ 2 + ((η : ℝ) * (v p).2 - (w p).2) ^ 2) ≤
        r / 4 := by
      have e : ∀ p : Pairs (Fin k), (((η : ℝ) * (v p).1 - (w p).1) ^ 2 + ((η : ℝ) * (v p).2 - (w p).2) ^ 2) ≤
          1 / 2 := by
        intro p
        have h1 := abs_sub_round ((η : ℝ) * (v p).1)
        have h2 := abs_sub_round ((η : ℝ) * (v p).2)
        have e1 : ((η : ℝ) * (v p).1 - (w p).1) ^ 2 ≤ 1 / 4 := by
          have : |(η : ℝ) * (v p).1 - (w p).1| ≤ 1 / 2 := h1
          nlinarith [abs_nonneg ((η : ℝ) * (v p).1 - (w p).1), sq_abs ((η : ℝ) * (v p).1 - (w p).1)]
        have e2 : ((η : ℝ) * (v p).2 - (w p).2) ^ 2 ≤ 1 / 4 := by
          have : |(η : ℝ) * (v p).2 - (w p).2| ≤ 1 / 2 := h2
          nlinarith [abs_nonneg ((η : ℝ) * (v p).2 - (w p).2), sq_abs ((η : ℝ) * (v p).2 - (w p).2)]
        linarith
      calc _ ≤ ∑ _p : Pairs (Fin k), (1 / 2 : ℝ) := Finset.sum_le_sum (fun p _ => e p)
        _ = (Fintype.card (Pairs (Fin k)) : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_univ]; ring
        _ = r / 4 := by
          have := card_pairs (k := k)
          rw [hr]
          have h2 : (2 * Fintype.card (Pairs (Fin k)) : ℕ) = k * (k - 1) := this
          have : ((k * (k - 1) : ℕ) : ℝ) = 2 * (Fintype.card (Pairs (Fin k)) : ℝ) := by
            rw [← h2]; push_cast; ring
          rw [this]; ring
    have h4 : ‖toE (fun p => ((η : ℝ) * (v p).1 - (w p).1, (η : ℝ) * (v p).2 - (w p).2))‖ ^ 2 ≤ δ ^ 2 := by
      rw [hsq, hδ, div_pow, Real.sq_sqrt hr0]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  set N := ‖Wv‖ with hN
  have hNlow : (η : ℝ) - δ ≤ N := by
    have h1 : ‖(η : ℝ) • V‖ = η := by rw [norm_smul, hV, mul_one, Real.norm_of_nonneg hηpos.le]
    have h2 := norm_sub_norm_le ((η : ℝ) • V) Wv
    rw [h1] at h2
    linarith
  have hδη : δ < η := by
    rw [hδ]; have := Real.sqrt_nonneg r; linarith
  have hNpos : 0 < N := by linarith [hδη, hNlow, (by positivity : (0 : ℝ) ≤ δ)]
  -- q is a net point
  have hq0 : q ≠ 0 := by
    intro h0
    have : Wv = 0 := by
      ext x
      simp only [Wv, toE, hw, PiLp.zero_apply, WithLp.ofLp_toLp]
      have hp := congrFun h0 x.1
      simp only [Pi.zero_apply] at hp
      rw [hp]; split_ifs <;> simp
    rw [hN, this, norm_zero] at hNpos
    exact lt_irrefl _ hNpos
  have hqbox : q ∈ qBox (Fin k) η := by
    rw [qBox, Finset.mem_erase]
    refine ⟨hq0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_product.mpr (hbox p)
  refine ⟨q, hqbox, ?_⟩
  -- the distance
  have hNS : Real.sqrt (∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2)) = N := by
    rw [hN, ← Real.sqrt_sq (norm_nonneg Wv), toE_norm_sq]
  have hAq : Aq q = ((N : ℝ) : ℂ)⁻¹ • Mc (fun p => (((w p).1 : ℝ) : ℂ)) (fun p => (((w p).2 : ℝ) : ℂ)) := by
    unfold Aq Mc
    rw [hNS]
    congr 1
  rw [hA, hAq, Mc_sub_smul]
  set u : Pairs (Fin k) → ℝ × ℝ := fun p => ((v p).1 - N⁻¹ * (w p).1, (v p).2 - N⁻¹ * (w p).2) with hu
  have hMu : Mc (fun p => (((v p).1 : ℝ) : ℂ) - ((N : ℝ) : ℂ)⁻¹ * (((w p).1 : ℝ) : ℂ))
      (fun p => (((v p).2 : ℝ) : ℂ) - ((N : ℝ) : ℂ)⁻¹ * (((w p).2 : ℝ) : ℂ)) =
      Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ)) := by
    congr 1 <;> funext p <;> simp [hu]
  rw [hMu]
  have hhs := hs_Mc_real u
  have hu_eq : toE u = V - N⁻¹ • Wv := by
    rw [toE_smul, toE_sub]
  have hnorm : hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) = ‖V - N⁻¹ • Wv‖ := by
    rw [← hu_eq]
    have h1 := toE_norm_sq u
    rw [← h1] at hhs
    have hn0 : 0 ≤ hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (toE u), sq_nonneg (hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) - ‖toE u‖),
      sq_nonneg (hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) + ‖toE u‖)]
  rw [hnorm]
  -- triangle inequality
  have e : V - N⁻¹ • Wv = (η : ℝ)⁻¹ • ((η : ℝ) • V - Wv) + ((η : ℝ)⁻¹ - N⁻¹) • Wv := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hηpos.ne', one_smul, sub_smul]; abel
  rw [e]
  have t1 : ‖(η : ℝ)⁻¹ • ((η : ℝ) • V - Wv)‖ ≤ δ / η := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right herr hηpos.le
  have t2 : ‖((η : ℝ)⁻¹ - N⁻¹) • Wv‖ ≤ δ / η := by
    rw [norm_smul, ← hN]
    have : |N - η| ≤ δ := by
      have h1 : ‖(η : ℝ) • V‖ = η := by rw [norm_smul, hV, mul_one, Real.norm_of_nonneg hηpos.le]
      have h2 := abs_norm_sub_norm_le Wv ((η : ℝ) • V)
      rw [h1, norm_sub_rev] at h2
      linarith [h2, herr]
    have e2 : ‖(η : ℝ)⁻¹ - N⁻¹‖ * N = |N - η| / η := by
      rw [Real.norm_eq_abs]
      rw [show (η : ℝ)⁻¹ - N⁻¹ = (N - η) / (η * N) by field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < η * N)]
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right this hηpos.le
  calc _ ≤ ‖(η : ℝ)⁻¹ • ((η : ℝ) • V - Wv)‖ + ‖((η : ℝ)⁻¹ - N⁻¹) • Wv‖ := norm_add_le _ _
    _ ≤ δ / η + δ / η := add_le_add t1 t2
    _ = Real.sqrt r / η := by rw [hδ]; ring

end net2

end NET

namespace P42
open ConstructiveMOE
open scoped Matrix.Norms.L2Operator MatrixOrder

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

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

private lemma lamG_mem_unitary (g : Γ) : lamG g ∈ unitary (Matrix Γ Γ ℂ) := by
  rw [Unitary.mem_iff]
  constructor
  · show (lamG g)ᴴ * lamG g = 1
    rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]
  · show lamG g * (lamG g)ᴴ = 1
    rw [lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

end GroupFacts

section TAfacts

variable (k m : ℕ) [NeZero k]

private lemma UU_norm_le (i j : Fin k) : ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ 1 := by
  have h1 : (Ugen k m i)ᴴ * Ugen k m j ∈ unitary (Matrix (SLmod k m) (SLmod k m) ℂ) := by
    refine Submonoid.mul_mem _ ?_ (lamG_mem_unitary _)
    have := lamG_mem_unitary (aMod k m i)
    exact Unitary.star_mem this
  rw [CStarRing.norm_of_mem_unitary h1]

private lemma TA_sub (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A - B) = TA k m A - TA k m B := by
  unfold TA
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [sub_smul]

private lemma TA_smul (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : TA k m (c • A) = c • TA k m A := by
  unfold TA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_smul]

private lemma TA_add (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A + B) = TA k m A + TA k m B := by
  have := TA_sub k m (A + B) B
  rw [add_sub_cancel_right] at this
  rw [this]; abel

private lemma TA_hermitian (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (TA k m A).IsHermitian := by
  unfold TA IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    have := congrFun (congrFun hA i) j
    simp only [conjTranspose_apply] at this
    rw [← this]

private lemma TA_norm_le (A : Matrix (Fin k) (Fin k) ℂ) : ‖TA k m A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold TA
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  split_ifs
  · simp
  · rw [norm_smul]
    calc ‖A i j‖ * ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ ‖A i j‖ * 1 :=
          mul_le_mul_of_nonneg_left (UU_norm_le k m i j) (norm_nonneg _)
      _ = ‖A i j‖ := mul_one _

end TAfacts

section NetFacts

variable {k : ℕ} [NeZero k]

private lemma ER_hermitian (a b : Fin k) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : Fin k) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs (Fin k) → ℤ × ℤ) (i : Fin k) : Aq q i i = 0 := by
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

section DampFacts

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma X_hermitian (q : Pairs (Fin k) → ℤ × ℤ) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, (TA_hermitian k m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

private lemma R_psd : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  exact Matrix.posSemidef_sum _ (fun q _ => pow_even_psd _ (X_hermitian k m L q) m)

private lemma onePlusR_posDef : (1 + Rdamp k m η L).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (R_psd k m η L)

private lemma F_posDef : (Fdamp k m η L).PosDef := (onePlusR_posDef k m η L).inv

private lemma F_herm : (Fdamp k m η L).IsHermitian := (F_posDef k m η L).isHermitian

private lemma F_mul : Fdamp k m η L * (1 + Rdamp k m η L) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma mul_F : (1 + Rdamp k m η L) * Fdamp k m η L = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma one_sub_F : 1 - Fdamp k m η L =
    Fdamp k m η L * (Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
  rw [e1, h2, mul_one]
  have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
  rw [e2]; noncomm_ring

private lemma one_sub_F_psd : (1 - Fdamp k m η L).PosSemidef := by
  rw [one_sub_F]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma F_le_one : Fdamp k m η L ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_F_psd k m η L

private lemma F_nonneg : 0 ≤ Fdamp k m η L := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (F_posDef k m η L).posSemidef

end DampFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push_neg at ht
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

end CStar

section FTF

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma FTF_norm_le (hL : 0 < L) (hm : 1 ≤ m) (q : Pairs (Fin k) → ℤ × ℤ)
    (hq : q ∈ qBox (Fin k) η) :
    ‖Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L‖ ≤ L := by
  set F := Fdamp k m η L with hFdef
  set R := Rdamp k m η L with hRdef
  set S : Matrix (SLmod k m) (SLmod k m) ℂ := (L : ℂ)⁻¹ • TA k m (Aq q) with hSdef
  have hS : IsSelfAdjoint S := X_hermitian k m L q
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hSR : S ^ (2 * m) ≤ R := by
    rw [Matrix.le_iff, hRdef, Rdamp, ← Finset.add_sum_erase _ _ hq, add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ (fun q' _ => pow_even_psd _ (X_hermitian k m L q') m)
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (F_herm k m η L).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, hRdef, F_mul, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := F_le_one k m η L
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  have hb : ‖F * S * F‖ ≤ 1 := by
    apply norm_le_of_bounds _ hX 1
    · simpa using hc1.trans hF1
    · have : -(F * S * F) = F * -S * F := by noncomm_ring
      rw [this]; simpa using hc2.trans hF1
  have hT : TA k m (Aq q) = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖F * S * F‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

end FTF

section Sup

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma hsNorm_smul (c : ℝ) (hc : 0 ≤ c) (B : Matrix (Fin k) (Fin k) ℂ) :
    hsNorm ((c : ℂ) • B) = c * hsNorm B := by
  unfold hsNorm
  have : ∀ i j, ‖((c : ℂ) • B) i j‖ ^ 2 = c ^ 2 * ‖B i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma hsNorm_eq_zero (B : Matrix (Fin k) (Fin k) ℂ) (h : hsNorm B = 0) : B = 0 := by
  unfold hsNorm at h
  have h0 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by positivity
    rwa [Real.sqrt_eq_zero hnn] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j (Finset.mem_univ _)
  simpa using h2

private lemma entry_le_hs (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : ‖A i j‖ ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

private lemma F_norm_le_one : ‖Fdamp k m η L‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (F_nonneg k m η L) (F_le_one k m η L)
  rwa [norm_one] at this

private def Sset : Set ℝ :=
  {x | ∃ A : Matrix (Fin k) (Fin k) ℂ, InSF A ∧ x = ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖}

private lemma FTF_le_TA (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖ ≤ ‖TA k m A‖ := by
  have hF := F_norm_le_one k m η L
  calc ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖
      ≤ ‖Fdamp k m η L‖ * ‖TA k m A‖ * ‖Fdamp k m η L‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖TA k m A‖ * 1 := by gcongr
    _ = ‖TA k m A‖ := by ring

private lemma Sset_bdd : BddAbove (Sset k m η L) := by
  refine ⟨(k : ℝ) ^ 2, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  refine (FTF_le_TA k m η L A).trans ((TA_norm_le k m A).trans ?_)
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) := by
        gcongr with i _ j _
        exact (entry_le_hs k A i j).trans hA.2.1.le
    _ = (k : ℝ) ^ 2 := by simp; ring

private lemma Sset_nonneg : 0 ≤ sSup (Sset k m η L) :=
  Real.sSup_nonneg (fun x ⟨A, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma FTF_HZ_le (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian) (hd : ∀ i, B i i = 0) :
    ‖Fdamp k m η L * TA k m B * Fdamp k m η L‖ ≤ hsNorm B * sSup (Sset k m η L) := by
  by_cases h0 : hsNorm B = 0
  · have hB0 := hsNorm_eq_zero k B h0
    subst hB0
    have : TA k m (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      have := TA_smul k m 0 (0 : Matrix (Fin k) (Fin k) ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < hsNorm B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := hsNorm B with hcdef
    set B' := ((c⁻¹ : ℝ) : ℂ) • B with hB'
    have hB'SF : InSF B' := by
      refine ⟨?_, ?_, ?_⟩
      · unfold IsHermitian
        rw [hB', conjTranspose_smul, hB.eq]
        simp [Complex.conj_ofReal]
      · rw [hB', hsNorm_smul k (c⁻¹) (inv_nonneg.mpr hc.le), ← hcdef, inv_mul_cancel₀ hc.ne']
      · intro i; rw [hB', Matrix.smul_apply, hd i, smul_zero]
    have hle : ‖Fdamp k m η L * TA k m B' * Fdamp k m η L‖ ≤ sSup (Sset k m η L) :=
      le_csSup (Sset_bdd k m η L) ⟨B', hB'SF, rfl⟩
    have hBB : B = ((c : ℝ) : ℂ) • B' := by
      rw [hB', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hBB, TA_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma Sset_le (hL : 0 < L) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε) :
    sSup (Sset k m η L) ≤ L / (1 - ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  set s := sSup (Sset k m η L) with hs
  have hs0 := Sset_nonneg k m η L
  by_cases hε0 : ε < 0
  · -- no element of S_F can exist
    have hempty : Sset k m η L = ∅ := by
      ext x
      simp only [Sset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, hA, -⟩
      obtain ⟨q, _, hq⟩ := hnet A hA
      have := Real.sqrt_nonneg (∑ i, ∑ j, ‖(A - Aq q) i j‖ ^ 2)
      unfold hsNorm at hq
      linarith
    rw [hs, hempty, Real.sSup_empty]
    positivity
  push_neg at hε0
  have key : s ≤ L + ε * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨A, hA, rfl⟩
    obtain ⟨q, hq, hdist⟩ := hnet A hA
    have hBh : (A - Aq q).IsHermitian := hA.1.sub (Aq_hermitian q)
    have hBd : ∀ i, (A - Aq q) i i = 0 := by
      intro i; rw [Matrix.sub_apply, hA.2.2 i, Aq_diag q i, sub_zero]
    have hsplit : TA k m A = TA k m (Aq q) + TA k m (A - Aq q) := by
      rw [TA_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := FTF_norm_le k m η L hL hm q hq
    have h2 := FTF_HZ_le k m η L (A - Aq q) hBh hBd
    have h3 : hsNorm (A - Aq q) * s ≤ ε * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

end Sup

section Channel

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma Phi_apply (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (s t : Fin k) : Phi k m η L ρ s t =
    (k : ℂ)⁻¹ * (Ugen k m s * Fdamp k m η L * ρ * Fdamp k m η L * (Ugen k m t)ᴴ).trace +
      if s = t then (k : ℂ)⁻¹ * ((1 - Fdamp k m η L * Fdamp k m η L) * ρ).trace else 0 := by
  simp [Phi, dampedChannel, Fintype.card_fin]

private lemma U_left (s : Fin k) : (Ugen k m s)ᴴ * Ugen k m s = 1 := by
  unfold Ugen; rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma trace_UXU (s : Fin k) (X : Matrix (SLmod k m) (SLmod k m) ℂ) :
    (Ugen k m s * X * (Ugen k m s)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, U_left, one_mul]

private lemma Phi_diag (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.trace = 1) (s : Fin k) :
    Phi k m η L ρ s s = (k : ℂ)⁻¹ := by
  rw [Phi_apply, if_pos rfl]
  set F := Fdamp k m η L
  have h1 : (Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ = Ugen k m s * (F * ρ * F) * (Ugen k m s)ᴴ by
      simp only [mul_assoc], trace_UXU, Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ]
  ring

private lemma one_sub_FF : 1 - Fdamp k m η L * Fdamp k m η L =
    Fdamp k m η L * (2 • Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
    simp only [two_nsmul]; noncomm_ring
  rw [e, h1, h2, one_mul]

private lemma one_sub_FF_psd : (1 - Fdamp k m η L * Fdamp k m η L).PosSemidef := by
  rw [one_sub_FF]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • Rdamp k m η L).PosSemidef := by
    rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma psd_factor (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix (SLmod k m) (SLmod k m) ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor k m ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  have := hp.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

private lemma Phi_psd (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    (Phi k m η L ρ).PosSemidef := by
  set F := Fdamp k m η L with hF
  obtain ⟨B, hB⟩ := psd_factor k m ρ hρ
  set W : Fin k → Matrix (SLmod k m) (SLmod k m) ℂ := fun s => Ugen k m s * F * Bᴴ with hW
  set M : Matrix (SLmod k m × SLmod k m) (Fin k) ℂ := fun z s => W s z.1 z.2 with hM
  set c : ℂ := (k : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  have hΛ : ∀ s t, (Ugen k m s * F * ρ * F * (Ugen k m t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ).trace = ((W t)ᴴ * W s).trace := by
      rw [hW]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh]
      rw [show Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ =
        (Ugen k m s * F * Bᴴ) * (B * F * (Ugen k m t)ᴴ) by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : Phi k m η L ρ = (k : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext s t
    rw [Phi_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg k m ρ (1 - F * F) hρ (one_sub_FF_psd k m η L)
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, (one_sub_FF_psd k m η L).1.eq,
          Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

private lemma trace_le_norm (ρ X : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix (SLmod k m) (SLmod k m) ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg k m ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma key_identity (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (ρ * (Fdamp k m η L * TA k m (Phi k m η L ρ - (k : ℂ)⁻¹ • 1) * Fdamp k m η L)).trace =
      (k : ℂ) * ∑ a, ∑ b, (((‖(Phi k m η L ρ - (k : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := Phi k m η L ρ with hσdef
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  set F := Fdamp k m η L with hF
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hσH : σ.IsHermitian := (Phi_psd k m η L ρ hρ).1
  have hDH : ∀ a b, D b a = star (D a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace = (k : ℂ) * D a b := by
    intro a b hab
    have hσab : σ a b = (k : ℂ)⁻¹ * (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace := by
      rw [hσdef, Phi_apply, if_neg hab, add_zero]
    have hDab : D a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, D a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, Phi_diag k m η L ρ htr a, sub_self]
  unfold TA
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hDdiag]
    simp
  · rw [if_neg hab, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((Ugen k m a)ᴴ * Ugen k m b) * F)).trace =
        (Ugen k m b * F * ρ * F * (Ugen k m a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (Ugen k m b * F * ρ * F) (Ugen k m a)ᴴ]
      rw [show (Ugen k m a)ᴴ * (Ugen k m b * F * ρ * F) = ((Ugen k m a)ᴴ * Ugen k m b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖D a b‖ ^ 2 : ℝ)) : ℂ) = D a b * star (D a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

end Channel

section Entropy

variable {k : ℕ} [NeZero k]

private lemma log_rpow_self (x : ℝ) (hx : 0 ≤ x) : Real.log (x ^ x) = x * Real.log x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.log_rpow h x
  · subst h; simp

private lemma rpow_self_pos (x : ℝ) (hx : 0 ≤ x) : 0 < x ^ x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.rpow_pos_of_pos h x
  · subst h; simp

private lemma entropy_lb (σ : Matrix (Fin k) (Fin k) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    - Real.log (∑ i, ∑ j, ‖σ i j‖ ^ 2) ≤ vonNeumann σ := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlam
  have hspec : spec σ = (Finset.univ : Finset (Fin k)).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlam]
  have hvN : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
    unfold vonNeumann
    rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; push_cast; rfl
    exact_mod_cast h'
  have h2 : ∑ i, lam i * lam i = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
    -- trace (σ * σ) computed two ways
    have hA : (σ * σ).trace = ∑ i, ∑ j, (((‖σ i j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.trace]
      simp only [diag_apply, mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have := congrFun (congrFun hH j) i
      simp only [conjTranspose_apply] at this
      rw [← this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      try push_cast
      try ring
    have hB : (σ * σ).trace = ∑ i, ((lam i * lam i : ℝ) : ℂ) := by
      have hst := hH.spectral_theorem
      set U := hH.eigenvectorUnitary
      rw [hst, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
      simp [hlam]
    have := hA.symm.trans hB
    have h' : ((∑ i, ∑ j, ‖σ i j‖ ^ 2 : ℝ) : ℂ) = ((∑ i, lam i * lam i : ℝ) : ℂ) := by
      exact_mod_cast this
    exact_mod_cast h'.symm
  -- weighted AM-GM
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam lam (fun i _ => h0 i) h1
    (fun i _ => h0 i)
  have hpos : 0 < ∏ i, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
  have hlog := Real.log_le_log hpos hamgm
  rw [Real.log_prod (fun i _ => (rpow_self_pos _ (h0 i)).ne')] at hlog
  simp_rw [log_rpow_self _ (h0 _)] at hlog
  rw [h2] at hlog
  rw [hvN]
  simp only [Real.negMulLog]
  have : ∑ i, -lam i * Real.log (lam i) = - ∑ i, lam i * Real.log (lam i) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
  rw [this]
  linarith

end Entropy

end


noncomputable section

lemma hs_bound (k m η : ℕ) [NeZero k] (L : ℝ) (hm : 1 ≤ m) (hL : 3 < L)
    (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε)
    (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : IsDensity ρ) :
    (Phi k m η L ρ).PosSemidef ∧ (Phi k m η L ρ).trace = 1 ∧ (∀ i, Phi k m η L ρ i i = (k : ℂ)⁻¹) ∧
    ∑ i, ∑ j, ‖(Phi k m η L ρ - (k : ℂ)⁻¹ • 1) i j‖ ^ 2 ≤ (L / (1 - ε) / k) ^ 2 := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  have hL0 : 0 < L := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  set σ := Phi k m η L ρ with hσdef
  have hσpsd : σ.PosSemidef := Phi_psd k m η L ρ hρpsd
  have hσdiag : ∀ i, σ i i = (k : ℂ)⁻¹ := fun i => Phi_diag k m η L ρ hρtr i
  have hσtr : σ.trace = 1 := by
    rw [Matrix.trace]
    simp only [diag_apply, hσdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨hσpsd, hσtr, hσdiag, ?_⟩
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  have hDH : D.IsHermitian := by
    refine hσpsd.1.sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one]
    congr 1
    rw [show ((k : ℂ))⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.conj_ofReal _
  have hDd : ∀ i, D i i = 0 := by
    intro i; simp [hDdef, hσdiag]
  set x := ∑ i, ∑ j, ‖D i j‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hkey := key_identity k m η L ρ hρpsd hρtr
  rw [← hσdef, ← hDdef] at hkey
  have hre : (ρ * (Fdamp k m η L * TA k m D * Fdamp k m η L)).trace.re = k * x := by
    rw [hkey, hx]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact Complex.ofReal_re _
  have hSA : IsSelfAdjoint (Fdamp k m η L * TA k m D * Fdamp k m η L) := by
    have hT : IsSelfAdjoint (TA k m D) := TA_hermitian k m D hDH
    have := IsSelfAdjoint.conjugate hT (Fdamp k m η L)
    have hF : star (Fdamp k m η L) = Fdamp k m η L := (F_herm k m η L).eq
    rw [hF] at this
    simpa [mul_assoc] using this
  have htr_le := trace_le_norm k m ρ _ hρpsd hρtr hSA
  have hFTF := FTF_HZ_le k m η L D hDH hDd
  have hs := Sset_le k m η L hL0 hm ε hε hnet
  have hs0 := Sset_nonneg k m η L
  have hhs : hsNorm D = Real.sqrt x := rfl
  have hbound : k * x ≤ Real.sqrt x * (L / (1 - ε)) := by
    calc k * x ≤ ‖Fdamp k m η L * TA k m D * Fdamp k m η L‖ := by rw [← hre]; exact htr_le
      _ ≤ hsNorm D * sSup (Sset k m η L) := hFTF
      _ ≤ Real.sqrt x * (L / (1 - ε)) := by
          rw [hhs]; exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
  by_cases hxz : x = 0
  · rw [hxz]; positivity
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxz)
    have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have h2 : k * Real.sqrt x ≤ L / (1 - ε) := by
      have : Real.sqrt x * (k * Real.sqrt x) ≤ Real.sqrt x * (L / (1 - ε)) := by
        calc Real.sqrt x * (k * Real.sqrt x) = k * x := by
              rw [show Real.sqrt x * (k * Real.sqrt x) = k * (Real.sqrt x * Real.sqrt x) by ring,
                Real.mul_self_sqrt hx0]
          _ ≤ _ := hbound
      exact le_of_mul_le_mul_left this hsq
    have h3 : Real.sqrt x ≤ L / (1 - ε) / k := by rw [le_div_iff₀ hk0]; linarith
    calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx0).symm
      _ ≤ (L / (1 - ε) / k) ^ 2 := pow_le_pow_left₀ hsq.le h3 2

end

end P42

namespace P43
open ConstructiveMOE
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker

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

private lemma lamG_apply (g x y : Γ) : lamG g x y = if x = g * y then 1 else 0 := rfl

private lemma lamG_conjTranspose (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, lamG_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h, inv_mul_cancel_left])]; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [h', mul_inv_cancel_left])), star_zero]

private lemma lamG_mem_unitary (g : Γ) : lamG g ∈ unitary (Matrix Γ Γ ℂ) := by
  rw [Unitary.mem_iff]
  constructor
  · show (lamG g)ᴴ * lamG g = 1
    rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]
  · show lamG g * (lamG g)ᴴ = 1
    rw [lamG_conjTranspose, lamG_mul, mul_inv_cancel, lamG_one]

end GroupFacts

section TAfacts

variable (k m : ℕ) [NeZero k]

private lemma UU_norm_le (i j : Fin k) : ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ 1 := by
  have h1 : (Ugen k m i)ᴴ * Ugen k m j ∈ unitary (Matrix (SLmod k m) (SLmod k m) ℂ) := by
    refine Submonoid.mul_mem _ ?_ (lamG_mem_unitary _)
    have := lamG_mem_unitary (aMod k m i)
    exact Unitary.star_mem this
  rw [CStarRing.norm_of_mem_unitary h1]

private lemma TA_sub (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A - B) = TA k m A - TA k m B := by
  unfold TA
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [sub_smul]

private lemma TA_smul (c : ℂ) (A : Matrix (Fin k) (Fin k) ℂ) : TA k m (c • A) = c • TA k m A := by
  unfold TA
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_smul]

private lemma TA_add (A B : Matrix (Fin k) (Fin k) ℂ) : TA k m (A + B) = TA k m A + TA k m B := by
  have := TA_sub k m (A + B) B
  rw [add_sub_cancel_right] at this
  rw [this]; abel

private lemma TA_hermitian (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (TA k m A).IsHermitian := by
  unfold TA IsHermitian
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    have := congrFun (congrFun hA i) j
    simp only [conjTranspose_apply] at this
    rw [← this]

private lemma TA_norm_le (A : Matrix (Fin k) (Fin k) ℂ) : ‖TA k m A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  unfold TA
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  split_ifs
  · simp
  · rw [norm_smul]
    calc ‖A i j‖ * ‖(Ugen k m i)ᴴ * Ugen k m j‖ ≤ ‖A i j‖ * 1 :=
          mul_le_mul_of_nonneg_left (UU_norm_le k m i j) (norm_nonneg _)
      _ = ‖A i j‖ := mul_one _

end TAfacts

section NetFacts

variable {k : ℕ} [NeZero k]

private lemma ER_hermitian (a b : Fin k) : (ER a b).IsHermitian := by
  unfold ER IsHermitian
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [add_comm]

private lemma EI_hermitian (a b : Fin k) : (EI a b).IsHermitian := by
  unfold EI IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_single, conjTranspose_single]
  simp only [star_one, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_sub, smul_neg, ← neg_smul, neg_div, neg_neg]

private lemma Aq_hermitian (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q).IsHermitian := by
  unfold Aq IsHermitian
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, (ER_hermitian _ _).eq,
    (EI_hermitian _ _).eq]
  simp [star_intCast]

private lemma Aq_diag (q : Pairs (Fin k) → ℤ × ℤ) (i : Fin k) : Aq q i i = 0 := by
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

section DampFacts

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma X_hermitian (q : Pairs (Fin k) → ℤ × ℤ) :
    ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, (TA_hermitian k m _ (Aq_hermitian q)).eq]
  simp [Complex.conj_ofReal]

private lemma pow_even_psd {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (m : ℕ) : (X ^ (2 * m)).PosSemidef := by
  rw [pow_mul', sq]
  have h := posSemidef_conjTranspose_mul_self (X ^ m)
  rwa [conjTranspose_pow, hX.eq] at h

private lemma R_psd : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  exact Matrix.posSemidef_sum _ (fun q _ => pow_even_psd _ (X_hermitian k m L q) m)

private lemma onePlusR_posDef : (1 + Rdamp k m η L).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (R_psd k m η L)

private lemma F_posDef : (Fdamp k m η L).PosDef := (onePlusR_posDef k m η L).inv

private lemma F_herm : (Fdamp k m η L).IsHermitian := (F_posDef k m η L).isHermitian

private lemma F_mul : Fdamp k m η L * (1 + Rdamp k m η L) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma mul_F : (1 + Rdamp k m η L) * Fdamp k m η L = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (onePlusR_posDef k m η L).det_pos.ne')

private lemma one_sub_F : 1 - Fdamp k m η L =
    Fdamp k m η L * (Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e1 : F * (R + R * R) * F = F * R * ((1 + R) * F) := by noncomm_ring
  rw [e1, h2, mul_one]
  have e2 : 1 - F = F * (1 + R) - F := by rw [h1]
  rw [e2]; noncomm_ring

private lemma one_sub_F_psd : (1 - Fdamp k m η L).PosSemidef := by
  rw [one_sub_F]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have := (hR.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma F_le_one : Fdamp k m η L ≤ 1 := by
  rw [Matrix.le_iff]; exact one_sub_F_psd k m η L

private lemma F_nonneg : 0 ≤ Fdamp k m η L := by
  rw [Matrix.nonneg_iff_posSemidef]; exact (F_posDef k m η L).posSemidef

end DampFacts

section CStar

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private lemma real_ineq (t : ℝ) (m : ℕ) (hm : 1 ≤ m) : |t| ≤ 1 + t ^ (2 * m) := by
  have h2 : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; positivity
  by_cases ht : |t| ≤ 1
  · linarith
  · push_neg at ht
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

end CStar

section FTF

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma FTF_norm_le (hL : 0 < L) (hm : 1 ≤ m) (q : Pairs (Fin k) → ℤ × ℤ)
    (hq : q ∈ qBox (Fin k) η) :
    ‖Fdamp k m η L * TA k m (Aq q) * Fdamp k m η L‖ ≤ L := by
  set F := Fdamp k m η L with hFdef
  set R := Rdamp k m η L with hRdef
  set S : Matrix (SLmod k m) (SLmod k m) ℂ := (L : ℂ)⁻¹ • TA k m (Aq q) with hSdef
  have hS : IsSelfAdjoint S := X_hermitian k m L q
  obtain ⟨hS1, hS2⟩ := self_le_one_add_pow S hS m hm
  have hSR : S ^ (2 * m) ≤ R := by
    rw [Matrix.le_iff, hRdef, Rdamp, ← Finset.add_sum_erase _ _ hq, add_sub_cancel_left]
    exact Matrix.posSemidef_sum _ (fun q' _ => pow_even_psd _ (X_hermitian k m L q') m)
  have hS1' : S ≤ 1 + R := hS1.trans (add_le_add le_rfl hSR)
  have hS2' : -S ≤ 1 + R := hS2.trans (add_le_add le_rfl hSR)
  have hFstar : star F = F := (F_herm k m η L).eq
  have hFRF : F * (1 + R) * F = F := by rw [hFdef, hRdef, F_mul, one_mul]
  have hc1 := star_left_conjugate_le_conjugate hS1' F
  have hc2 := star_left_conjugate_le_conjugate hS2' F
  rw [hFstar, hFRF] at hc1 hc2
  have hF1 := F_le_one k m η L
  have hX : IsSelfAdjoint (F * S * F) := by
    have := IsSelfAdjoint.conjugate hS F
    rw [hFstar] at this
    simpa [mul_assoc] using this
  have hb : ‖F * S * F‖ ≤ 1 := by
    apply norm_le_of_bounds _ hX 1
    · simpa using hc1.trans hF1
    · have : -(F * S * F) = F * -S * F := by noncomm_ring
      rw [this]; simpa using hc2.trans hF1
  have hT : TA k m (Aq q) = (L : ℂ) • S := by
    rw [hSdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_smul]
  rw [hT, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le]
  calc L * ‖F * S * F‖ ≤ L * 1 := mul_le_mul_of_nonneg_left hb hL.le
    _ = L := mul_one L

end FTF

section Sup

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma hsNorm_smul (c : ℝ) (hc : 0 ≤ c) (B : Matrix (Fin k) (Fin k) ℂ) :
    hsNorm ((c : ℂ) • B) = c * hsNorm B := by
  unfold hsNorm
  have : ∀ i j, ‖((c : ℂ) • B) i j‖ ^ 2 = c ^ 2 * ‖B i j‖ ^ 2 := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  simp_rw [this, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma hsNorm_eq_zero (B : Matrix (Fin k) (Fin k) ℂ) (h : hsNorm B = 0) : B = 0 := by
  unfold hsNorm at h
  have h0 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := by positivity
    rwa [Real.sqrt_eq_zero hnn] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j (Finset.mem_univ _)
  simpa using h2

private lemma entry_le_hs (A : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : ‖A i j‖ ≤ hsNorm A := by
  unfold hsNorm
  apply Real.le_sqrt_of_sq_le
  calc ‖A i j‖ ^ 2 ≤ ∑ j', ‖A i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

private lemma F_norm_le_one : ‖Fdamp k m η L‖ ≤ 1 := by
  have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (F_nonneg k m η L) (F_le_one k m η L)
  rwa [norm_one] at this

private def Sset : Set ℝ :=
  {x | ∃ A : Matrix (Fin k) (Fin k) ℂ, InSF A ∧ x = ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖}

private lemma FTF_le_TA (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖ ≤ ‖TA k m A‖ := by
  have hF := F_norm_le_one k m η L
  calc ‖Fdamp k m η L * TA k m A * Fdamp k m η L‖
      ≤ ‖Fdamp k m η L‖ * ‖TA k m A‖ * ‖Fdamp k m η L‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖TA k m A‖ * 1 := by gcongr
    _ = ‖TA k m A‖ := by ring

private lemma Sset_bdd : BddAbove (Sset k m η L) := by
  refine ⟨(k : ℝ) ^ 2, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  refine (FTF_le_TA k m η L A).trans ((TA_norm_le k m A).trans ?_)
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, (1 : ℝ) := by
        gcongr with i _ j _
        exact (entry_le_hs k A i j).trans hA.2.1.le
    _ = (k : ℝ) ^ 2 := by simp; ring

private lemma Sset_nonneg : 0 ≤ sSup (Sset k m η L) :=
  Real.sSup_nonneg (fun x ⟨A, _, hx⟩ => hx ▸ norm_nonneg _)

private lemma FTF_HZ_le (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian) (hd : ∀ i, B i i = 0) :
    ‖Fdamp k m η L * TA k m B * Fdamp k m η L‖ ≤ hsNorm B * sSup (Sset k m η L) := by
  by_cases h0 : hsNorm B = 0
  · have hB0 := hsNorm_eq_zero k B h0
    subst hB0
    have : TA k m (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      have := TA_smul k m 0 (0 : Matrix (Fin k) (Fin k) ℂ)
      simpa using this
    rw [this, h0]; simp
  · have hc : 0 < hsNorm B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set c := hsNorm B with hcdef
    set B' := ((c⁻¹ : ℝ) : ℂ) • B with hB'
    have hB'SF : InSF B' := by
      refine ⟨?_, ?_, ?_⟩
      · unfold IsHermitian
        rw [hB', conjTranspose_smul, hB.eq]
        simp [Complex.conj_ofReal]
      · rw [hB', hsNorm_smul k (c⁻¹) (inv_nonneg.mpr hc.le), ← hcdef, inv_mul_cancel₀ hc.ne']
      · intro i; rw [hB', Matrix.smul_apply, hd i, smul_zero]
    have hle : ‖Fdamp k m η L * TA k m B' * Fdamp k m η L‖ ≤ sSup (Sset k m η L) :=
      le_csSup (Sset_bdd k m η L) ⟨B', hB'SF, rfl⟩
    have hBB : B = ((c : ℝ) : ℂ) • B' := by
      rw [hB', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hBB, TA_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le

private lemma Sset_le (hL : 0 < L) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε) :
    sSup (Sset k m η L) ≤ L / (1 - ε) := by
  have h1ε : 0 < 1 - ε := by linarith
  set s := sSup (Sset k m η L) with hs
  have hs0 := Sset_nonneg k m η L
  by_cases hε0 : ε < 0
  · -- no element of S_F can exist
    have hempty : Sset k m η L = ∅ := by
      ext x
      simp only [Sset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨A, hA, -⟩
      obtain ⟨q, _, hq⟩ := hnet A hA
      have := Real.sqrt_nonneg (∑ i, ∑ j, ‖(A - Aq q) i j‖ ^ 2)
      unfold hsNorm at hq
      linarith
    rw [hs, hempty, Real.sSup_empty]
    positivity
  push_neg at hε0
  have key : s ≤ L + ε * s := by
    apply Real.sSup_le _ (by positivity)
    rintro x ⟨A, hA, rfl⟩
    obtain ⟨q, hq, hdist⟩ := hnet A hA
    have hBh : (A - Aq q).IsHermitian := hA.1.sub (Aq_hermitian q)
    have hBd : ∀ i, (A - Aq q) i i = 0 := by
      intro i; rw [Matrix.sub_apply, hA.2.2 i, Aq_diag q i, sub_zero]
    have hsplit : TA k m A = TA k m (Aq q) + TA k m (A - Aq q) := by
      rw [TA_sub]; abel
    rw [hsplit, Matrix.mul_add, Matrix.add_mul]
    refine (norm_add_le _ _).trans ?_
    have h1 := FTF_norm_le k m η L hL hm q hq
    have h2 := FTF_HZ_le k m η L (A - Aq q) hBh hBd
    have h3 : hsNorm (A - Aq q) * s ≤ ε * s := mul_le_mul_of_nonneg_right hdist hs0
    linarith
  rw [le_div_iff₀ h1ε]
  linarith

end Sup

section Channel

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma Phi_apply (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (s t : Fin k) : Phi k m η L ρ s t =
    (k : ℂ)⁻¹ * (Ugen k m s * Fdamp k m η L * ρ * Fdamp k m η L * (Ugen k m t)ᴴ).trace +
      if s = t then (k : ℂ)⁻¹ * ((1 - Fdamp k m η L * Fdamp k m η L) * ρ).trace else 0 := by
  simp [Phi, dampedChannel, Fintype.card_fin]

private lemma U_left (s : Fin k) : (Ugen k m s)ᴴ * Ugen k m s = 1 := by
  unfold Ugen; rw [lamG_conjTranspose, lamG_mul, inv_mul_cancel, lamG_one]

private lemma trace_UXU (s : Fin k) (X : Matrix (SLmod k m) (SLmod k m) ℂ) :
    (Ugen k m s * X * (Ugen k m s)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, U_left, one_mul]

private lemma Phi_diag (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.trace = 1) (s : Fin k) :
    Phi k m η L ρ s s = (k : ℂ)⁻¹ := by
  rw [Phi_apply, if_pos rfl]
  set F := Fdamp k m η L
  have h1 : (Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ).trace = (F * F * ρ).trace := by
    rw [show Ugen k m s * F * ρ * F * (Ugen k m s)ᴴ = Ugen k m s * (F * ρ * F) * (Ugen k m s)ᴴ by
      simp only [mul_assoc], trace_UXU, Matrix.trace_mul_cycle]
  rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ]
  ring

private lemma one_sub_FF : 1 - Fdamp k m η L * Fdamp k m η L =
    Fdamp k m η L * (2 • Rdamp k m η L + Rdamp k m η L * Rdamp k m η L) * Fdamp k m η L := by
  set F := Fdamp k m η L
  set R := Rdamp k m η L
  have h1 := F_mul k m η L
  have h2 := mul_F k m η L
  have e : F * (2 • R + R * R) * F = F * (1 + R) * ((1 + R) * F) - F * F := by
    simp only [two_nsmul]; noncomm_ring
  rw [e, h1, h2, one_mul]

private lemma one_sub_FF_psd : (1 - Fdamp k m η L * Fdamp k m η L).PosSemidef := by
  rw [one_sub_FF]
  have hR := R_psd k m η L
  have hRR : (Rdamp k m η L * Rdamp k m η L).PosSemidef := by
    have : Rdamp k m η L * Rdamp k m η L = (Rdamp k m η L)ᴴ * Rdamp k m η L := by rw [hR.1.eq]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have h2R : (2 • Rdamp k m η L).PosSemidef := by
    rw [two_nsmul]; exact hR.add hR
  have := (h2R.add hRR).conjTranspose_mul_mul_same (Fdamp k m η L)
  rwa [(F_herm k m η L).eq] at this

private lemma psd_factor (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix (SLmod k m) (SLmod k m) ℂ, ρ = Bᴴ * B := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

private lemma trace_psd_mul_nonneg (ρ Y : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (hY : Y.PosSemidef) : 0 ≤ (ρ * Y).trace.re := by
  obtain ⟨B, rfl⟩ := psd_factor k m ρ hρ
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.trace_mul_cycle B Y Bᴴ]
  rw [h]
  have hp : (B * Y * Bᴴ).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Bᴴ
    rwa [conjTranspose_conjTranspose] at this
  have := hp.trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

private lemma Phi_psd (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef) :
    (Phi k m η L ρ).PosSemidef := by
  set F := Fdamp k m η L with hF
  obtain ⟨B, hB⟩ := psd_factor k m ρ hρ
  set W : Fin k → Matrix (SLmod k m) (SLmod k m) ℂ := fun s => Ugen k m s * F * Bᴴ with hW
  set M : Matrix (SLmod k m × SLmod k m) (Fin k) ℂ := fun z s => W s z.1 z.2 with hM
  set c : ℂ := (k : ℂ)⁻¹ * ((1 - F * F) * ρ).trace with hc
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  have hΛ : ∀ s t, (Ugen k m s * F * ρ * F * (Ugen k m t)ᴴ).trace = (Mᴴ * M) t s := by
    intro s t
    rw [hB]
    have e1 : (Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ).trace = ((W t)ᴴ * W s).trace := by
      rw [hW]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hFh]
      rw [show Ugen k m s * F * (Bᴴ * B) * F * (Ugen k m t)ᴴ =
        (Ugen k m s * F * Bᴴ) * (B * F * (Ugen k m t)ᴴ) by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [e1, Matrix.trace, mul_apply]
    simp only [diag_apply, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdecomp : Phi k m η L ρ = (k : ℂ)⁻¹ • (Mᴴ * M)ᵀ + c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext s t
    rw [Phi_apply, hΛ s t]
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul, one_apply, hc]
    split_ifs <;> ring
  rw [hdecomp]
  have hk0 : (0 : ℂ) ≤ (k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc]
    have ht := trace_psd_mul_nonneg k m ρ (1 - F * F) hρ (one_sub_FF_psd k m η L)
    rw [Matrix.trace_mul_comm] at ht
    have him : ((1 - F * F) * ρ).trace.im = 0 := by
      have hH : ((1 - F * F) * ρ).trace = star ((1 - F * F) * ρ).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.1.eq, (one_sub_FF_psd k m η L).1.eq,
          Matrix.trace_mul_comm]
      have := congrArg Complex.im hH
      simp at this
      linarith
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    apply mul_nonneg (Complex.zero_le_real.mpr (by positivity))
    rw [Complex.nonneg_iff]
    exact ⟨ht, him.symm⟩
  exact ((posSemidef_conjTranspose_mul_self M).transpose.smul hk0).add (PosSemidef.one.smul hc0)

private lemma trace_le_norm (ρ X : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : IsSelfAdjoint X) : (ρ * X).trace.re ≤ ‖X‖ := by
  have h1 : X ≤ algebraMap ℝ (Matrix (SLmod k m) (SLmod k m) ℂ) ‖X‖ := hX.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := trace_psd_mul_nonneg k m ρ _ hρ h1
  rw [Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, htr] at h2
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h2
  linarith

private lemma key_identity (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (ρ * (Fdamp k m η L * TA k m (Phi k m η L ρ - (k : ℂ)⁻¹ • 1) * Fdamp k m η L)).trace =
      (k : ℂ) * ∑ a, ∑ b, (((‖(Phi k m η L ρ - (k : ℂ)⁻¹ • 1) a b‖ ^ 2 : ℝ)) : ℂ) := by
  set σ := Phi k m η L ρ with hσdef
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  set F := Fdamp k m η L with hF
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hσH : σ.IsHermitian := (Phi_psd k m η L ρ hρ).1
  have hDH : ∀ a b, D b a = star (D a b) := by
    intro a b
    have := congrFun (congrFun hσH b) a
    simp only [conjTranspose_apply] at this
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    rw [← this]
    by_cases h : a = b
    · subst h; simp [Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hDoff : ∀ a b, a ≠ b → (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace = (k : ℂ) * D a b := by
    intro a b hab
    have hσab : σ a b = (k : ℂ)⁻¹ * (Ugen k m a * F * ρ * F * (Ugen k m b)ᴴ).trace := by
      rw [hσdef, Phi_apply, if_neg hab, add_zero]
    have hDab : D a b = σ a b := by simp [hDdef, hab]
    rw [hDab, hσab]
    field_simp
  have hDdiag : ∀ a, D a a = 0 := by
    intro a
    simp only [hDdef, Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one,
      hσdef, Phi_diag k m η L ρ htr a, sub_self]
  unfold TA
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hDdiag]
    simp
  · rw [if_neg hab, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have e : (ρ * (F * ((Ugen k m a)ᴴ * Ugen k m b) * F)).trace =
        (Ugen k m b * F * ρ * F * (Ugen k m a)ᴴ).trace := by
      rw [Matrix.trace_mul_comm ρ, Matrix.trace_mul_comm (Ugen k m b * F * ρ * F) (Ugen k m a)ᴴ]
      rw [show (Ugen k m a)ᴴ * (Ugen k m b * F * ρ * F) = ((Ugen k m a)ᴴ * Ugen k m b * F * ρ) * F by
        simp only [mul_assoc], Matrix.trace_mul_comm _ F]
      simp only [mul_assoc]
    rw [e, hDoff b a (Ne.symm hab), hDH a b]
    rw [show (((‖D a b‖ ^ 2 : ℝ)) : ℂ) = D a b * star (D a b) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; try push_cast; try ring]
    ring

end Channel

section Real

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma lamG_transpose {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ] (g : Γ) :
    (lamG g)ᵀ = (lamG g)ᴴ := by
  ext x y
  simp only [transpose_apply, conjTranspose_apply, lamG_apply]
  split_ifs <;> simp

private lemma ER_transpose (a b : Fin k) : (ER a b)ᵀ = ER a b := by
  unfold ER
  rw [transpose_smul, transpose_add, transpose_single, transpose_single, add_comm]

private lemma EI_transpose (a b : Fin k) : (EI a b)ᵀ = -EI a b := by
  unfold EI
  rw [transpose_smul, transpose_sub, transpose_single, transpose_single, ← smul_neg, neg_sub]

private def flipq (q : Pairs (Fin k) → ℤ × ℤ) : Pairs (Fin k) → ℤ × ℤ := fun p => ((q p).1, -(q p).2)

private lemma flipq_flipq (q : Pairs (Fin k) → ℤ × ℤ) : flipq k (flipq k q) = q := by
  funext p; simp [flipq]

private lemma flipq_mem (q : Pairs (Fin k) → ℤ × ℤ) (hq : q ∈ qBox (Fin k) η) :
    flipq k q ∈ qBox (Fin k) η := by
  unfold qBox at hq ⊢
  rw [Finset.mem_erase] at hq ⊢
  obtain ⟨hne, hmem⟩ := hq
  refine ⟨?_, ?_⟩
  · intro h
    apply hne
    rw [← flipq_flipq k q, h]
    funext p; simp [flipq]
  · rw [Fintype.mem_piFinset] at hmem ⊢
    intro p
    have := hmem p
    simp only [Finset.mem_product, Finset.mem_Icc] at this ⊢
    simp only [flipq]
    omega

private lemma Aq_transpose (q : Pairs (Fin k) → ℤ × ℤ) : (Aq q)ᵀ = Aq (flipq k q) := by
  unfold Aq
  rw [transpose_smul, transpose_sum]
  congr 1
  · simp [flipq]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [transpose_add, transpose_smul, transpose_smul, ER_transpose, EI_transpose]
    simp [flipq]

private lemma TA_transpose (A : Matrix (Fin k) (Fin k) ℂ) : (TA k m A)ᵀ = TA k m Aᵀ := by
  unfold TA
  rw [transpose_sum]
  simp_rw [transpose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), transpose_smul, transpose_mul, transpose_apply]
    congr 1
    unfold Ugen
    simp only [lamG_transpose, lamG_conjTranspose, inv_inv]

private lemma R_transpose : (Rdamp k m η L)ᵀ = Rdamp k m η L := by
  unfold Rdamp
  rw [transpose_sum]
  simp_rw [transpose_pow, transpose_smul, TA_transpose, Aq_transpose]
  exact Finset.sum_nbij' (flipq k) (flipq k) (fun q hq => flipq_mem k η q hq)
    (fun q hq => flipq_mem k η q hq) (fun q _ => flipq_flipq k q) (fun q _ => flipq_flipq k q)
    (fun q _ => rfl)

private lemma F_transpose : (Fdamp k m η L)ᵀ = Fdamp k m η L := by
  unfold Fdamp
  rw [transpose_nonsing_inv, transpose_add, transpose_one, R_transpose]

end Real

section Kraus

variable (k m η : ℕ) [NeZero k] (L : ℝ)

private lemma trace_mul_single' {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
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

private lemma exists_G : ∃ G : Matrix (SLmod k m) (SLmod k m) ℂ,
    1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G := by
  have h0 : 0 ≤ 1 - Fdamp k m η L * Fdamp k m η L :=
    Matrix.nonneg_iff_posSemidef.mpr (one_sub_FF_psd k m η L)
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  exact ⟨b, hb⟩

/-- Kraus operators of `Φ`. -/
private def Kr (G : Matrix (SLmod k m) (SLmod k m) ℂ) :
    SLmod k m ⊕ (SLmod k m × Fin k) → Matrix (Fin k) (SLmod k m) ℂ
  | Sum.inl y => fun i a => (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * Fdamp k m η L) y a
  | Sum.inr (y, i0) => fun i a => if i = i0 then (((Real.sqrt k : ℝ) : ℂ))⁻¹ * G y a else 0

private lemma sqrtk_sq : (((Real.sqrt k : ℝ) : ℂ))⁻¹ * star ((((Real.sqrt k : ℝ) : ℂ))⁻¹) = (k : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

private lemma Phi_single_kraus (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) (a b : SLmod k m) (i j : Fin k) :
    Phi k m η L (Matrix.single a b 1) i j =
      ∑ x, Kr k m η L G x i a * star (Kr k m η L G x j b) := by
  set F := Fdamp k m η L with hF
  have hFh : Fᴴ = F := (F_herm k m η L).eq
  rw [Phi_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Kr]
  -- first term
  have e1 : (Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m j)ᴴ).trace =
      ∑ y, (Ugen k m i * F) y a * star ((Ugen k m j * F) y b) := by
    rw [show Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m j)ᴴ =
      (Ugen k m i * F) * Matrix.single a b 1 * (F * (Ugen k m j)ᴴ) by simp only [mul_assoc],
      trace_mul_single', mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_comm]
    congr 1
    have : F * (Ugen k m j)ᴴ = (Ugen k m j * F)ᴴ := by rw [conjTranspose_mul, hFh]
    rw [this, conjTranspose_apply]
  have e2 : ((1 - F * F) * Matrix.single a b 1).trace = ∑ y, G y a * star (G y b) := by
    rw [show (1 - F * F) * Matrix.single a b 1 = (1 - F * F) * Matrix.single a b 1 * 1 by rw [mul_one],
      trace_mul_single', one_mul, hG, mul_apply]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [conjTranspose_apply, mul_comm]
  rw [e1, e2]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [star_mul', ← sqrtk_sq k]
    ring
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp only [if_true, star_mul']
        rw [← sqrtk_sq k]; ring
      · intro i0 _ hi0; simp [Ne.symm hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hij]
      symm
      refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun i0 _ => ?_))
      by_cases h1 : i = i0
      · subst h1; simp [hij, Ne.symm hij]
      · simp [h1]

private lemma bell_pure_apply {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (a c b e : n) :
    pureState (bellVec n) (a, c) (b, e) = if a = c ∧ b = e then ((Fintype.card n : ℂ))⁻¹ else 0 := by
  unfold pureState bellVec
  rw [vecMulVec_apply, Pi.star_apply]
  set Dr : ℝ := (Fintype.card n : ℝ) with hDr
  have hD : (0 : ℝ) < Dr := by rw [hDr]; exact_mod_cast Fintype.card_pos
  dsimp only
  by_cases h1 : a = c
  · by_cases h2 : b = e
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, hDr]
      push_cast; rfl
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(a = c ∧ b = e) from fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_neg (show ¬(a = c ∧ b = e) from fun h => h1 h.1)]; simp

private def vK (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (p : (SLmod k m ⊕ (SLmod k m × Fin k)) × (SLmod k m ⊕ (SLmod k m × Fin k)))
    (z : Fin k × Fin k) : ℂ :=
  (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
    ∑ a, Kr k m η L G p.1 z.1 a * Kr k m η L G p.2 z.2 a

private lemma sigma_entry (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) (z w : Fin k × Fin k) :
    tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) z w =
      ∑ p, vK k m η L G p z * star (vK k m η L G p w) := by
  set D : ℂ := (Fintype.card (SLmod k m) : ℂ) with hD
  have hsq : (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹) = D⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  unfold tensorMap
  simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, bell_pure_apply]
  rw [← hD]
  have step : ∀ a b : SLmod k m, ∑ c, ∑ e, (if a = c ∧ b = e then D⁻¹ else 0) *
      (Phi k m η L (Matrix.single a b 1) z.1 w.1 * Phi k m η L (Matrix.single c e 1) z.2 w.2) =
      D⁻¹ * (Phi k m η L (Matrix.single a b 1) z.1 w.1 * Phi k m η L (Matrix.single a b 1) z.2 w.2) := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero (fun e _ => ?_); simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step, Phi_single_kraus k m η L G hG]
  -- RHS
  simp only [vK, star_mul', star_sum]
  rw [Fintype.sum_prod_type]
  have hR : ∀ x x' : SLmod k m ⊕ (SLmod k m × Fin k),
      (((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ * (∑ a, Kr k m η L G x z.1 a * Kr k m η L G x' z.2 a) *
        (star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹) *
          ∑ b, star (Kr k m η L G x w.1 b) * star (Kr k m η L G x' w.2 b)) =
      ∑ a, ∑ b, D⁻¹ * (Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b) * (Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) := by
    intro x x'
    rw [show ∀ (c1 c2 S1 S2 : ℂ), c1 * S1 * (c2 * S2) = (c1 * c2) * (S1 * S2) by intros; ring, hsq,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  simp_rw [hR]
  -- LHS: Σ_a Σ_b D⁻¹ * ((Σ_x ..) * (Σ_x' ..))
  have hL : ∀ a b : SLmod k m, D⁻¹ * ((∑ x, Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b)) *
      (∑ x', Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) =
      ∑ x, ∑ x', D⁻¹ * (Kr k m η L G x z.1 a * star (Kr k m η L G x w.1 b) * (Kr k m η L G x' z.2 a * star (Kr k m η L G x' w.2 b))) := by
    intro a b
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
  simp_rw [hL]
  -- now reorder Σ_a Σ_b Σ_x Σ_x' = Σ_x Σ_x' Σ_a Σ_b
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]

private def Gm (G : Matrix (SLmod k m) (SLmod k m) ℂ) :
    Matrix ((SLmod k m ⊕ (SLmod k m × Fin k)) × (SLmod k m ⊕ (SLmod k m × Fin k))) (Fin k × Fin k) ℂ :=
  fun p w => star (vK k m η L G p w)

private lemma sigma_eq (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) :
    tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) =
      (Gm k m η L G)ᴴ * Gm k m η L G := by
  ext z w
  rw [sigma_entry k m η L G hG, mul_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [conjTranspose_apply]
  show _ = star (star (vK k m η L G p z)) * star (vK k m η L G p w)
  rw [star_star]

private lemma sigma_psd :
    (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))).PosSemidef := by
  obtain ⟨G, hG⟩ := exists_G k m η L
  rw [sigma_eq k m η L G hG]
  exact posSemidef_conjTranspose_mul_self _

private lemma trace_Phi_single (a b : SLmod k m) :
    (Phi k m η L (Matrix.single a b 1)).trace = if a = b then 1 else 0 := by
  set F := Fdamp k m η L with hF
  rw [Matrix.trace]
  simp only [diag_apply, Phi_apply, if_true]
  simp only [← hF]
  have h1 : ∀ i : Fin k, (Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m i)ᴴ).trace =
      (F * F * Matrix.single a b 1).trace := by
    intro i
    rw [show Ugen k m i * F * Matrix.single a b 1 * F * (Ugen k m i)ᴴ =
      Ugen k m i * (F * Matrix.single a b 1 * F) * (Ugen k m i)ᴴ by simp only [mul_assoc],
      trace_UXU, Matrix.trace_mul_cycle]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [nsmul_eq_mul, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ hk0, mul_inv_cancel_left₀ hk0, add_sub_cancel]
  rw [Matrix.trace]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a]
    · simp
    · intro y _ hy; simp [Matrix.single_apply, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    simp only [diag_apply, Matrix.single_apply]
    by_cases hy : a = y
    · subst hy; simp [h, Ne.symm h]
    · simp [hy]

private lemma sigma_trace :
    (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m)))).trace = 1 := by
  unfold tensorMap
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, trace_Phi_single,
    bell_pure_apply, smul_eq_mul]
  set D : ℂ := (Fintype.card (SLmod k m) : ℂ) with hDdef
  have hD : D ≠ 0 := by rw [hDdef]; exact_mod_cast Fintype.card_ne_zero
  have step : ∀ a b : SLmod k m, ∑ c, ∑ e, (if a = c ∧ b = e then D⁻¹ else 0) *
      ((if a = b then (1 : ℂ) else 0) * (if c = e then 1 else 0)) = if a = b then D⁻¹ else 0 := by
    intro a b
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · by_cases h : a = b <;> simp [h]
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; refine Finset.sum_eq_zero (fun e _ => ?_); simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [step]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [hDdef]
  field_simp

private lemma overlap_eq (G : Matrix (SLmod k m) (SLmod k m) ℂ)
    (hG : 1 - Fdamp k m η L * Fdamp k m η L = Gᴴ * G) :
    (star (bellVec (Fin k)) ⬝ᵥ
      (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ bellVec (Fin k))).re =
      ∑ p, ‖(Gm k m η L G *ᵥ bellVec (Fin k)) p‖ ^ 2 := by
  rw [sigma_eq k m η L G hG, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma Gm_bell_inl (G : Matrix (SLmod k m) (SLmod k m) ℂ) (y y' : SLmod k m) :
    (Gm k m η L G *ᵥ bellVec (Fin k)) (Sum.inl y, Sum.inl y') =
      ((((Real.sqrt k)⁻¹ * (Real.sqrt (Fintype.card (SLmod k m)))⁻¹ * (k : ℝ)⁻¹ : ℝ)) : ℂ) *
        star ((∑ i, Ugen k m i * Fdamp k m η L * Fdamp k m η L * (Ugen k m i)ᴴ) y y') := by
  set F := Fdamp k m η L with hF
  have hFt : Fᵀ = F := F_transpose k m η L
  simp only [mulVec, dotProduct, Gm, vK, bellVec, Kr]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k, ∑ j : Fin k, star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
        ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m j * F) y' a)) *
      (if i = j then (((Real.sqrt (Fintype.card (Fin k)) : ℝ) : ℂ))⁻¹ else 0) =
      star ((((Real.sqrt (Fintype.card (SLmod k m)) : ℝ) : ℂ))⁻¹ *
      ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
        ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y' a)) *
      (((Real.sqrt (Fintype.card (Fin k)) : ℝ) : ℂ))⁻¹ := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [] at hinner ⊢
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  rw [Matrix.sum_apply, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hprod : ∑ a, (Ugen k m i * F) y a * (Ugen k m i * F) y' a =
      (Ugen k m i * F * F * (Ugen k m i)ᴴ) y y' := by
    have : Ugen k m i * F * F * (Ugen k m i)ᴴ = (Ugen k m i * F) * (Ugen k m i * F)ᵀ := by
      rw [transpose_mul, hFt]
      unfold Ugen
      rw [lamG_transpose]
      simp only [mul_assoc]
    rw [this, mul_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [transpose_apply]
  have e : ∑ a, (((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y a *
      ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (Ugen k m i * F) y' a) =
      ((((Real.sqrt k : ℝ) : ℂ))⁻¹ * (((Real.sqrt k : ℝ) : ℂ))⁻¹) *
        ∑ a, (Ugen k m i * F) y a * (Ugen k m i * F) y' a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  rw [e, hprod]
  simp only [star_mul', Fintype.card_fin, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hk : ((Real.sqrt k : ℝ) : ℂ)⁻¹ * ((Real.sqrt k : ℝ) : ℂ)⁻¹ = ((k : ℝ)⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    try push_cast
    try rfl
  rw [hk]
  push_cast
  ring

private lemma overlap_ge :
    (ntr (Fdamp k m η L * Fdamp k m η L)).re ^ 2 / k ≤
      (star (bellVec (Fin k)) ⬝ᵥ
        (tensorMap (Phi k m η L) (Phi k m η L) (pureState (bellVec (SLmod k m))) *ᵥ
          bellVec (Fin k))).re := by
  obtain ⟨G, hG⟩ := exists_G k m η L
  rw [overlap_eq k m η L G hG]
  set F := Fdamp k m η L with hF
  set u := Gm k m η L G *ᵥ bellVec (Fin k) with hu
  set B : Matrix (SLmod k m) (SLmod k m) ℂ := ∑ i, Ugen k m i * F * F * (Ugen k m i)ᴴ with hB
  set Dn : ℝ := (Fintype.card (SLmod k m) : ℝ) with hDn
  have hD0 : 0 < Dn := by rw [hDn]; exact_mod_cast Fintype.card_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  set c : ℝ := (Real.sqrt k)⁻¹ * (Real.sqrt Dn)⁻¹ * (k : ℝ)⁻¹ with hc
  have hc2 : c ^ 2 = 1 / (k ^ 3 * Dn) := by
    rw [hc, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, Real.sq_sqrt hk0.le, Real.sq_sqrt hD0.le]
    field_simp
  -- restrict to inl-inl pairs
  have h1 : ∑ y, ∑ y', ‖u (Sum.inl y, Sum.inl y')‖ ^ 2 ≤ ∑ p, ‖u p‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ z : SLmod k m × Fin k, ∑ x', ‖u (Sum.inr z, x')‖ ^ 2 := by positivity
    refine le_trans ?_ (le_add_of_nonneg_right hnn)
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [Fintype.sum_sum_type]
    have hnn2 : 0 ≤ ∑ z : SLmod k m × Fin k, ‖u (Sum.inl y, Sum.inr z)‖ ^ 2 := by positivity
    exact le_add_of_nonneg_right hnn2
  have h2 : ∀ y y', ‖u (Sum.inl y, Sum.inl y')‖ ^ 2 = c ^ 2 * ‖B y y'‖ ^ 2 := by
    intro y y'
    rw [hu, Gm_bell_inl, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow]
  simp_rw [h2] at h1
  have h3 : ∑ y, c ^ 2 * ‖B y y‖ ^ 2 ≤ ∑ y, ∑ y', c ^ 2 * ‖B y y'‖ ^ 2 := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact Finset.single_le_sum (f := fun y' => c ^ 2 * ‖B y y'‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ y)
  have h4 : ∑ y, c ^ 2 * ((B y y).re) ^ 2 ≤ ∑ y, c ^ 2 * ‖B y y‖ ^ 2 := by
    refine Finset.sum_le_sum (fun y _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Complex.abs_re_le_norm (B y y)
    nlinarith [abs_nonneg (B y y).re, sq_abs (B y y).re]
  have h5 : (∑ y, (B y y).re) ^ 2 ≤ Dn * ∑ y, ((B y y).re) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y : SLmod k m => (B y y).re)
    simpa [hDn] using this
  have htrB : ∑ y, (B y y).re = k * (F * F).trace.re := by
    have : B.trace = (k : ℂ) * (F * F).trace := by
      rw [hB, Matrix.trace_sum]
      have e : ∀ i : Fin k, (Ugen k m i * F * F * (Ugen k m i)ᴴ).trace = (F * F).trace := by
        intro i
        rw [show Ugen k m i * F * F * (Ugen k m i)ᴴ = Ugen k m i * (F * F) * (Ugen k m i)ᴴ by
          simp only [mul_assoc], trace_UXU]
      simp_rw [e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h' := congrArg Complex.re this
    rw [Matrix.trace, Complex.re_sum] at h'
    simpa using h'
  have hntr : (ntr (F * F)).re = (F * F).trace.re / Dn := by
    unfold ntr
    rw [hDn]
    rw [show ((Fintype.card (SLmod k m) : ℂ)) = (((Fintype.card (SLmod k m) : ℝ)) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
  rw [hntr]
  have key : c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn ≤ ∑ p, ‖u p‖ ^ 2 := by
    calc c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn = c ^ 2 * (∑ y, (B y y).re) ^ 2 / Dn := by rw [htrB]
      _ ≤ c ^ 2 * (Dn * ∑ y, ((B y y).re) ^ 2) / Dn := by gcongr
      _ = ∑ y, c ^ 2 * ((B y y).re) ^ 2 := by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]; congr 1; ext y; field_simp
      _ ≤ _ := h4.trans (h3.trans h1)
  calc ((F * F).trace.re / Dn) ^ 2 / k = c ^ 2 * (k * (F * F).trace.re) ^ 2 / Dn := by
        rw [hc2]; field_simp
    _ ≤ _ := key

end Kraus

section EntropyUB

private lemma log_ge_one_sub_inv (x : ℝ) (hx : 0 < x) : 1 - 1 / x ≤ Real.log x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / x by positivity)
  rw [one_div, Real.log_inv] at this
  rw [one_div]; linarith

private lemma negMulLog_le_one_sub (s : ℝ) (hs : 0 ≤ s) : Real.negMulLog s ≤ 1 - s := by
  rcases hs.lt_or_eq with h | h
  · have := log_ge_one_sub_inv s h
    simp only [Real.negMulLog]
    have e : s * (1 - 1 / s) = s - 1 := by field_simp
    nlinarith
  · subst h; simp

private lemma xlogx_tangent (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    a * Real.log a + (Real.log a + 1) * (x - a) ≤ x * Real.log x := by
  have h := log_ge_one_sub_inv (x / a) (by positivity)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have e : x * (1 - 1 / (x / a)) = x - a := by field_simp
  nlinarith

private lemma entropy_ub {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) (Ω : ι → ℂ) (hΩ : ∑ z, ‖Ω z‖ ^ 2 = 1)
    (k : ℕ) (hk2 : 2 ≤ k) (hcard : Fintype.card ι = k ^ 2) (c1 : ℝ) (hc1k : 1 / (k : ℝ) ≤ c1)
    (hc11 : c1 ≤ 1) (hov : c1 / k ≤ (star Ω ⬝ᵥ (σ *ᵥ Ω)).re) :
    vonNeumann σ ≤ 2 * Real.log k - (c1 * Real.log k - 1) / k := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlam
  have hk0 : (0 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                               linarith
  have hk1 : (1 : ℝ) < k := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                               linarith
  have hc10 : 0 < c1 := lt_of_lt_of_le (by positivity) hc1k
  have hspec : spec σ = (Finset.univ : Finset ι).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlam]
  have hvN : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
    unfold vonNeumann
    rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlam]; try push_cast; try rfl
    exact_mod_cast h'
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, hcard]; positivity
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ lam hne
  set l0 := lam i0 with hl0
  -- Rayleigh bound
  have hray : (star Ω ⬝ᵥ (σ *ᵥ Ω)).re ≤ l0 := by
    have hst := hH.spectral_theorem
    set U := hH.eigenvectorUnitary with hU
    rw [Unitary.conjStarAlgAut_apply] at hst
    set w := (star (U : Matrix ι ι ℂ)) *ᵥ Ω with hw
    have hUU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.mul_star_self_of_mem U.2
    have e1 : star Ω ⬝ᵥ (σ *ᵥ Ω) = ∑ i, ((lam i : ℝ) : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hst]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      have : star Ω ᵥ* (U : Matrix ι ι ℂ) = star w := by
        rw [hw, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
      rw [this]
      simp only [dotProduct, mulVec_diagonal, Function.comp, Pi.star_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [hlam]; ring
    have e2 : ∑ i, ‖w i‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (show star w ⬝ᵥ w = star Ω ⬝ᵥ Ω by
        rw [hw, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_eq_conjTranspose,
          conjTranspose_conjTranspose, ← star_eq_conjTranspose, hUU, one_mulVec])
      simp only [dotProduct, Pi.star_apply, Complex.re_sum] at h
      rw [← hΩ]
      convert h using 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [e1, Complex.re_sum]
    calc ∑ i, (((lam i : ℝ) : ℂ) * (star (w i) * w i)).re = ∑ i, lam i * ‖w i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Complex.star_def, Complex.conj_mul']
          norm_cast
      _ ≤ ∑ i, l0 * ‖w i‖ ^ 2 := by
          gcongr with i _
          exact hi0 i (Finset.mem_univ _)
      _ = l0 := by rw [← Finset.mul_sum, e2, mul_one]
  have hl0a : c1 / k ≤ l0 := hov.trans hray
  have hl0pos : 0 < l0 := lt_of_lt_of_le (by positivity) hl0a
  -- tail
  set t := (Finset.univ : Finset ι).erase i0 with ht
  set nn : ℝ := ((k ^ 2 - 1 : ℕ) : ℝ) with hnn
  have hcardt : (t.card : ℝ) = nn := by
    rw [ht, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hk2' : 1 ≤ k ^ 2 - 1 := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  have hnnpos : (1 : ℝ) ≤ nn := by rw [hnn]; exact_mod_cast hk2'
  have hnn_le : nn ≤ (k : ℝ) ^ 2 := by
    rw [hnn]; push_cast [Nat.cast_sub (show 1 ≤ k ^ 2 by nlinarith)]; linarith
  set ssum := ∑ i ∈ t, lam i with hssum
  have hs : ssum = 1 - l0 := by
    rw [hssum, ht, ← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; ring
  have hs0 : 0 ≤ ssum := Finset.sum_nonneg (fun i _ => h0 i)
  have hjensen : ∑ i ∈ t, Real.negMulLog (lam i) ≤ nn * Real.negMulLog (ssum / nn) := by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / nn) (p := lam)
      (fun i _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, hcardt]; field_simp)
      (fun i _ => Set.mem_Ici.mpr (h0 i))
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
    rw [show 1 / nn * ssum = ssum / nn by ring] at hj
    have := mul_le_mul_of_nonneg_left hj (show 0 ≤ nn by linarith)
    rw [← mul_assoc, mul_one_div_cancel (by linarith : nn ≠ 0), one_mul] at this
    exact this
  have htail : nn * Real.negMulLog (ssum / nn) ≤ Real.negMulLog ssum + ssum * (2 * Real.log k) := by
    rcases hs0.lt_or_eq with hsp | hsz
    · simp only [Real.negMulLog]
      rw [Real.log_div hsp.ne' (by linarith)]
      have hlog : Real.log nn ≤ 2 * Real.log k := by
        have e2 : 2 * Real.log k = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
        rw [e2]; exact Real.log_le_log (by linarith) hnn_le
      have e : nn * (-(ssum / nn) * (Real.log ssum - Real.log nn)) =
          -ssum * Real.log ssum + ssum * Real.log nn := by field_simp; ring
      rw [e]
      nlinarith
    · rw [← hsz]; simp
  have hsplit : ∑ i, Real.negMulLog (lam i) = Real.negMulLog l0 + ∑ i ∈ t, Real.negMulLog (lam i) := by
    rw [ht, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hH1 : vonNeumann σ ≤ Real.negMulLog l0 + (1 - ssum) + ssum * (2 * Real.log k) := by
    rw [hvN, hsplit]
    have := negMulLog_le_one_sub ssum hs0
    linarith
  rw [hs] at hH1
  -- final inequality
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1.le
  have ha : 0 < c1 / k := by positivity
  have htan := xlogx_tangent l0 (c1 / k) hl0pos ha
  have hka : 0 ≤ Real.log (c1 / k) + 2 * Real.log k := by
    have e2 : 2 * Real.log k = Real.log ((k : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
    rw [e2, ← Real.log_mul ha.ne' (by positivity)]
    apply Real.log_nonneg
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    have hck : 1 ≤ c1 * k := by
      have := hc1k
      rw [div_le_iff₀ hk0] at this
      linarith
    nlinarith
  have hc1log := log_ge_one_sub_inv c1 hc10
  have hc1log' : c1 - 1 ≤ c1 * Real.log c1 := by
    have e : c1 * (1 - 1 / c1) = c1 - 1 := by field_simp
    nlinarith
  have hlogck : Real.log (c1 / k) = Real.log c1 - Real.log k := Real.log_div hc10.ne' hk0.ne'
  simp only [Real.negMulLog] at hH1
  -- φ(l0) ≥ φ(a)
  have hphi : (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) ≤
      l0 * (Real.log l0 + 2 * Real.log k - 1) := by
    have hm := mul_nonneg (sub_nonneg.mpr hl0a) hka
    have e1 : l0 * (Real.log l0 + 2 * Real.log k - 1) - (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1)
        = (l0 * Real.log l0 - ((c1 / k) * Real.log (c1 / k) + (Real.log (c1 / k) + 1) * (l0 - c1 / k)))
          + (l0 - c1 / k) * (Real.log (c1 / k) + 2 * Real.log k) := by ring
    have : 0 ≤ l0 * (Real.log l0 + 2 * Real.log k - 1) -
        (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) := by
      rw [e1]; linarith
    linarith
  have hphia : (c1 * Real.log k - 1) / k ≤ (c1 / k) * (Real.log (c1 / k) + 2 * Real.log k - 1) := by
    rw [hlogck]
    rw [div_le_iff₀ hk0]
    have e : c1 / k * (Real.log c1 - Real.log k + 2 * Real.log k - 1) * k =
        c1 * Real.log c1 + c1 * Real.log k - c1 := by field_simp; ring
    rw [e]
    linarith
  have e3 : -l0 * Real.log l0 + (1 - (1 - l0)) + (1 - l0) * (2 * Real.log k) =
      2 * Real.log k - l0 * (Real.log l0 + 2 * Real.log k - 1) := by ring
  rw [e3] at hH1
  linarith

end EntropyUB

end


end P43

namespace RB
open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder
noncomputable section

section Renyi

private lemma log_rpow_self (x : ℝ) (hx : 0 ≤ x) : Real.log (x ^ x) = x * Real.log x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.log_rpow h x
  · subst h; simp

private lemma rpow_self_pos (x : ℝ) (hx : 0 ≤ x) : 0 < x ^ x := by
  rcases hx.lt_or_eq with h | h
  · exact Real.rpow_pos_of_pos h x
  · subst h; simp

lemma renyi_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hS2 : ∑ s, ∑ t, ‖σ s t‖ ^ 2 ≤ a) (hlam : ∀ i, hσ.1.eigenvalues i ≤ c) (hop : opNorm σ ≤ c) :
    (∀ p : ℝ, 0 < p → p ≤ 2 → -Real.log a ≤ renyi (ENNReal.ofReal p) σ) ∧
    (∀ p : ℝ, 2 ≤ p → -(1 / (p - 1)) * Real.log a - (p - 2) / (p - 1) * Real.log c ≤
      renyi (ENNReal.ofReal p) σ) ∧
    -Real.log c ≤ renyi ⊤ σ := by
  have hH := hσ.1
  set lam := hH.eigenvalues with hlamdef
  have hspec : spec σ = (Finset.univ : Finset ι).val.map lam := by
    unfold spec
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    refine Multiset.map_congr rfl (fun i _ => ?_)
    simp [hlamdef]
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h' : ((∑ i, lam i : ℝ) : ℂ) = 1 := by rw [this, hlamdef]; try push_cast; try rfl
    exact_mod_cast h'
  have h2 : ∑ i, lam i * lam i = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
    have hA : (σ * σ).trace = ∑ i, ∑ j, (((‖σ i j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.trace]
      simp only [diag_apply, mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have := congrFun (congrFun hH j) i
      simp only [conjTranspose_apply] at this
      rw [← this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      try push_cast
      try ring
    have hB : (σ * σ).trace = ∑ i, ((lam i * lam i : ℝ) : ℂ) := by
      have hst := hH.spectral_theorem
      rw [hst, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, ← mul_assoc,
        Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
      simp [hlamdef]
    have := hA.symm.trans hB
    have h' : ((∑ i, ∑ j, ‖σ i j‖ ^ 2 : ℝ) : ℂ) = ((∑ i, lam i * lam i : ℝ) : ℂ) := by
      exact_mod_cast this
    exact_mod_cast h'.symm
  set S := ∑ i, lam i * lam i with hS
  have hSa : S ≤ a := h2.trans_le hS2
  set T := Finset.univ.filter (fun i => 0 < lam i) with hT
  have hT1 : ∑ i ∈ T, lam i = 1 := by
    rw [hT, Finset.sum_filter, ← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have := h0 i; push Not at hi; linarith
  have hTS : ∑ i ∈ T, lam i * lam i = S := by
    rw [hT, Finset.sum_filter, hS]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have := h0 i; push Not at hi; have : lam i = 0 := by linarith
      rw [this]; ring
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hT1
    norm_num at hT1
  have hSpos : 0 < S := by
    rw [← hTS]
    obtain ⟨i, hi⟩ := hTne
    have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => lam i * lam i)
      (fun j _ => mul_nonneg (h0 j) (h0 j)) hi)
  have hsum_p : ∀ p : ℝ, (((spec σ).filter (fun x => 0 < x)).map (fun x => x ^ p)).sum =
      ∑ i ∈ T, lam i ^ p := by
    intro p
    rw [hspec, Multiset.filter_map, Multiset.map_map, hT, Finset.sum_eq_multiset_sum]
    rfl
  -- entropy bound (p = 1)
  have hvN : -Real.log S ≤ vonNeumann σ := by
    have hvN' : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
      unfold vonNeumann
      rw [hspec, Multiset.map_map, Finset.sum_eq_multiset_sum]
      rfl
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam lam (fun i _ => h0 i) h1
      (fun i _ => h0 i)
    have hpos : 0 < ∏ i, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
    have hlog := Real.log_le_log hpos hamgm
    rw [Real.log_prod (fun i _ => (rpow_self_pos _ (h0 i)).ne')] at hlog
    simp_rw [log_rpow_self _ (h0 _)] at hlog
    rw [hvN']
    simp only [Real.negMulLog]
    have : ∑ i, -lam i * Real.log (lam i) = - ∑ i, lam i * Real.log (lam i) := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
    rw [this]
    linarith
  have hlogS : -Real.log a ≤ -Real.log S := neg_le_neg (Real.log_le_log hSpos hSa)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
    have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    unfold renyi
    rw [if_neg hp0]
    by_cases hp1 : p = 1
    · subst hp1
      rw [ENNReal.ofReal_one, if_pos rfl]
      linarith
    · have hp1' : ENNReal.ofReal p ≠ 1 := by
        intro h; apply hp1
        have := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one] at this; exact this
      rw [if_neg hp1', if_neg hpT, ENNReal.toReal_ofReal hp.le, hsum_p]
      rcases lt_or_gt_of_ne hp1 with hlt | hgt
      · -- p < 1: Σ λ^p ≥ S^(p-1)
        have hG := Real.geom_mean_le_arith_mean_weighted T lam lam (fun i _ => h0 i) hT1 (fun i _ => h0 i)
        have hG2 := Real.geom_mean_le_arith_mean_weighted T lam (fun i => lam i ^ (p - 1))
          (fun i _ => h0 i) hT1 (fun i _ => Real.rpow_nonneg (h0 i) _)
        have hprodpos : 0 < ∏ i ∈ T, lam i ^ lam i := Finset.prod_pos (fun i _ => rpow_self_pos _ (h0 i))
        have e1 : ∏ i ∈ T, (lam i ^ (p - 1)) ^ lam i = (∏ i ∈ T, lam i ^ lam i) ^ (p - 1) := by
          rw [← Real.finsetProd_rpow _ _ (fun i _ => (rpow_self_pos _ (h0 i)).le)]
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul hi'.le, ← Real.rpow_mul hi'.le, mul_comm]
        have e2 : ∑ i ∈ T, lam i * lam i ^ (p - 1) = ∑ i ∈ T, lam i ^ p := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [Real.rpow_sub_one hi'.ne']; field_simp
        rw [e1, e2] at hG2
        rw [hTS] at hG
        have hG3 : S ^ (p - 1) ≤ (∏ i ∈ T, lam i ^ lam i) ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hprodpos hG (by linarith)
        have hP : S ^ (p - 1) ≤ ∑ i ∈ T, lam i ^ p := hG3.trans hG2
        have hPpos : 0 < ∑ i ∈ T, lam i ^ p := lt_of_lt_of_le (Real.rpow_pos_of_pos hSpos _) hP
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos hSpos _) hP
        rw [Real.log_rpow hSpos] at hlog
        have hc1 : 0 < (1 - p)⁻¹ := inv_pos.mpr (by linarith)
        have : (1 - p)⁻¹ * ((p - 1) * Real.log S) = -Real.log S := by field_simp; ring
        calc -Real.log a ≤ -Real.log S := hlogS
          _ = (1 - p)⁻¹ * ((p - 1) * Real.log S) := this.symm
          _ ≤ (1 - p)⁻¹ * Real.log (∑ i ∈ T, lam i ^ p) := mul_le_mul_of_nonneg_left hlog hc1.le
      · -- 1 < p ≤ 2: Σ λ^p ≤ S^(p-1)
        have hq : 1 ≤ 1 / (p - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hJ := Real.rpow_arith_mean_le_arith_mean_rpow T lam (fun i => lam i ^ (p - 1))
          (fun i _ => h0 i) hT1 (fun i _ => Real.rpow_nonneg (h0 i) _) hq
        have e1 : ∑ i ∈ T, lam i * (lam i ^ (p - 1)) ^ (1 / (p - 1)) = S := by
          rw [← hTS]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [← Real.rpow_mul hi'.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        have e2 : ∑ i ∈ T, lam i * lam i ^ (p - 1) = ∑ i ∈ T, lam i ^ p := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          rw [Real.rpow_sub_one hi'.ne']; field_simp
        rw [e1, e2] at hJ
        have hPpos : 0 < ∑ i ∈ T, lam i ^ p := by
          obtain ⟨i, hi⟩ := hTne
          have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
          exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi' p) (Finset.single_le_sum
            (f := fun i => lam i ^ p) (fun j hj => Real.rpow_nonneg (h0 j) _) hi)
        have hP : ∑ i ∈ T, lam i ^ p ≤ S ^ (p - 1) := by
          have := Real.rpow_le_rpow (by positivity) hJ (show 0 ≤ p - 1 by linarith)
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at this
          exact this
        have hlog := Real.log_le_log hPpos hP
        rw [Real.log_rpow hSpos] at hlog
        have hc1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
        have : (1 - p)⁻¹ * ((p - 1) * Real.log S) = -Real.log S := by field_simp; ring
        calc -Real.log a ≤ -Real.log S := hlogS
          _ = (1 - p)⁻¹ * ((p - 1) * Real.log S) := this.symm
          _ ≤ (1 - p)⁻¹ * Real.log (∑ i ∈ T, lam i ^ p) := mul_le_mul_of_nonpos_left hlog hc1.le
  · intro p hp2
    have hp : 0 < p := by linarith
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
    have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp1' : ENNReal.ofReal p ≠ 1 := by
      intro h
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one] at this; linarith
    unfold renyi
    rw [if_neg hp0, if_neg hp1', if_neg hpT, ENNReal.toReal_ofReal hp.le, hsum_p]
    have hP : ∑ i ∈ T, lam i ^ p ≤ c ^ (p - 2) * S := by
      rw [← hTS, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
      have e : lam i ^ p = lam i ^ (p - 2) * (lam i * lam i) := by
        rw [Real.rpow_sub hi', Real.rpow_two]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 i) (hlam i) (by linarith))
        (mul_nonneg (h0 i) (h0 i))
    have hPpos : 0 < ∑ i ∈ T, lam i ^ p := by
      obtain ⟨i, hi⟩ := hTne
      have hi' : 0 < lam i := (Finset.mem_filter.mp hi).2
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi' p) (Finset.single_le_sum
        (f := fun i => lam i ^ p) (fun j hj => Real.rpow_nonneg (h0 j) _) hi)
    have hP' : ∑ i ∈ T, lam i ^ p ≤ c ^ (p - 2) * a :=
      hP.trans (mul_le_mul_of_nonneg_left hSa (Real.rpow_nonneg hc.le _))
    have hlog := Real.log_le_log hPpos hP'
    rw [Real.log_mul (Real.rpow_pos_of_pos hc _).ne' ha.ne', Real.log_rpow hc] at hlog
    have hc1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have e : (1 - p)⁻¹ * ((p - 2) * Real.log c + Real.log a) =
        -(1 / (p - 1)) * Real.log a - (p - 2) / (p - 1) * Real.log c := by
      have : (p - 1) ≠ 0 := by linarith
      have : (1 - p) ≠ 0 := by linarith
      field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonpos_left hlog hc1.le
  · unfold renyi
    rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
    have hpos : 0 < opNorm σ := by
      unfold opNorm
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      apply norm_pos_iff.mpr
      intro h0
      rw [h0, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    exact neg_le_neg (Real.log_le_log hpos hop)

end Renyi

section RenyiGen

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_eig (Z : Matrix n n ℂ) (hZ : Z.IsHermitian) :
    spec Z = (Finset.univ : Finset n).val.map hZ.eigenvalues := by
  unfold spec
  rw [hZ.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  refine Multiset.map_congr rfl (fun i _ => ?_)
  simp

lemma renyi_eig (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) (p : ℝ) (hp : 0 < p) (hp1 : p ≠ 1) :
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

lemma renyi_eig_one (Z : Matrix n n ℂ) (hZ : Z.PosSemidef) :
    renyi (ENNReal.ofReal 1) Z = ∑ i, Real.negMulLog (hZ.1.eigenvalues i) := by
  unfold renyi
  rw [ENNReal.ofReal_one, if_neg one_ne_zero, if_pos rfl]
  unfold vonNeumann
  rw [spec_eig Z hZ.1, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

lemma renyi_eig_top (Z : Matrix n n ℂ) : renyi ⊤ Z = - Real.log ‖Z‖ := by
  unfold renyi
  rw [if_neg ENNReal.top_ne_zero, if_neg ENNReal.top_ne_one, if_pos rfl]
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM]

lemma log_jensen (T : Finset n) (w x : n → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) (hw1 : ∑ i ∈ T, w i = 1)
    (hx : ∀ i ∈ T, 0 < x i) : ∑ i ∈ T, w i * Real.log (x i) ≤ Real.log (∑ i ∈ T, w i * x i) := by
  have h := Real.geom_mean_le_arith_mean_weighted T w x hw hw1 (fun i hi => (hx i hi).le)
  have hpos : 0 < ∏ i ∈ T, x i ^ w i := Finset.prod_pos (fun i hi => Real.rpow_pos_of_pos (hx i hi) _)
  have := Real.log_le_log hpos h
  rw [Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hx i hi) _).ne')] at this
  calc ∑ i ∈ T, w i * Real.log (x i) = ∑ i ∈ T, Real.log (x i ^ w i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Real.log_rpow (hx i hi)]
    _ ≤ _ := this

end RenyiGen

end
end RB

namespace C12

open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

section gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eig_bound (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) (c : ℝ) (hc : 0 ≤ c)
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

lemma quad_D (D : Matrix ι ι ℂ) (y : ι → ℂ) :
    ‖star y ⬝ᵥ (D *ᵥ y)‖ ≤ Real.sqrt (∑ i, ∑ j, ‖D i j‖ ^ 2) * ∑ s, ‖y s‖ ^ 2 := by
  have h1 : ‖star y ⬝ᵥ (D *ᵥ y)‖ ≤ ∑ i, ∑ j, ‖D i j‖ * (‖y i‖ * ‖y j‖) := by
    calc ‖star y ⬝ᵥ (D *ᵥ y)‖ = ‖∑ i, star (y i) * (D *ᵥ y) i‖ := rfl
      _ ≤ ∑ i, ‖star (y i) * (D *ᵥ y) i‖ := norm_sum_le _ _
      _ = ∑ i, ‖y i‖ * ‖(D *ᵥ y) i‖ := by simp only [norm_mul, norm_star]
      _ ≤ ∑ i, ‖y i‖ * ∑ j, ‖D i j‖ * ‖y j‖ := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          calc ‖(D *ᵥ y) i‖ = ‖∑ j, D i j * y j‖ := rfl
            _ ≤ ∑ j, ‖D i j * y j‖ := norm_sum_le _ _
            _ = ∑ j, ‖D i j‖ * ‖y j‖ := by simp only [norm_mul]
      _ = ∑ i, ∑ j, ‖D i j‖ * (‖y i‖ * ‖y j‖) := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ i, ∑ j, ‖D i j‖ * (‖y i‖ * ‖y j‖) ≤
      Real.sqrt (∑ i, ∑ j, ‖D i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, (‖y i‖ * ‖y j‖) ^ 2) := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖D i j‖ * (‖y i‖ * ‖y j‖)),
      ← Fintype.sum_prod_type' (fun i j => ‖D i j‖ ^ 2),
      ← Fintype.sum_prod_type' (fun i j => (‖y i‖ * ‖y j‖) ^ 2)]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h3 : ∑ i, ∑ j, (‖y i‖ * ‖y j‖) ^ 2 = (∑ s, ‖y s‖ ^ 2) ^ 2 := by
    rw [sq (∑ s, ‖y s‖ ^ 2), Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  rw [h3, Real.sqrt_sq (by positivity)] at h2
  linarith

end gen

end C12

namespace C12

open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

section phi

variable {k m η : ℕ} [NeZero k] {L : ℝ}

/-- Lower bounds on the Rényi entropies of `Φ(ρ)` (Appendix A, (A.4)–(A.7)). -/
lemma phi_lower (hm : 1 ≤ m) (hL : 3 < L) (ε : ℝ) (hε : ε < 1) (hnet : IsEpsNet (Fin k) η ε)
    (ρ : Matrix (SLmod k m) (SLmod k m) ℂ) (hρ : IsDensity ρ) :
    (∀ p : ℝ, 0 < p → p ≤ 2 →
      -Real.log (1 / k + (L / (1 - ε) / k) ^ 2) ≤ renyi (ENNReal.ofReal p) (Phi k m η L ρ)) ∧
    (∀ p : ℝ, 2 ≤ p → -(1 / (p - 1)) * Real.log (1 / k + (L / (1 - ε) / k) ^ 2) -
        (p - 2) / (p - 1) * Real.log (1 / k + L / (1 - ε) / k) ≤ renyi (ENNReal.ofReal p) (Phi k m η L ρ)) ∧
    -Real.log (1 / k + L / (1 - ε) / k) ≤ renyi ⊤ (Phi k m η L ρ) := by
  obtain ⟨hσpsd, hσtr, hσdiag, hS⟩ := P42.hs_bound k m η L hm hL ε hε hnet ρ hρ
  set σ := Phi k m η L ρ with hσdef
  set C := L / (1 - ε) / k with hC
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hC0 : 0 ≤ C := by
    rw [hC]; have : 0 < 1 - ε := by linarith
    have : 0 < L := by linarith
    positivity
  set D : Matrix (Fin k) (Fin k) ℂ := σ - (k : ℂ)⁻¹ • 1 with hDdef
  have hDd : ∀ i, D i i = 0 := by intro i; simp [hDdef, hσdiag]
  have hS2 : ∑ s, ∑ t, ‖σ s t‖ ^ 2 ≤ 1 / k + C ^ 2 := by
    have e : ∀ i j, ‖σ i j‖ ^ 2 = ‖D i j‖ ^ 2 + (if i = j then ((k : ℝ)⁻¹) ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h
        rw [hDd, hσdiag, if_pos rfl]
        simp
      · rw [if_neg h, add_zero]
        simp [hDdef, h]
    simp_rw [e, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) * ((k : ℝ)⁻¹) ^ 2 = 1 / k := by field_simp
    rw [this]
    linarith
  have hquad : ∀ y : Fin k → ℂ, (star y ⬝ᵥ (σ *ᵥ y)).re ≤ (1 / k + C) * ∑ s, ‖y s‖ ^ 2 := by
    intro y
    have e : σ = (k : ℂ)⁻¹ • 1 + D := by rw [hDdef]; abel
    rw [e, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul]
    have h1 : (((k : ℂ)⁻¹ • (star y ⬝ᵥ y)) : ℂ).re = 1 / k * ∑ s, ‖y s‖ ^ 2 := by
      rw [smul_eq_mul]
      have : star y ⬝ᵥ y = ((∑ s, ‖y s‖ ^ 2 : ℝ) : ℂ) := by
        unfold dotProduct; push_cast
        apply Finset.sum_congr rfl; intro s _
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [this, show ((k : ℂ))⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have h2 : (star y ⬝ᵥ (D *ᵥ y)).re ≤ C * ∑ s, ‖y s‖ ^ 2 := by
      have := quad_D D y
      have hsq : Real.sqrt (∑ i, ∑ j, ‖D i j‖ ^ 2) ≤ C := by
        rw [Real.sqrt_le_left hC0]; exact hS
      calc (star y ⬝ᵥ (D *ᵥ y)).re ≤ ‖star y ⬝ᵥ (D *ᵥ y)‖ := Complex.re_le_norm _
        _ ≤ Real.sqrt (∑ i, ∑ j, ‖D i j‖ ^ 2) * ∑ s, ‖y s‖ ^ 2 := this
        _ ≤ C * ∑ s, ‖y s‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
    rw [h1]; linarith
  obtain ⟨hlam, hop⟩ := eig_bound σ hσpsd (1 / k + C) (by positivity) hquad
  exact RB.renyi_bounds σ hσpsd hσtr (1 / k + C ^ 2) (1 / k + C) (by positivity) (by positivity) hS2 hlam hop

end phi

end C12

namespace C12

open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

section mono

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma mono_one (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (p : ℝ) (hp : 1 < p) :
    (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ ∑ i, Real.negMulLog (lam i) := by
  set T := Finset.univ.filter (fun i => 0 < lam i) with hT
  have hzero : ∀ i, i ∉ T → lam i = 0 := by
    intro i hi
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (h0 i)
  have hsumT : ∑ i ∈ T, lam i = 1 := by
    rw [← h1, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · exact (hzero i (by simp [hT, h])).symm
  have hpow : ∑ i, lam i ^ p = ∑ i ∈ T, lam i * lam i ^ (p - 1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · rw [← Real.rpow_one_add' (h0 i) (by linarith)]; congr 1; ring
    · rw [hzero i (by simp [hT, h]), Real.zero_rpow (by linarith)]
  have hneg : ∑ i, Real.negMulLog (lam i) = ∑ i ∈ T, Real.negMulLog (lam i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · rw [hzero i (by simp [hT, h])]; simp
  have hj := RB.log_jensen T lam (fun i => lam i ^ (p - 1)) (fun i _ => h0 i) hsumT
    (fun i hi => Real.rpow_pos_of_pos (by simpa [hT] using hi) _)
  rw [← hpow] at hj
  have e : ∑ i ∈ T, lam i * Real.log (lam i ^ (p - 1)) = -(p - 1) * ∑ i ∈ T, Real.negMulLog (lam i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hpos : 0 < lam i := by simpa [hT] using hi
    rw [Real.log_rpow hpos, Real.negMulLog]; ring
  rw [e] at hj
  rw [hneg]
  have hneg1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have := mul_le_mul_of_nonpos_left hj hneg1.le
  calc (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ (1 - p)⁻¹ * (-(p - 1) * ∑ i ∈ T, Real.negMulLog (lam i)) := this
    _ = ∑ i ∈ T, Real.negMulLog (lam i) := by
        have : (1 - p) ≠ 0 := by linarith
        field_simp; ring

lemma sum_sq_pos (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) : 0 < ∑ i, lam i ^ (2 : ℝ) := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < lam i := by
    by_contra hc; push_neg at hc
    have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos (fun i _ => hc i)
    linarith
  calc 0 < lam i ^ (2 : ℝ) := Real.rpow_pos_of_pos hi _
    _ ≤ ∑ i, lam i ^ (2 : ℝ) := Finset.single_le_sum (f := fun i => lam i ^ (2 : ℝ))
        (fun j _ => Real.rpow_nonneg (h0 j) _) (Finset.mem_univ i)

lemma mono_two (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (p : ℝ) (hp : 2 ≤ p) :
    (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ (1 - 2)⁻¹ * Real.log (∑ i, lam i ^ (2 : ℝ)) := by
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset n) lam lam
    (fun i _ => h0 i) h1 (fun i _ => h0 i) (show 1 ≤ p - 1 by linarith)
  have e1 : ∑ i, lam i * lam i = ∑ i, lam i ^ (2 : ℝ) := by
    apply Finset.sum_congr rfl; intro i _; rw [Real.rpow_two]; ring
  have e2 : ∑ i, lam i * lam i ^ (p - 1) = ∑ i, lam i ^ p := by
    apply Finset.sum_congr rfl; intro i _
    rw [← Real.rpow_one_add' (h0 i) (by linarith)]; congr 1; ring
  rw [e1, e2] at hJ
  have hS := sum_sq_pos lam h0 h1
  have hlog : (p - 1) * Real.log (∑ i, lam i ^ (2 : ℝ)) ≤ Real.log (∑ i, lam i ^ p) := by
    rw [← Real.log_rpow hS]
    exact Real.log_le_log (Real.rpow_pos_of_pos hS _) hJ
  have hneg1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have := mul_le_mul_of_nonpos_left hlog hneg1.le
  calc (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ (1 - p)⁻¹ * ((p - 1) * Real.log (∑ i, lam i ^ (2 : ℝ))) := this
    _ = (1 - 2)⁻¹ * Real.log (∑ i, lam i ^ (2 : ℝ)) := by
        have : (1 - p) ≠ 0 := by linarith
        field_simp; ring

lemma top_bound (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (p : ℝ) (hp : 1 < p) (i0 : n) (a : ℝ) (ha : 0 < a)
    (hai : a ≤ lam i0) :
    (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ p / (p - 1) * (-Real.log a) := by
  have hpos : 0 < lam i0 := lt_of_lt_of_le ha hai
  have h1 : a ^ p ≤ ∑ i, lam i ^ p := by
    calc a ^ p ≤ lam i0 ^ p := Real.rpow_le_rpow ha.le hai (by linarith)
      _ ≤ ∑ i, lam i ^ p := Finset.single_le_sum (f := fun i => lam i ^ p)
          (fun j _ => Real.rpow_nonneg (h0 j) _) (Finset.mem_univ i0)
  have hlog : p * Real.log a ≤ Real.log (∑ i, lam i ^ p) := by
    rw [← Real.log_rpow ha]
    exact Real.log_le_log (Real.rpow_pos_of_pos ha _) h1
  have hneg1 : (1 - p)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  have := mul_le_mul_of_nonpos_left hlog hneg1.le
  calc (1 - p)⁻¹ * Real.log (∑ i, lam i ^ p) ≤ (1 - p)⁻¹ * (p * Real.log a) := this
    _ = p / (p - 1) * (-Real.log a) := by
        have : (1 - p) ≠ 0 := by linarith
        have : (p - 1) ≠ 0 := by linarith
        field_simp; ring

lemma sq_sum_bound (lam : n → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (i0 : n) (a : ℝ)
    (hN : 2 ≤ Fintype.card n) (ha : 1 / (Fintype.card n : ℝ) ≤ a) (hai : a ≤ lam i0) :
    a ^ 2 + (1 - a) ^ 2 / ((Fintype.card n : ℝ) - 1) ≤ ∑ i, lam i ^ (2 : ℝ) := by
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN2 : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  set T := Finset.univ.erase i0 with hT
  have hcardT : (T.card : ℝ) = N - 1 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.cast_sub (by omega)]
    simp [hNdef]
  have hsplit : ∑ i, lam i ^ (2 : ℝ) = lam i0 ^ 2 + ∑ i ∈ T, lam i ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Real.rpow_two, hT]
    congr 1
    apply Finset.sum_congr rfl; intro i _; rw [Real.rpow_two]
  have hsT : ∑ i ∈ T, lam i = 1 - lam i0 := by
    rw [← h1, hT, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; ring
  have hCS : (∑ i ∈ T, lam i) ^ 2 ≤ T.card * ∑ i ∈ T, lam i ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hsT, hcardT] at hCS
  have hN1 : 0 < N - 1 := by linarith
  set t := lam i0
  have ht1 : t ≤ 1 := by
    have : ∑ i ∈ T, lam i ≥ 0 := Finset.sum_nonneg (fun i _ => h0 i)
    linarith
  have hrest : (1 - t) ^ 2 / (N - 1) ≤ ∑ i ∈ T, lam i ^ 2 := by
    rw [div_le_iff₀ hN1]; linarith
  have hF : a ^ 2 + (1 - a) ^ 2 / (N - 1) ≤ t ^ 2 + (1 - t) ^ 2 / (N - 1) := by
    have hNpos : 0 < N := by linarith
    have key : (t - a) * ((t + a) * N - 2) ≥ 0 := by
      apply mul_nonneg (by linarith)
      have h1N : 1 / N * N = 1 := by field_simp
      nlinarith
    rw [← sub_nonneg]
    have : t ^ 2 + (1 - t) ^ 2 / (N - 1) - (a ^ 2 + (1 - a) ^ 2 / (N - 1)) =
        (t - a) * ((t + a) * N - 2) / (N - 1) := by
      field_simp; ring
    rw [this]; exact div_nonneg key hN1.le
  rw [hsplit]; linarith

end mono

end C12

namespace C12

open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

section upper

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma quad_le_norm (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) (β : n → ℂ) :
    (star β ⬝ᵥ (σ *ᵥ β)).re ≤ ‖σ‖ * (star β ⬝ᵥ β).re := by
  have hsa : IsSelfAdjoint σ := hσ
  have h1 : σ ≤ algebraMap ℝ (Matrix n n ℂ) ‖σ‖ := hsa.le_algebraMap_norm_self
  rw [Matrix.le_iff] at h1
  have h2 := h1.dotProduct_mulVec_nonneg β
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul] at h2
  have h3 := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h3
  linarith

lemma exists_eig_norm [Nonempty n] (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) :
    ∃ i, hσ.1.eigenvalues i = ‖σ‖ := by
  have hsa : IsSelfAdjoint σ := hσ.1
  have hspec := hσ.1.spectrum_real_eq_range_eigenvalues
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hsa with h | h
  · rw [hspec] at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi⟩
  · rw [hspec] at h
    obtain ⟨i, hi⟩ := h
    have h0 := hσ.eigenvalues_nonneg i
    have hn : ‖σ‖ = 0 := by linarith [norm_nonneg σ]
    exact ⟨i, by rw [hi, hn, neg_zero]⟩

lemma bell_unit [Nonempty n] : star (bellVec n) ⬝ᵥ bellVec n = 1 := by
  unfold dotProduct bellVec
  rw [Fintype.sum_prod_type]
  have hD : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  have e : ∀ a c : n, star (if a = c then (((Real.sqrt (Fintype.card n) : ℝ) : ℂ))⁻¹ else 0) *
      (if a = c then (((Real.sqrt (Fintype.card n) : ℝ) : ℂ))⁻¹ else 0) =
      if a = c then (((Fintype.card n : ℝ) : ℂ))⁻¹ else 0 := by
    intro a c
    split_ifs
    · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hD.le]
    · simp
  simp only [Pi.star_apply]
  simp_rw [e]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : ((Fintype.card n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast at this ⊢
  field_simp

lemma eig_sum (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    ∑ i, hσ.1.eigenvalues i = 1 := by
  have := hσ.1.trace_eq_sum_eigenvalues
  rw [htr] at this
  have h := congrArg Complex.re this
  simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h
  exact h.symm

/-- Upper bounds on the Rényi entropies of a state with a large eigenvalue (Appendix A, (A.8)–(A.10)). -/
lemma upper_bounds [Nonempty n] (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (a V1 : ℝ) (ha : 0 < a) (haN : 1 / (Fintype.card n : ℝ) ≤ a) (hN : 2 ≤ Fintype.card n)
    (hnorm : a ≤ ‖σ‖) (hV : vonNeumann σ ≤ V1) :
    (∀ p : ℝ, 1 ≤ p → p ≤ 2 → renyi (ENNReal.ofReal p) σ ≤ V1) ∧
    (∀ p : ℝ, 2 ≤ p → renyi (ENNReal.ofReal p) σ ≤
      -Real.log (a ^ 2 + (1 - a) ^ 2 / ((Fintype.card n : ℝ) - 1))) ∧
    (∀ p : ℝ, 1 < p → renyi (ENNReal.ofReal p) σ ≤ p / (p - 1) * (-Real.log a)) ∧
    renyi ⊤ σ ≤ -Real.log a := by
  set lam := hσ.1.eigenvalues with hlam
  have h0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have h1 : ∑ i, lam i = 1 := eig_sum σ hσ htr
  obtain ⟨i0, hi0⟩ := exists_eig_norm σ hσ
  have hai : a ≤ lam i0 := by rw [hlam, hi0]; exact hnorm
  have hvN : vonNeumann σ = ∑ i, Real.negMulLog (lam i) := by
    have := RB.renyi_eig_one σ hσ
    unfold renyi at this
    rw [ENNReal.ofReal_one, if_neg one_ne_zero, if_pos rfl] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp1 hp2
    rcases hp1.lt_or_eq with hp | hp
    · rw [RB.renyi_eig σ hσ p (by linarith) (by linarith)]
      calc _ ≤ ∑ i, Real.negMulLog (lam i) := mono_one lam h0 h1 p hp
        _ = vonNeumann σ := hvN.symm
        _ ≤ V1 := hV
    · subst hp
      unfold renyi
      rw [ENNReal.ofReal_one, if_neg one_ne_zero, if_pos rfl]
      exact hV
  · intro p hp
    rw [RB.renyi_eig σ hσ p (by linarith) (by linarith)]
    have hm := mono_two lam h0 h1 p hp
    have hsq := sq_sum_bound lam h0 h1 i0 a hN haN hai
    have hpos : 0 < a ^ 2 + (1 - a) ^ 2 / ((Fintype.card n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
      have : 0 < (Fintype.card n : ℝ) - 1 := by linarith
      positivity
    have hl := Real.log_le_log hpos hsq
    calc _ ≤ (1 - 2)⁻¹ * Real.log (∑ i, lam i ^ (2 : ℝ)) := hm
      _ ≤ -Real.log (a ^ 2 + (1 - a) ^ 2 / ((Fintype.card n : ℝ) - 1)) := by
          rw [show ((1 : ℝ) - 2)⁻¹ = -1 by norm_num]; linarith
  · intro p hp
    rw [RB.renyi_eig σ hσ p (by linarith) (by linarith)]
    exact top_bound lam h0 p hp i0 a ha hai
  · rw [RB.renyi_eig_top]
    have hσpos : 0 < ‖σ‖ := lt_of_lt_of_le ha hnorm
    have := Real.log_le_log ha hnorm
    linarith

end upper

end C12

namespace T11

open ConstructiveMOE

lemma bell_pure_apply {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (a c b e : n) :
    pureState (bellVec n) (a, c) (b, e) = if a = c ∧ b = e then ((Fintype.card n : ℂ))⁻¹ else 0 := by
  unfold pureState bellVec
  rw [vecMulVec_apply, Pi.star_apply]
  set Dr : ℝ := (Fintype.card n : ℝ) with hDr
  have hD : (0 : ℝ) < Dr := by rw [hDr]; exact_mod_cast Fintype.card_pos
  dsimp only
  by_cases h1 : a = c
  · by_cases h2 : b = e
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, hDr]
      push_cast; rfl
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(a = c ∧ b = e) from fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_neg (show ¬(a = c ∧ b = e) from fun h => h1 h.1)]; simp

lemma bell_density {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensity (pureState (bellVec n)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag]
  have : ∀ x y : n, pureState (bellVec n) (x, y) (x, y) = if x = y then ((Fintype.card n : ℂ))⁻¹ else 0 := by
    intro x y; rw [bell_pure_apply]; simp
  simp_rw [this]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

lemma density_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    Nonempty {ρ : Matrix n n ℂ // IsDensity ρ} := by
  obtain ⟨g⟩ := (inferInstance : Nonempty n)
  refine ⟨⟨pureState (Pi.single g 1), Matrix.posSemidef_vecMulVec_self_star _, ?_⟩⟩
  unfold pureState
  rw [Matrix.trace]
  simp only [Matrix.diag, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

lemma m11_pos : 1 ≤ m11 := by unfold m11 r11 k11; norm_num

lemma hk11 : ∃ s : ℕ, 1 ≤ s ∧ k11 = 2 ^ s := ⟨32, by norm_num, rfl⟩

lemma heta11 : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) < (eta11 : ℝ) := by
  rw [Real.sqrt_lt' (by unfold eta11 k11; norm_num)]
  unfold eta11 k11; norm_num

lemma hL11 : (3 : ℝ) < L11 := by unfold L11; norm_num

lemma r11_ge : 8 ≤ r11 := by unfold r11 k11; norm_num

lemma k11_cast : (k11 : ℝ) = 2 ^ 32 := by unfold k11; norm_num

lemma eta11_cast : (eta11 : ℝ) = 64 * 2 ^ 32 := by unfold eta11 k11; norm_num

lemma X_le : (2 * (eta11 : ℝ) + 1) * (3 / L11) ^ 700 ≤ 1 / 4 := by
  rw [eta11_cast]
  have h1 : ((24 : ℝ) / 25) ^ 100 ≤ 17 / 1000 := by norm_num
  have h2 : ((24 : ℝ) / 25) ^ 700 ≤ (17 / 1000) ^ 7 := by
    rw [show (700 : ℕ) = 100 * 7 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 7
  have h3 : (3 : ℝ) / L11 = 24 / 25 := by unfold L11; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 2 * (64 * 2 ^ 32) + 1 := by positivity
  calc ((2 : ℝ) * (64 * 2 ^ 32) + 1) * (24 / 25) ^ 700 ≤ ((2 : ℝ) * (64 * 2 ^ 32) + 1) * (17 / 1000) ^ 7 :=
        mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 1 / 4 := by norm_num

lemma delta_le : 2 * (2 * (eta11 : ℝ) + 1) ^ (k11 * (k11 - 1)) * (3 / L11) ^ (2 * m11) ≤ 1 / 32768 := by
  have hr : k11 * (k11 - 1) = r11 := rfl
  have hm : 2 * m11 = 700 * r11 := by unfold m11; ring
  rw [hr, hm, pow_mul, mul_assoc, ← mul_pow]
  set X := (2 * (eta11 : ℝ) + 1) * (3 / L11) ^ 700 with hX
  have hX0 : 0 ≤ X := by
    rw [hX]; have : (0 : ℝ) < L11 := by unfold L11; norm_num
    positivity
  have hX1 : X ≤ 1 / 4 := X_le
  have h8 : X ^ r11 ≤ X ^ 8 := pow_le_pow_of_le_one hX0 (by linarith) r11_ge
  have h9 : X ^ 8 ≤ (1 / 4) ^ 8 := pow_le_pow_left₀ hX0 hX1 8
  have : (1 / 4 : ℝ) ^ 8 = 1 / 65536 := by norm_num
  linarith

lemma eps_lt : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) / eta11 < 1 / 64 := by
  have hk : (0 : ℝ) < k11 := by rw [k11_cast]; positivity
  have hs : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) < k11 := by
    rw [Real.sqrt_lt' hk]
    have h1 : ((k11 * (k11 - 1) : ℕ) : ℝ) = (k11 : ℝ) * ((k11 : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by unfold k11; norm_num)]; push_cast; ring
    rw [h1]; nlinarith
  rw [div_lt_iff₀ (by rw [eta11_cast]; positivity), eta11_cast, ← k11_cast]
  linarith

end T11

namespace C12N

lemma numA (K c1 Ck kR lA : ℝ) (hK : 22.18 < K) (hc1 : 0.9998 ≤ c1) (hCk2 : Ck ^ 2 ≤ 40000 / 3969)
    (hkR : kR = 2 ^ 32) (hlA : K - Ck ^ 2 / kR ≤ lA) (hsmall : Ck ^ 2 / kR ≤ 1 / 1000) :
    3 / 17179869184 < 2 * lA - (2 * K - (c1 * K - 1) / kR) ∧ 3 / 17179869184 < 2 * lA := by
  have hkpos : 0 < kR := by rw [hkR]; norm_num
  have hc1K : 0.9998 * K ≤ c1 * K := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have key : 3 / 4 < c1 * K - 1 - 2 * Ck ^ 2 := by nlinarith
  have e : 2 * (K - Ck ^ 2 / kR) - (2 * K - (c1 * K - 1) / kR) = (c1 * K - 1 - 2 * Ck ^ 2) / kR := by
    field_simp; ring
  have h3 : 3 / 17179869184 < (c1 * K - 1 - 2 * Ck ^ 2) / kR := by
    rw [lt_div_iff₀ hkpos, hkR]; nlinarith
  constructor <;> linarith

lemma numB (K lA lC lB v Ck kR : ℝ) (hK : 22.18 < K) (hlA : K - Ck ^ 2 / kR ≤ lA) (hlA2 : lA ≤ K)
    (hlC : K - 143 / 100 ≤ lC) (hlB : lB ≤ 2 * K - 49 / 100) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 11)
    (hsmall : Ck ^ 2 / kR ≤ 1 / 1000) :
    3 / 17179869184 < 2 * ((1 - v) * lA + v * lC) - lB ∧ 3 / 17179869184 < 2 * ((1 - v) * lA + v * lC) := by
  have h1 : v * (lA - lC) ≤ v * (143 / 100) := mul_le_mul_of_nonneg_left (by linarith) hv0
  have h2 : 0 ≤ v * lC := mul_nonneg hv0 (by linarith)
  have h3 : 0 ≤ (1 - v) * lA := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

lemma numC (K A' C' la r Ck kR : ℝ) (hK : 22.18 < K) (hlA : K - Ck ^ 2 / kR ≤ -A')
    (hlC : K - 143 / 100 ≤ -C') (hla : la ≤ K + 1 / 1000) (hr : 21 / 10 ≤ r)
    (hsmall : Ck ^ 2 / kR ≤ 1 / 1000) :
    3 / 17179869184 < 2 * (-(1 / (r - 1)) * A' - (r - 2) / (r - 1) * C') - r / (r - 1) * la ∧
    3 / 17179869184 < 2 * (-(1 / (r - 1)) * A' - (r - 2) / (r - 1) * C') := by
  have hr1 : 0 < r - 1 := by linarith
  have e1 : 2 * (-(1 / (r - 1)) * A' - (r - 2) / (r - 1) * C') - r / (r - 1) * la =
      (2 * (-A') + 2 * (r - 2) * (-C') - r * la) / (r - 1) := by
    field_simp; ring
  have e2 : 2 * (-(1 / (r - 1)) * A' - (r - 2) / (r - 1) * C') =
      (2 * (-A') + 2 * (r - 2) * (-C')) / (r - 1) := by
    field_simp; ring
  have h1 : 2 * (r - 2) * (K - 143 / 100) ≤ 2 * (r - 2) * (-C') :=
    mul_le_mul_of_nonneg_left hlC (by linarith)
  have h2 : r * la ≤ r * (K + 1 / 1000) := mul_le_mul_of_nonneg_left hla (by linarith)
  have h3 : (r - 2) * (K - 143 / 100) ≥ (r - 2) * 20 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  constructor
  · rw [e1, lt_div_iff₀ hr1]; nlinarith
  · rw [e2, lt_div_iff₀ hr1]; nlinarith

lemma numD (K lC la : ℝ) (hK : 22.18 < K) (hlC : K - 143 / 100 ≤ lC) (hla : la ≤ K + 1 / 1000) :
    3 / 17179869184 < 2 * lC - la ∧ 3 / 17179869184 < 2 * lC := by
  constructor <;> linarith

lemma numE (c1 a : ℝ) (hc1 : 0.9998 ≤ c1) (ha0 : 0 < a) (ha1 : a ≤ 1 / 1000) :
    199 / 100 ≤ c1 ^ 2 + (1 - a) ^ 2 := by nlinarith

end C12N

namespace C12

open ConstructiveMOE
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

lemma main : ∀ p : ℝ≥0∞, 1 ≤ p →
    2 * Hpmin p Phi11 - Hpmin p (tensorMap Phi11 Phi11) > 3 / 17179869184 := by
  intro p hp
  set ε := Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) / eta11 with hεdef
  have hε64 : ε < 1 / 64 := T11.eps_lt
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by linarith
  have hnet : IsEpsNet (Fin k11) eta11 ε := NET.isEpsNet eta11 T11.heta11
  haveI := T11.density_nonempty (n := G11)
  haveI := T11.density_nonempty (n := G11 × G11)
  have hk : (k11 : ℝ) = 2 ^ 32 := T11.k11_cast
  have hkpos : (0 : ℝ) < k11 := by rw [hk]; positivity
  set K := Real.log (k11 : ℝ) with hKdef
  have hK : K = 32 * Real.log 2 := by rw [hKdef, hk, Real.log_pow]; norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hKlo : 22.18 < K := by rw [hK]; linarith
  have hKhi : K < 22.19 := by rw [hK]; linarith
  -- constants of the lower bound
  have hL11v : L11 = 25 / 8 := rfl
  set Ck := L11 / (1 - ε) with hCk
  have hCk0 : 0 < Ck := by rw [hCk, hL11v]; exact div_pos (by norm_num) (by linarith)
  have hCk1 : Ck ≤ 200 / 63 := by
    rw [hCk, hL11v, div_le_iff₀ (by linarith)]; linarith
  have hCk2 : Ck ^ 2 ≤ 40000 / 3969 := by
    have := pow_le_pow_left₀ hCk0.le hCk1 2; norm_num at this; linarith
  set aH := 1 / (k11 : ℝ) + (L11 / (1 - ε) / k11) ^ 2 with haH
  set cH := 1 / (k11 : ℝ) + L11 / (1 - ε) / k11 with hcH
  have haH' : aH = (1 + Ck ^ 2 / k11) / k11 := by rw [haH, hCk]; field_simp
  have hcH' : cH = (1 + Ck) / k11 := by rw [hcH, hCk]; field_simp
  have hlA : K - Ck ^ 2 / k11 ≤ -Real.log aH := by
    rw [haH', Real.log_div (by positivity) hkpos.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Ck ^ 2 / k11 by positivity)
    linarith
  have hlA2 : -Real.log aH ≤ K := by
    rw [haH', Real.log_div (by positivity) hkpos.ne']
    have : 0 ≤ Real.log (1 + Ck ^ 2 / k11) :=
      Real.log_nonneg (by have : 0 ≤ Ck ^ 2 / k11 := by positivity
                          linarith)
    linarith
  have hsmall : Ck ^ 2 / k11 ≤ 1 / 1000 := by
    rw [div_le_iff₀ hkpos, hk]; nlinarith
  have hlC : K - 143 / 100 ≤ -Real.log cH := by
    rw [hcH', Real.log_div (by positivity) hkpos.ne']
    have h1 : Real.log (1 + Ck) ≤ Real.log (263 / 63) := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (263 / 63) ≤ 143 / 100 := by
      have e : (263 : ℝ) / 63 = 2 ^ 2 * (263 / 252) := by norm_num
      rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 263 / 252 by norm_num)
      push_cast; linarith
    linarith
  -- τ and c₁
  obtain ⟨-, -, ⟨-, hτ⟩, -⟩ :=
    ConstructiveMOE.lemma_3_2 k11 m11 eta11 L11 T11.hk11 T11.m11_pos T11.heta11 T11.hL11
  set τ := (ntr (Fdamp k11 m11 eta11 L11 * Fdamp k11 m11 eta11 L11)).re with hτdef
  have hδ := T11.delta_le
  set t : ℝ := 1 / 32768 with ht
  have hτt : 1 - t ≤ τ := (sub_le_sub_left hδ 1).trans hτ
  clear hδ hτ
  set c1 := (1 - t) ^ 2 with hc1
  have hc1τ : c1 ≤ τ ^ 2 := by rw [hc1]; exact pow_le_pow_left₀ (by rw [ht]; norm_num) hτt 2
  have hc1k : 1 / (k11 : ℝ) ≤ c1 := by rw [hk, hc1, ht]; norm_num
  have hc1le : c1 ≤ 1 := by rw [hc1, ht]; norm_num
  have hc1lo : 0.9998 ≤ c1 := by rw [hc1, ht]; norm_num
  obtain ⟨P1, P2⟩ := proposition_4_3 k11 m11 eta11 L11 T11.hk11 T11.m11_pos T11.heta11 T11.hL11
  have hV := P2 c1 hc1τ hc1k hc1le
  -- the Bell output
  set σ := tensorMap (Phi k11 m11 eta11 L11) (Phi k11 m11 eta11 L11) (pureState (bellVec (SLmod k11 m11)))
    with hσ
  have hσpsd : σ.PosSemidef := P43.sigma_psd k11 m11 eta11 L11
  have hσtr : σ.trace = 1 := P43.sigma_trace k11 m11 eta11 L11
  set a := c1 / k11 with ha
  have hc1pos : 0 < c1 := by rw [hc1, ht]; norm_num
  have hapos : 0 < a := by rw [ha]; exact div_pos hc1pos hkpos
  have hk1000 : (1000 : ℝ) ≤ k11 := by rw [hk]; norm_num
  have hcard : Fintype.card (Fin k11 × Fin k11) = k11 * k11 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hN : 2 ≤ Fintype.card (Fin k11 × Fin k11) := by rw [hcard]; unfold k11; norm_num
  have hNR : (Fintype.card (Fin k11 × Fin k11) : ℝ) = (k11 : ℝ) * k11 := by rw [hcard, Nat.cast_mul]
  have haN : 1 / (Fintype.card (Fin k11 × Fin k11) : ℝ) ≤ a := by
    rw [hNR, ha, ← div_div]
    exact div_le_div_of_nonneg_right hc1k hkpos.le
  have hnorm : a ≤ ‖σ‖ := by
    have h1 := quad_le_norm σ hσpsd.1 (bellVec (Fin k11))
    rw [bell_unit, Complex.one_re, mul_one] at h1
    have h3 : a ≤ τ ^ 2 / k11 := div_le_div_of_nonneg_right hc1τ hkpos.le
    exact h3.trans (le_trans P1 h1)
  obtain ⟨UA, UB, UC, UD⟩ := upper_bounds σ hσpsd hσtr a _ hapos haN hN hnorm hV
  -- bounds on `-log a` and on the Rényi-2 bound
  have hla : -Real.log a ≤ K + 1 / 1000 := by
    rw [ha, Real.log_div (by linarith) hkpos.ne']
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < c1 by linarith)
    have h2 : 1 - c1⁻¹ ≥ -(1 / 1000) := by
      rw [ge_iff_le, neg_le_sub_iff_le_add]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hlB : -Real.log (a ^ 2 + (1 - a) ^ 2 / ((Fintype.card (Fin k11 × Fin k11) : ℝ) - 1)) ≤
      2 * K - 49 / 100 := by
    rw [hNR]
    have hkk : (0 : ℝ) < (k11 : ℝ) * k11 - 1 := by rw [hk]; norm_num
    have ha1 : a ≤ 1 / 1000 := by
      rw [ha, div_le_iff₀ hkpos]; linarith
    have hlow : 199 / 100 / ((k11 : ℝ) * k11) ≤ a ^ 2 + (1 - a) ^ 2 / ((k11 : ℝ) * k11 - 1) := by
      have e1 : a ^ 2 = c1 ^ 2 / ((k11 : ℝ) * k11) := by rw [ha]; field_simp
      have e2 : (1 - a) ^ 2 / ((k11 : ℝ) * k11) ≤ (1 - a) ^ 2 / ((k11 : ℝ) * k11 - 1) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hkk (by linarith)
      have e3 : 199 / 100 / ((k11 : ℝ) * k11) ≤ c1 ^ 2 / ((k11 : ℝ) * k11) + (1 - a) ^ 2 / ((k11 : ℝ) * k11) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (mul_pos hkpos hkpos).le
        exact C12N.numE c1 a hc1lo hapos ha1
      linarith
    have hpos : (0 : ℝ) < 199 / 100 / ((k11 : ℝ) * k11) := div_pos (by norm_num) (mul_pos hkpos hkpos)
    have hl := Real.log_le_log hpos hlow
    rw [Real.log_div (by norm_num) (mul_pos hkpos hkpos).ne', Real.log_mul hkpos.ne' hkpos.ne'] at hl
    have h199 : 49 / 100 ≤ Real.log (199 / 100) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 199 / 100 by norm_num)
      norm_num at this ⊢; linarith
    linarith
  -- lower and upper bounds for `H_{p,min}`
  have hlow : ∀ q : ℝ≥0∞, ∀ B : ℝ, (∀ ρ : Matrix G11 G11 ℂ, IsDensity ρ → B ≤ renyi q (Phi11 ρ)) →
      B ≤ Hpmin q Phi11 := by
    intro q B hB; apply le_ciInf; intro ρ; exact hB ρ.1 ρ.2
  have hup : ∀ q : ℝ≥0∞, Hpmin q (tensorMap Phi11 Phi11) ≤ max (renyi q σ) 0 := by
    intro q
    by_cases hbdd : BddBelow (Set.range fun ρ : {ρ : Matrix (G11 × G11) (G11 × G11) ℂ // IsDensity ρ} =>
        renyi q (tensorMap Phi11 Phi11 ρ.1))
    · exact (ciInf_le hbdd ⟨pureState (bellVec (SLmod k11 m11)), T11.bell_density⟩).trans (le_max_left _ _)
    · have h0 : Hpmin q (tensorMap Phi11 Phi11) = 0 := Real.iInf_of_not_bddBelow hbdd
      rw [h0]; exact le_max_right _ _
  have fin : ∀ q : ℝ≥0∞, ∀ Lq Uq : ℝ, Lq ≤ Hpmin q Phi11 → renyi q σ ≤ Uq →
      3 / 17179869184 < 2 * Lq - Uq → 3 / 17179869184 < 2 * Lq →
      2 * Hpmin q Phi11 - Hpmin q (tensorMap Phi11 Phi11) > 3 / 17179869184 := by
    intro q Lq Uq h1 h2 h3 h4
    have := hup q
    rcases le_total (renyi q σ) 0 with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith
  have PL := fun ρ hρ => phi_lower (k := k11) (m := m11) (η := eta11) (L := L11) T11.m11_pos T11.hL11 ε hε1 hnet ρ hρ
  by_cases hpt : p = ⊤
  · subst hpt
    obtain ⟨n1, n2⟩ := C12N.numD K (-Real.log cH) (-Real.log a) hKlo hlC hla
    exact fin ⊤ (-Real.log cH) (-Real.log a) (hlow ⊤ _ (fun ρ hρ => (PL ρ hρ).2.2)) UD n1 n2
  · set r := p.toReal with hr
    have hpr : p = ENNReal.ofReal r := (ENNReal.ofReal_toReal hpt).symm
    have hr1 : 1 ≤ r := by
      have := ENNReal.toReal_mono hpt hp
      rwa [ENNReal.toReal_one] at this
    rw [hpr]
    rcases le_or_gt r 2 with hr2 | hr2
    · obtain ⟨n1, n2⟩ := C12N.numA K c1 Ck k11 (-Real.log aH) hKlo hc1lo hCk2 hk hlA hsmall
      exact fin _ (-Real.log aH) _ (hlow _ _ (fun ρ hρ => (PL ρ hρ).1 r (by linarith) hr2)) (UA r hr1 hr2) n1 n2
    · rcases le_or_gt r (21 / 10) with hr3 | hr3
      · have hr1' : 0 < r - 1 := by linarith
        have hv0 : 0 ≤ (r - 2) / (r - 1) := div_nonneg (by linarith) hr1'.le
        have hv1 : (r - 2) / (r - 1) ≤ 1 / 11 := by
          rw [div_le_iff₀ hr1']; linarith
        have hu : 1 / (r - 1) = 1 - (r - 2) / (r - 1) := by field_simp; ring
        have e : -(1 / (r - 1)) * Real.log aH - (r - 2) / (r - 1) * Real.log cH =
            (1 - (r - 2) / (r - 1)) * (-Real.log aH) + (r - 2) / (r - 1) * (-Real.log cH) := by
          rw [hu]; ring
        obtain ⟨n1, n2⟩ := C12N.numB K (-Real.log aH) (-Real.log cH) _ ((r - 2) / (r - 1)) Ck k11 hKlo hlA hlA2
          hlC hlB hv0 hv1 hsmall
        rw [← e] at n1 n2
        exact fin _ (-(1 / (r - 1)) * Real.log aH - (r - 2) / (r - 1) * Real.log cH) _
          (hlow _ _ (fun ρ hρ => (PL ρ hρ).2.1 r hr2.le)) (UB r hr2.le) n1 n2
      · obtain ⟨n1, n2⟩ := C12N.numC K (Real.log aH) (Real.log cH) (-Real.log a) r Ck k11 hKlo hlA hlC hla
          hr3.le hsmall
        exact fin _ (-(1 / (r - 1)) * Real.log aH - (r - 2) / (r - 1) * Real.log cH) _
          (hlow _ _ (fun ρ hρ => (PL ρ hρ).2.1 r (by linarith))) (UC r (by linarith)) n1 n2

end C12

open scoped ENNReal

open ConstructiveMOE

/-- **Corollary 1.2**, Shou–Gorshkov, arXiv:2609.23946v2, p. 2. -/
theorem solution :
    ∀ p : ℝ≥0∞, 1 ≤ p →
      2 * Hpmin p Phi11 - Hpmin p (tensorMap Phi11 Phi11) > 3 / 17179869184 :=
  C12.main
