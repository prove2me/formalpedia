-- Prove2me | solution 1 for CityBGW.beaver_private
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:25:15.159011+00:00
-- url     : https://prove2.me/submissions/ff320f19-bba3-48e1-9657-1b919c873836

import Definitions.hex_92.hex_de.Def_CityBGW


namespace CityBGW
open Finset Polynomial

set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The polynomial `s + ∑ c_j X^{j+1}`. -/
noncomputable def polyP {m : ℕ} (s : F) (c : Fin m → F) : F[X] :=
  C s + ∑ j : Fin m, C (c j) * X ^ (j.val + 1)

lemma polyP_eval {m : ℕ} (s : F) (c : Fin m → F) (x : F) :
    (polyP s c).eval x = poly s c x := by
  simp [polyP, poly, eval_finsetSum]

lemma polyP_degree_lt {m : ℕ} (s : F) (c : Fin m → F) : (polyP s c).degree < (m + 1 : ℕ) := by
  unfold polyP
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos m)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : j.val + 1 < m + 1)

lemma basis_eval_zero {n : ℕ} (α : Fin n → F) (i : Fin n) :
    (Lagrange.basis univ α i).eval 0 = lam α i := by
  rw [Lagrange.basis, eval_prod, lam]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, ← neg_sub (α k) (α i), inv_neg]; ring

lemma recon_eval {n : ℕ} (α : Fin n → F) (hα : Function.Injective α) (P : F[X])
    (hP : P.degree < n) : ∑ i, lam α i * P.eval (α i) = P.eval 0 := by
  have h := Lagrange.eq_interpolate (s := univ) (v := α) (hα.injOn) (by simpa using hP)
  conv_rhs => rw [h]
  simp [Lagrange.interpolate_apply, eval_finsetSum, basis_eval_zero, mul_comm]

theorem recombine' {n m : ℕ} (α : Fin n → F) (hα : Function.Injective α) (hm : m < n)
    (s : F) (c : Fin m → F) :
    recon α (share α s c) = s := by
  have h := recon_eval α hα (polyP s c)
    (lt_of_lt_of_le (polyP_degree_lt s c) (by exact_mod_cast hm))
  simp only [polyP_eval] at h
  rw [recon]; simp only [share]; rw [h, ← polyP_eval]
  simp [polyP, eval_finsetSum]

end CityBGW


namespace CityBGW
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma prob_equiv {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (E : Ω → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  unfold prob
  congr 2
  rw [show (univ.filter E) = (univ.filter fun ω => E (e ω)).map e.toEmbedding from ?_,
    Finset.card_map]
  · ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    simp

lemma prob_congr {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ ω, E ω ↔ E' ω) :
    prob E = prob E' := by
  have : E = E' := funext fun ω => propext (h ω)
  rw [this]

/-- The vanishing polynomial `∏_{i ∈ T} (1 - X / α i)`. -/
noncomputable def vanishB {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) : F[X] :=
  ∏ i ∈ T, (C 1 - C (α i)⁻¹ * X)

lemma vanishB_natDegree {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) :
    (vanishB α T).natDegree ≤ T.card := by
  unfold vanishB
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  calc ∑ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ ∑ _i ∈ T, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun i => (C 1 - C (α i)⁻¹ * X).natDegree) this
    _ = T.card := by simp

lemma vanishB_eval_zero {n : ℕ} (α : Fin n → F) (T : Finset (Fin n)) :
    (vanishB α T).eval 0 = 1 := by
  simp [vanishB, eval_prod]

lemma vanishB_eval_mem {n : ℕ} (α : Fin n → F) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n))
    {i : Fin n} (hi : i ∈ T) : (vanishB α T).eval (α i) = 0 := by
  rw [vanishB, eval_prod]
  exact Finset.prod_eq_zero hi (by simp [h0 i])

/-- `∑_{j<t} P_{j+1} x^{j+1} = P(x) - P(0)` when `natDegree P ≤ t`. -/
lemma tail_sum_eval (P : F[X]) {t : ℕ} (hP : P.natDegree ≤ t) (x : F) :
    ∑ j : Fin t, P.coeff (j.val + 1) * x ^ (j.val + 1) = P.eval x - P.eval 0 := by
  rw [eval_eq_sum_range' (n := t + 1) (by omega), Finset.sum_range_succ',
    ← coeff_zero_eq_eval_zero, Finset.sum_range (fun i => P.coeff (i + 1) * x ^ (i + 1))]
  simp

/-- Adding `κ · (D - D(0))` to a sharing, where `D` vanishes on `T` and `D(0) = 1`. -/
lemma share_vanish {n t : ℕ} (α : Fin n → F) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n))
    (hT : T.card ≤ t) (s κ : F) (c : Fin t → F) {i : Fin n} (hi : i ∈ T) :
    share α s (fun j => c j + κ * (vanishB α T).coeff (j.val + 1)) i = share α (s - κ) c i := by
  have h := tail_sum_eval (vanishB α T) ((vanishB_natDegree α T).trans hT) (α i)
  rw [vanishB_eval_mem α h0 T hi, vanishB_eval_zero] at h
  simp only [share, poly, add_mul, Finset.sum_add_distrib]
  have : ∑ j : Fin t, κ * (vanishB α T).coeff (j.val + 1) * α i ^ (j.val + 1) = -κ := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, h]; ring
  rw [this]; ring

lemma share_add {n m : ℕ} (α : Fin n → F) (s s' : F) (c c' : Fin m → F) (i : Fin n) :
    share α (s + s') (c + c') i = share α s c i + share α s' c' i := by
  simp only [share, poly, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem beaver_private' {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F)
    (ha : ∀ k ∈ T, share α sa ca k = share α sa' ca' k)
    (hb : ∀ k ∈ T, share α sb cb k = share α sb' cb' k)
    (v : (T → F × F × F) × (Fin n → F) × (Fin n → F)) :
    prob (fun τ : Triple t F => beaverView α T (share α sa ca) (share α sb cb) τ = v) =
      prob (fun τ : Triple t F => beaverView α T (share α sa' ca') (share α sb' cb') τ = v) := by
  set D := vanishB α T
  set ds := sa' - sa; set dc := ca' - ca; set es := sb' - sb; set ec := cb' - cb
  let fwd : Triple t F → Triple t F := fun τ =>
    (τ.1 + ds, τ.2.1 + es, τ.2.2.1 + dc, τ.2.2.2.1 + ec,
      fun j => τ.2.2.2.2 j + ((τ.1 + ds) * (τ.2.1 + es) - τ.1 * τ.2.1) * D.coeff (j.val + 1))
  let bwd : Triple t F → Triple t F := fun τ =>
    (τ.1 - ds, τ.2.1 - es, τ.2.2.1 - dc, τ.2.2.2.1 - ec,
      fun j => τ.2.2.2.2 j - (τ.1 * τ.2.1 - (τ.1 - ds) * (τ.2.1 - es)) * D.coeff (j.val + 1))
  let Ψ : Triple t F ≃ Triple t F :=
    { toFun := fwd, invFun := bwd
      left_inv := by
        rintro ⟨x, y, cx, cy, cz⟩
        simp only [fwd, bwd, add_sub_cancel_right, Prod.mk.injEq, true_and]
        try (funext j; ring)
      right_inv := by
        rintro ⟨x, y, cx, cy, cz⟩
        simp only [fwd, bwd, sub_add_cancel, Prod.mk.injEq, true_and]
        try (funext j; ring) }
  -- the difference sharings vanish on `T`
  have hda : ∀ k ∈ T, share α ds dc k = 0 := by
    intro k hk
    have := share_add α sa ds ca dc k
    simp only [ds, dc, add_sub_cancel] at this
    rw [ha k hk] at this; linear_combination -this
  have hdb : ∀ k ∈ T, share α es ec k = 0 := by
    intro k hk
    have := share_add α sb es cb ec k
    simp only [es, ec, add_sub_cancel] at this
    rw [hb k hk] at this; linear_combination -this
  conv_rhs => rw [← prob_equiv Ψ]
  refine prob_congr fun τ => ?_
  obtain ⟨x, y, cx, cy, cz⟩ := τ
  have key : beaverView α T (share α sa' ca') (share α sb' cb') (Ψ (x, y, cx, cy, cz)) =
      beaverView α T (share α sa ca) (share α sb cb) (x, y, cx, cy, cz) := by
    simp only [Ψ, Equiv.coe_fn_mk, fwd, beaverView, tripleShares, opened]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext k
      simp only
      have hk := k.2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show share α (x + ds) (cx + dc) k = share α x cx k
        rw [share_add, hda k hk, add_zero]
      · show share α (y + es) (cy + ec) k = share α y cy k
        rw [share_add, hdb k hk, add_zero]
      · show share α ((x + ds) * (y + es)) _ k = share α (x * y) cz k
        rw [share_vanish α h0 T hT _ _ cz hk]; congr 1; ring
    · funext i
      show share α sa' ca' i - share α (x + ds) (cx + dc) i = share α sa ca i - share α x cx i
      rw [share_add, show sa' = sa + ds by simp [ds], show ca' = ca + dc by simp [dc], share_add]
      ring
    · funext i
      show share α sb' cb' i - share α (y + es) (cy + ec) i = share α sb cb i - share α y cy i
      rw [share_add, show sb' = sb + es by simp [es], show cb' = cb + ec by simp [ec], share_add]
      ring
  rw [key]

end CityBGW

open CityBGW in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n t : ℕ} (α : Fin n → F) (hα : Function.Injective α)
    (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (sa sb sa' sb' : F) (ca cb ca' cb' : Fin t → F)
    (ha : ∀ k ∈ T, share α sa ca k = share α sa' ca' k)
    (hb : ∀ k ∈ T, share α sb cb k = share α sb' cb' k)
    (v : (T → F × F × F) × (Fin n → F) × (Fin n → F)) :
    prob (fun τ : Triple t F => beaverView α T (share α sa ca) (share α sb cb) τ = v) =
      prob (fun τ : Triple t F => beaverView α T (share α sa' ca') (share α sb' cb') τ = v) := by
  apply beaver_private' <;> assumption
