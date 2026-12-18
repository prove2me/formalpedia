-- Prove2me | solution 1 for SelfTestG5.corollary_2_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:34:11.23803+00:00
-- url     : https://prove2.me/submissions/2508d44c-6297-4a60-92b5-d2c8c3e5e1a1

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_f1.hex_47.Def_SelfTestG5_Values
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Theorems.hex_a4.hex_ed.Thm_SelfTestG5_theorem_2_2

open Matrix
open scoped Kronecker ComplexOrder

namespace W59

open SelfTestG5

noncomputable section

/-! ### The reference model -/

/-- The diagonal of `D` as a function. -/
def dval : Fin 5 → ℝ := ![2, 2, 2, 2, 1]

theorem psiStar_apply (i j : Fin 5) :
    psiStar (i, j) = if i = j then ((dval i / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  unfold psiStar
  by_cases h : i = j
  · subst h
    simp only [if_true]
    congr 2
    fin_cases i <;> simp [dval]
  · simp [h]

theorem star_psiStar : star psiStar = psiStar := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Pi.star_apply, psiStar_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

theorem wip_eq (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = ∑ k, u x a k * dval k * v y b k := by
  unfold wip Dmat
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  have : (![2, 2, 2, 2, 1] : Fin 5 → ℝ) k = dval k := rfl
  rw [this]; ring

/-- `(A⋆ ⊗ B⋆) ψ⋆ = (u_xaᵀ D v_yb / √17) (u_xa ⊗ v_yb)`. -/
theorem ideal_mulVec (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    (Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar =
      fun p => (((u x a p.1 * v y b p.2) * (wip x y a b / Real.sqrt 17) : ℝ) : ℂ) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Astar, Bstar, map_apply,
    vecMulVec_apply]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [wip_eq, Finset.sum_div, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, f ⊗ g⟩ = Σ_k f_k D_kk g_k / √17` for real `f, g`. -/
theorem psiStar_dot_tensor (f g : Fin 5 → ℝ) (c : ℝ) :
    star psiStar ⬝ᵥ (fun p : Fin 5 × Fin 5 => (((f p.1 * g p.2) * c : ℝ) : ℂ)) =
      (((∑ k, f k * dval k * g k) / Real.sqrt 17 * c : ℝ) : ℂ) := by
  rw [star_psiStar]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_div, Finset.sum_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, (A⋆_xa ⊗ B⋆_yb) ψ⋆⟩ = p⋆(a, b | x, y)`. -/
theorem ideal_expectation (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    star psiStar ⬝ᵥ ((Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar) = ((pStar x y a b : ℝ) : ℂ) := by
  rw [ideal_mulVec, psiStar_dot_tensor, ← wip_eq]
  congr 1
  unfold pStar
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 17 ≠ 0 := by positivity
  field_simp
  rw [h17]

theorem star_dot_self_of_vnorm {n : Type} [Fintype n] (χ : n → ℂ) (h : vnorm χ = 1) :
    star χ ⬝ᵥ χ = 1 := by
  unfold vnorm at h
  have hs : ∑ i, ‖χ i‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ‖χ i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    have := Real.sq_sqrt h0
    rw [h] at this
    linarith
  have : star χ ⬝ᵥ χ = ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  rw [this, hs]; simp

end

/-! ### Part 1: the classical value -/

/-- Table 1 (unnormalized) with integer entries. -/
def aZ : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![1, -1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![1, 0, -1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 1, 0]],
    ![![0, 1, -1, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, -1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0]],
    ![![1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]]

/-- Table 2 (unnormalized), scaled by two, with integer entries. -/
def bZ : Fin 3 → Fin 5 → Fin 5 → ℤ :=
  ![![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]],
    ![![-1, -1, -1, 1, 0], ![1, 1, -1, 1, 0], ![-1, 1, -1, -1, 2], ![-1, 1, -1, -1, -2],
      ![1, -1, -1, -1, 0]],
    ![![-1, 1, -1, 1, 0], ![1, 1, 1, 1, 0], ![1, 1, -1, -1, 2], ![1, 1, -1, -1, -2],
      ![-1, 1, 1, -1, 0]]]

def dZ : Fin 5 → ℤ := ![2, 2, 2, 2, 1]

def rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℤ := ∑ k, aZ x a k * dZ k * bZ y b k

def nAZ (x : Fin 4) (a : Fin 5) : ℤ := ∑ k, aZ x a k * aZ x a k
def nBZ (y : Fin 3) (b : Fin 5) : ℤ := ∑ k, bZ y b k * bZ y b k

theorem nAZ_pos : ∀ x a, 0 < nAZ x a := by decide
theorem nBZ_pos : ∀ y b, 0 < nBZ y b := by decide

theorem aliceRaw_eq (x : Fin 4) (a : Fin 5) : aliceRaw x a = fun k => (aZ x a k : ℝ) := by
  funext k
  fin_cases x <;> fin_cases a <;> fin_cases k <;> simp [aliceRaw, aZ, e5, Pi.single_apply]

theorem bobRaw_eq (y : Fin 3) (b : Fin 5) : bobRaw y b = fun k => (bZ y b k : ℝ) / 2 := by
  funext k
  fin_cases y <;> fin_cases b <;> fin_cases k <;>
    norm_num [bobRaw, bZ, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv, Pi.single_apply, Fin.ext_iff]

theorem classical_finite :
    ∀ b0 b1 b2 : Fin 5, ∃ x : Fin 4, ∀ a : Fin 5,
      rawZ x 0 a b0 = 0 ∨ rawZ x 1 a b1 = 0 ∨ rawZ x 2 a b2 = 0 := by
  decide

theorem aliceRaw_dot (x : Fin 4) (a : Fin 5) :
    aliceRaw x a ⬝ᵥ aliceRaw x a = (nAZ x a : ℝ) := by
  rw [aliceRaw_eq]; simp [dotProduct, nAZ]

theorem bobRaw_dot (y : Fin 3) (b : Fin 5) :
    bobRaw y b ⬝ᵥ bobRaw y b = (nBZ y b : ℝ) / 4 := by
  rw [bobRaw_eq]; simp only [dotProduct, nBZ]; push_cast
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring

/-- The normalizing constant of `u_xa`. -/
noncomputable def cA (x : Fin 4) (a : Fin 5) : ℝ := (Real.sqrt (nAZ x a : ℝ))⁻¹
/-- The normalizing constant of `v_yb` (relative to the doubled integer vector). -/
noncomputable def cB (y : Fin 3) (b : Fin 5) : ℝ := (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2

theorem u_eq (x : Fin 4) (a : Fin 5) : u x a = fun k => cA x a * (aZ x a k : ℝ) := by
  funext k
  have h1 := aliceRaw_dot x a
  unfold u SelfTestG5.normalize
  rw [h1, aliceRaw_eq]
  rfl

theorem v_eq (y : Fin 3) (b : Fin 5) : v y b = fun k => cB y b * (bZ y b k : ℝ) := by
  funext k
  have h1 := bobRaw_dot y b
  unfold v SelfTestG5.normalize
  rw [h1, bobRaw_eq]
  simp only [Pi.smul_apply, smul_eq_mul, cB]
  ring

theorem cA_ne (x : Fin 4) (a : Fin 5) : cA x a ≠ 0 := by
  unfold cA
  have := nAZ_pos x a
  have h : (0 : ℝ) < nAZ x a := by exact_mod_cast this
  positivity

theorem cB_ne (y : Fin 3) (b : Fin 5) : cB y b ≠ 0 := by
  unfold cB
  have := nBZ_pos y b
  have h : (0 : ℝ) < nBZ y b := by exact_mod_cast this
  have h4 : (0 : ℝ) < (nBZ y b : ℝ) / 4 := by positivity
  positivity

theorem wip_rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = cA x a * cB y b * (rawZ x y a b : ℝ) := by
  unfold wip Dmat rawZ
  rw [u_eq, v_eq]
  simp only [dotProduct, mulVec_diagonal]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have : ((![2, 2, 2, 2, 1] : Fin 5 → ℝ) k) = (dZ k : ℝ) := by
    fin_cases k <;> simp [dZ]
  rw [this]; ring

theorem win_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) : win x y a b ↔ rawZ x y a b ≠ 0 := by
  unfold win
  rw [wip_rawZ]
  have h1 := cA_ne x a
  have h2 := cB_ne y b
  constructor
  · intro h hz; apply h; rw [hz]; simp
  · intro h; have : (rawZ x y a b : ℝ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero h1 h2) this

theorem pred_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    G5.predicate x y a b = true ↔ rawZ x y a b ≠ 0 := by
  rw [← win_iff]
  simp [G5]

theorem weight_eq (x : Fin 4) (y : Fin 3) : G5.questionWeight x y = 1 / 12 := rfl

theorem classical_upper (α : Fin 4 → Fin 5) (β : Fin 3 → Fin 5) :
    (∑ x, ∑ y, G5.questionWeight x y *
      (if G5.predicate x y (α x) (β y) = true then (1 : ℝ) else 0)) ≤ 11 / 12 := by
  obtain ⟨x0, hx0⟩ := classical_finite (β 0) (β 1) (β 2)
  have hy : ∃ y0, rawZ x0 y0 (α x0) (β y0) = 0 := by
    rcases hx0 (α x0) with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  obtain ⟨y0, hy0⟩ := hy
  calc (∑ x, ∑ y, G5.questionWeight x y *
          (if G5.predicate x y (α x) (β y) = true then (1 : ℝ) else 0))
      ≤ ∑ x, ∑ y, ((1 : ℝ) / 12 - if x = x0 then (if y = y0 then 1 / 12 else 0) else 0) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        rw [weight_eq]
        by_cases hx : x = x0
        · by_cases hyy : y = y0
          · subst hx; subst hyy
            have : ¬ (G5.predicate x y (α x) (β y) = true) := by
              rw [pred_iff]; exact fun h => h hy0
            simp [this]
          · simp [hx, hyy]; split_ifs <;> norm_num
        · simp [hx]; split_ifs <;> norm_num
    _ = 11 / 12 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

theorem witness_table :
    ∀ x : Fin 4, ∀ y : Fin 3,
      (rawZ x y (![0, 1, 1, 2] x) (![2, 4, 4] y) ≠ 0) ↔ ¬ (x = 0 ∧ y = 0) := by
  decide

theorem witness_value :
    (∑ x, ∑ y, G5.questionWeight x y *
      (if G5.predicate x y (![0, 1, 1, 2] x) (![2, 4, 4] y) = true then (1 : ℝ) else 0)) =
      11 / 12 := by
  simp only [pred_iff, witness_table, weight_eq]
  simp [Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num

open Classical in
theorem classical_value_eq : classicalValue G5 = 11 / 12 := by
  unfold classicalValue
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨1, fun _ => 1, fun _ => ![0, 1, 1, 2], fun _ => ![2, 4, 4],
      fun _ => zero_le_one, by simp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul]
    rw [witness_value]
  · rintro t ⟨n, p, α, β, hp, hsum, rfl⟩
    calc (∑ k, p k * ∑ x, ∑ y, G5.questionWeight x y *
            (if G5.predicate x y (α k x) (β k y) = true then (1 : ℝ) else 0))
        ≤ ∑ k, p k * (11 / 12) := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left (classical_upper (α k) (β k)) (hp k)
      _ = 11 / 12 := by rw [← Finset.sum_mul, hsum, one_mul]


/-! ### Part 2: the quantum value -/

/-- `2 / ‖a‖²` for Alice's integer vectors. -/
def mAZ : Fin 4 → Fin 5 → ℤ := ![![1, 1, 1, 1, 2], ![2, 1, 1, 1, 1], ![1, 1, 1, 1, 2], ![1, 1, 1, 1, 2]]
/-- `8 / ‖2b‖²` for Bob's doubled integer vectors. -/
def mBZ : Fin 3 → Fin 5 → ℤ := ![![2, 2, 2, 2, 2], ![2, 2, 1, 1, 2], ![2, 2, 1, 1, 2]]

theorem mAZ_mul : ∀ x a, mAZ x a * nAZ x a = 2 := by decide
theorem mBZ_mul : ∀ y b, mBZ y b * nBZ y b = 8 := by decide

theorem aZ_orth : ∀ x : Fin 4, ∀ i j : Fin 5,
    ∑ a, aZ x a i * aZ x a j * mAZ x a = if i = j then 2 else 0 := by decide
theorem bZ_orth : ∀ y : Fin 3, ∀ i j : Fin 5,
    ∑ b, bZ y b i * bZ y b j * mBZ y b = if i = j then 8 else 0 := by decide

theorem cA_sq (x : Fin 4) (a : Fin 5) : cA x a * cA x a = (mAZ x a : ℝ) / 2 := by
  have h := mAZ_mul x a
  have hn : (0 : ℝ) ≤ nAZ x a := by
    have : (0 : ℤ) ≤ nAZ x a := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    exact_mod_cast this
  have hr : (mAZ x a : ℝ) * nAZ x a = 2 := by exact_mod_cast h
  have hne : (nAZ x a : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cA
  rw [← mul_inv, Real.mul_self_sqrt hn]
  field_simp
  linarith

theorem cB_sq (y : Fin 3) (b : Fin 5) : cB y b * cB y b = (mBZ y b : ℝ) / 8 := by
  have h := mBZ_mul y b
  have hn : (0 : ℝ) ≤ (nBZ y b : ℝ) / 4 := by
    have : (0 : ℤ) ≤ nBZ y b := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    have : (0 : ℝ) ≤ nBZ y b := by exact_mod_cast this
    positivity
  have hr : (mBZ y b : ℝ) * nBZ y b = 8 := by exact_mod_cast h
  have hne : (nBZ y b : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cB
  have e : (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2 * ((Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2) =
      (Real.sqrt ((nBZ y b : ℝ) / 4) * Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 4 := by
    rw [mul_inv]; ring
  rw [e, Real.mul_self_sqrt hn]
  field_simp
  linarith

theorem u_orth (x : Fin 4) (i j : Fin 5) :
    ∑ a, u x a i * u x a j = if i = j then 1 else 0 := by
  have h : ∀ a, u x a i * u x a j = ((aZ x a i * aZ x a j * mAZ x a : ℤ) : ℝ) / 2 := by
    intro a
    rw [u_eq]
    push_cast
    have := cA_sq x a
    calc cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j)
        = (cA x a * cA x a) * (aZ x a i * aZ x a j) := by ring
      _ = _ := by rw [this]; ring
  simp only [h]
  rw [← Finset.sum_div]
  rw [← Int.cast_sum, aZ_orth]
  split_ifs <;> norm_num

theorem v_orth (y : Fin 3) (i j : Fin 5) :
    ∑ b, v y b i * v y b j = if i = j then 1 else 0 := by
  have h : ∀ b, v y b i * v y b j = ((bZ y b i * bZ y b j * mBZ y b : ℤ) : ℝ) / 8 := by
    intro b
    rw [v_eq]
    push_cast
    have := cB_sq y b
    calc cB y b * (bZ y b i : ℝ) * (cB y b * bZ y b j)
        = (cB y b * cB y b) * (bZ y b i * bZ y b j) := by ring
      _ = _ := by rw [this]; ring
  simp only [h]
  rw [← Finset.sum_div]
  rw [← Int.cast_sum, bZ_orth]
  split_ifs <;> norm_num

theorem Astar_eq (x : Fin 4) (a : Fin 5) :
    Astar x a = vecMulVec (fun i => ((u x a i : ℝ) : ℂ)) (star fun i => ((u x a i : ℝ) : ℂ)) := by
  ext i j
  simp [Astar, vecMulVec_apply]

theorem Bstar_eq (y : Fin 3) (b : Fin 5) :
    Bstar y b = vecMulVec (fun i => ((v y b i : ℝ) : ℂ)) (star fun i => ((v y b i : ℝ) : ℂ)) := by
  ext i j
  simp [Bstar, vecMulVec_apply]

theorem Astar_psd (x : Fin 4) (a : Fin 5) : (Astar x a).PosSemidef := by
  rw [Astar_eq]; exact posSemidef_vecMulVec_self_star _

theorem Bstar_psd (y : Fin 3) (b : Fin 5) : (Bstar y b).PosSemidef := by
  rw [Bstar_eq]; exact posSemidef_vecMulVec_self_star _

theorem Astar_sum (x : Fin 4) : ∑ a, Astar x a = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Astar, map_apply, vecMulVec_apply]
  rw [← Complex.ofReal_sum, u_orth, one_apply]
  split_ifs <;> simp

theorem Bstar_sum (y : Fin 3) : ∑ b, Bstar y b = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Bstar, map_apply, vecMulVec_apply]
  rw [← Complex.ofReal_sum, v_orth, one_apply]
  split_ifs <;> simp

theorem pred_iff_win (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    G5.predicate x y a b = true ↔ win x y a b := by
  simp [G5]

theorem psiStar_trace : Matrix.trace (vecMulVec psiStar (star psiStar)) = 1 := by
  rw [trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, psiStar_apply]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.star_def, Complex.conj_ofReal]
  rw [Fin.sum_univ_five]
  have h17 : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 17 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 17 := by positivity
    exact_mod_cast this.ne'
  simp only [dval]
  push_cast
  field_simp
  simp [Matrix.cons_val] at *
  rw [h17]; norm_num

theorem trace_vecMulVec_mul {n : Type} [Fintype n] (a b : n → ℂ) (K : Matrix n n ℂ) :
    Matrix.trace (vecMulVec a b * K) = b ⬝ᵥ (K *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- The reference strategy `(|ψ⋆⟩⟨ψ⋆|, A⋆, B⋆)`. -/
noncomputable def idealStrategy : SelfTestG5.QPR.Strategy G5 where
  Alice := Fin 5
  Bob := Fin 5
  state := { matrix := vecMulVec psiStar (star psiStar)
             positive := posSemidef_vecMulVec_self_star psiStar
             trace_one := psiStar_trace }
  aliceMeasurement x := { effect := Astar x, positive := Astar_psd x, complete := Astar_sum x }
  bobMeasurement y := { effect := Bstar y, positive := Bstar_psd y, complete := Bstar_sum y }

theorem ideal_outcome (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    idealStrategy.outcomeProbability x y a b = pStar x y a b := by
  unfold SelfTestG5.QPR.Strategy.outcomeProbability SelfTestG5.QPR.Strategy.jointEffect
  show (Matrix.trace (vecMulVec psiStar (star psiStar) * (Astar x a ⊗ₖ Bstar y b))).re = _
  rw [trace_vecMulVec_mul, ideal_expectation]
  simp

theorem ideal_win : idealStrategy.winProbability = 1 := by
  unfold SelfTestG5.QPR.Strategy.winProbability
  have h : ∀ x y, (∑ a, ∑ b, if G5.predicate x y a b = true then
      idealStrategy.outcomeProbability x y a b else 0) = 1 := by
    intro x y
    rw [← idealStrategy.outcomeProbability_normalized x y]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs with hp
    · rfl
    · rw [ideal_outcome]
      have hw : ¬ win x y a b := fun hw => hp ((pred_iff_win x y a b).mpr hw)
      unfold win at hw
      push_neg at hw
      simp [pStar, hw]
  simp only [h, mul_one]
  exact G5.weight_normalized

theorem winProbability_le_one (S : SelfTestG5.QPR.Strategy G5) : S.winProbability ≤ 1 := by
  unfold SelfTestG5.QPR.Strategy.winProbability
  calc (∑ x, ∑ y, G5.questionWeight x y * ∑ a, ∑ b,
          if G5.predicate x y a b = true then S.outcomeProbability x y a b else 0)
      ≤ ∑ x, ∑ y, G5.questionWeight x y * ∑ a, ∑ b, S.outcomeProbability x y a b := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        apply mul_le_mul_of_nonneg_left _ (G5.weight_nonneg x y)
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        split_ifs
        · exact le_rfl
        · exact S.outcomeProbability_nonneg x y a b
    _ = 1 := by
        simp only [S.outcomeProbability_normalized, mul_one]
        exact G5.weight_normalized

theorem entangled_value_eq : SelfTestG5.QPR.entangledValue G5 = 1 := by
  unfold SelfTestG5.QPR.entangledValue
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨idealStrategy, ideal_win⟩
  · rintro t ⟨S, rfl⟩
    exact winProbability_le_one S


/-! ### Part 3: no maximally entangled state wins perfectly -/

/-- `Wᵀ (Wᵀ)† = I` for an isometry `W`. -/
theorem transpose_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) : Wᵀ * Wᵀᴴ = 1 := by
  ext b b'
  have h := congrFun (congrFun hW b') b
  simp only [mul_apply, conjTranspose_apply, transpose_apply] at h ⊢
  rw [one_apply] at h ⊢
  calc ∑ j, W j b * star (W j b') = ∑ j, star (W j b') * W j b := by
        apply Finset.sum_congr rfl; intro q _; ring
    _ = _ := h
    _ = _ := by
        by_cases hb : b = b'
        · subst hb; simp
        · simp [hb, Ne.symm hb]

/-- The key contradiction of the Schmidt-coefficient argument: if a block matrix
`G((i,a),(i',a')) = δ_{ii'} c_i σ(a,a')` with `c_0 = 4/17`, `c_4 = 1/17` satisfies
`G² = r⁻¹ G` (`r ≠ 0`), then `σ = 0`. -/
theorem block_contra {κ : Type} [Fintype κ] (σ : Matrix κ κ ℂ) (r : ℂ) (hr : r ≠ 0)
    (c : Fin 5 → ℂ) (hc0 : c 0 = 4 / 17) (hc4 : c 4 = 1 / 17)
    (G : Matrix (Fin 5 × κ) (Fin 5 × κ) ℂ)
    (hG : ∀ i a i' a', G (i, a) (i', a') = (if i = i' then c i else 0) * σ a a')
    (hGG : G * G = r⁻¹ • G) : σ = 0 := by
  have key : ∀ i a a', c i * c i * (σ * σ) a a' = r⁻¹ * (c i * σ a a') := by
    intro i a a'
    have h := congrFun (congrFun hGG (i, a)) (i, a')
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, hG] at h
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [← h, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a'' _
    ring
  ext a a'
  have h0 := key 0 a a'
  have h4 := key 4 a a'
  rw [hc0] at h0
  rw [hc4] at h4
  simp only [Matrix.zero_apply]
  have : (12 : ℂ) / 17 * (r⁻¹ * σ a a') = 0 := by linear_combination h0 - 16 * h4
  have h12 : (12 : ℂ) / 17 ≠ 0 := by norm_num
  have hri : r⁻¹ ≠ 0 := inv_ne_zero hr
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h12
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hri
    · exact h'

/-- Part three of Corollary 2.5, from the exact self-test (Theorem 2.2). -/
theorem no_maxent (S : SelfTestG5.QPR.Strategy G5) (ψ : S.Alice × S.Bob → ℂ)
    (hME : IsMaximallyEntangled ψ) (hρ : S.state.matrix = Matrix.vecMulVec ψ (star ψ)) :
    S.winProbability ≠ 1 := by
  intro hwin
  obtain ⟨kA, kB, WA, WB, hWA, hWB, hmain⟩ := theorem_2_2 S hwin
  let Ω : (S.Alice × S.Bob) × Unit → ℂ := fun q => ψ q.1
  have hΩ : IsPurification S.state.matrix Ω := by
    unfold IsPurification WildeQIT.partialTraceRight
    rw [hρ]; ext p p'; simp [Ω, vecMulVec_apply]
  obtain ⟨χ, hχ, h0, -⟩ := hmain Unit Ω hΩ
  obtain ⟨r, α, β, hr, hα, hβ, hψ⟩ := hME
  -- matrices of the Schmidt vectors
  let Amat : Matrix S.Alice (Fin r) ℂ := Matrix.of fun a k => α k a
  let Bmat : Matrix S.Bob (Fin r) ℂ := Matrix.of fun b k => β k b
  have hAA : Amatᴴ * Amat = 1 := by
    ext k l
    have := hα k l
    simp only [dotProduct, Pi.star_apply] at this
    simp only [mul_apply, conjTranspose_apply, Amat, of_apply, one_apply]
    rw [this]
  have hBB : Bmatᴴ * Bmat = 1 := by
    ext k l
    have := hβ k l
    simp only [dotProduct, Pi.star_apply] at this
    simp only [mul_apply, conjTranspose_apply, Bmat, of_apply, one_apply]
    rw [this]
  set cst : ℂ := ((Real.sqrt r)⁻¹ : ℂ) with hcst
  let ψmat : Matrix S.Alice S.Bob ℂ := Matrix.of fun a b => ψ (a, b)
  have hψmat : ψmat = cst • (Amat * Bmatᵀ) := by
    ext a b
    simp only [ψmat, of_apply, hψ, Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply,
      Amat, Bmat]
  have hcc : cst * star cst = (r : ℂ)⁻¹ := by
    rw [hcst]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hs : star ((Real.sqrt r : ℂ))⁻¹ = ((Real.sqrt r : ℂ))⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [hs, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr0]
    push_cast; rfl
  -- the extracted vector as a matrix
  let Ψ := extractionMap Unit WA WB *ᵥ Ω
  let Φmat : Matrix (Fin 5 × Fin kA) (Fin 5 × Fin kB) ℂ := Matrix.of fun p q => Ψ ((p, q), ())
  have hΦ1 : Φmat = WA * ψmat * WBᵀ := by
    ext p q
    simp only [Φmat, Ψ, extractionMap, mulVec, dotProduct, kroneckerMap_apply,
      Fintype.sum_prod_type, Ω, ψmat, mul_apply, transpose_apply, of_apply, one_apply,
      Fintype.sum_unique, if_true, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have hΦ2 : ∀ i a j b, Φmat (i, a) (j, b) = psiStar (i, j) * χ ((a, b), ()) := by
    intro i a j b
    show (extractionMap Unit WA WB *ᵥ Ω) (((i, a), (j, b)), ()) = _
    rw [h0]; rfl
  let G := Φmat * Φmatᴴ
  have hWA' : WAᴴ * WA = 1 := hWA
  have e1 : G = WA * (ψmat * ψmatᴴ) * WAᴴ := by
    have hT := transpose_isometry WB hWB
    calc G = WA * ψmat * WBᵀ * (WA * ψmat * WBᵀ)ᴴ := by rw [← hΦ1]
      _ = WA * (ψmat * (WBᵀ * WBᵀᴴ) * ψmatᴴ) * WAᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = WA * (ψmat * ψmatᴴ) * WAᴴ := by rw [hT, Matrix.mul_one]
  have e2 : ψmat * ψmatᴴ = (r : ℂ)⁻¹ • (Amat * Amatᴴ) := by
    have hT := transpose_isometry Bmat hBB
    rw [hψmat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc]
    congr 1
    calc Amat * Bmatᵀ * (Amat * Bmatᵀ)ᴴ = Amat * (Bmatᵀ * Bmatᵀᴴ) * Amatᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Amat * Amatᴴ := by rw [hT, Matrix.mul_one]
  have hV : (WA * Amat)ᴴ * (WA * Amat) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc WAᴴ, hWA', Matrix.one_mul, hAA]
  have e3 : G = (r : ℂ)⁻¹ • ((WA * Amat) * (WA * Amat)ᴴ) := by
    rw [e1, e2, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hGG : G * G = (r : ℂ)⁻¹ • G := by
    rw [e3, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (WA * Amat)ᴴ, hV, Matrix.one_mul]
  -- the block structure of `G`
  let σ : Matrix (Fin kA) (Fin kA) ℂ :=
    Matrix.of fun a a' => ∑ b, χ ((a, b), ()) * star (χ ((a', b), ()))
  let c : Fin 5 → ℂ := fun i => ((dval i ^ 2 / 17 : ℝ) : ℂ)
  have hGent : ∀ i a i' a', G (i, a) (i', a') = (if i = i' then c i else 0) * σ a a' := by
    intro i a i' a'
    have hps : ∀ j, psiStar (i, j) * star (psiStar (i', j)) =
        if i = j then (if i' = j then c i else 0) else 0 := by
      intro j
      rw [psiStar_apply, psiStar_apply]
      by_cases h1 : i = j
      · by_cases h2 : i' = j
        · subst h1; subst h2
          simp only [if_true, c, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul]; congr 1
          have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 17 ≠ 0 := by positivity
          field_simp; rw [h17]
        · simp [h1, h2]
      · simp [h1]
    simp only [G, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hΦ2, star_mul']
    have : ∀ j b, psiStar (i, j) * χ ((a, b), ()) * (star (psiStar (i', j)) *
        star (χ ((a', b), ()))) =
        (psiStar (i, j) * star (psiStar (i', j))) * (χ ((a, b), ()) * star (χ ((a', b), ()))) := by
      intro j b; ring
    simp only [this, ← Finset.mul_sum, hps]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, σ, of_apply]
    by_cases hii : i = i'
    · subst hii; simp
    · simp [hii, Ne.symm hii]
  have hσ := block_contra σ (r : ℂ) (by exact_mod_cast (show r ≠ 0 by omega)) c
    (by simp only [c, show dval 0 = 2 from rfl]; norm_num)
    (by simp only [c, show dval 4 = 1 from rfl]; norm_num) G hGent hGG
  -- but `Tr σ = ‖χ‖² = 1`
  have htr : ∑ a, σ a a = 1 := by
    rw [← star_dot_self_of_vnorm χ hχ]
    simp only [σ, of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_unique]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hσ] at htr
  simp at htr

end W59

open SelfTestG5

/-- **Corollary 2.5 (Pseudo-telepathy and the necessity of nonmaximal entanglement)**
(arXiv:2609.24349v1, p. 4). The game `G5` has classical value `11/12` and quantum value one, and no
maximally entangled pure state of any finite dimension (any Schmidt rank) admits a perfect strategy:
for every strategy whose state is `|ψ⟩⟨ψ|` with `ψ` maximally entangled, `ω(G5; ρ, M, N) ≠ 1`. -/
theorem solution :
    classicalValue G5 = 11 / 12 ∧ SelfTestG5.QPR.entangledValue G5 = 1 ∧
      ∀ (S : SelfTestG5.QPR.Strategy G5) (ψ : S.Alice × S.Bob → ℂ),
        IsMaximallyEntangled ψ → S.state.matrix = Matrix.vecMulVec ψ (star ψ) →
        S.winProbability ≠ 1 :=
  ⟨W59.classical_value_eq, W59.entangled_value_eq, fun S ψ h1 h2 => W59.no_maxent S ψ h1 h2⟩
