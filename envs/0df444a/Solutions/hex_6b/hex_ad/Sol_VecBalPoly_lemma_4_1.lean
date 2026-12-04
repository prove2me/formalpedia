-- Prove2me | solution 1 for VecBalPoly.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:47.91347+00:00
-- url     : https://prove2.me/submissions/bc86ea94-2f64-40b1-a1b4-d2d91d0b4255

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-- unit vectors supported on `V` -/
def sph (V : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | (∀ j, j ∉ V → v j = 0) ∧ ∑ j, v j ^ 2 = 1}

lemma isCompact_sph (V : Finset (Fin n)) : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : sph V = (⋂ j, ⋂ _ : j ∉ V, {v : Fin n → ℝ | v j = 0}) ∩
        {v | ∑ j, v j ^ 2 = 1} := by
      ext v; simp [sph]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

lemma single_mem_sph {V : Finset (Fin n)} {j : Fin n} (hj : j ∈ V) :
    (Pi.single j 1 : Fin n → ℝ) ∈ sph V := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma quad_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) :
    (a • z) ⬝ᵥ (Q *ᵥ (a • z)) = a ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- If `vᵀQv ≤ c` on the unit sphere of `V`, then `zᵀQz ≤ c‖z‖²` on all vectors supported on `V`. -/
lemma quad_le_of_sph (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : ℝ)
    (h : ∀ v ∈ sph V, v ⬝ᵥ (Q *ᵥ v) ≤ c) (z : Fin n → ℝ) (hz : ∀ j, j ∉ V → z j = 0) :
    z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2 := by
  set S := ∑ j, z j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have : z = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
        (hS ▸ h0.symm) j (Finset.mem_univ j)
      simpa using this
    rw [this, ← h0]; simp
  · set a := (Real.sqrt S)⁻¹ with ha
    have ha2 : a ^ 2 = S⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hS0]
    have hmem : a • z ∈ sph V := by
      refine ⟨fun j hj => by simp [hz j hj], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hS, ha2, inv_mul_cancel₀ hpos.ne']
    have := h _ hmem
    rw [quad_smul, ha2, inv_mul_le_iff₀ hpos] at this
    linarith [mul_comm S c]

lemma dot_quad (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = ∑ j, ∑ k, x j * (Q j k * y k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- A form with nonnegative entries on `V × V` has a nonnegative maximiser on the unit sphere. -/
lemma exists_max_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (hV : V.Nonempty)
    (hQ : ∀ j ∈ V, ∀ k ∈ V, 0 ≤ Q j k) :
    ∃ v ∈ sph V, (∀ j, 0 ≤ v j) ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ (v ⬝ᵥ (Q *ᵥ v)) * ∑ j, z j ^ 2 := by
  obtain ⟨j0, hj0⟩ := hV
  have hcont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dot_quad]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sph V).exists_isMaxOn ⟨_, single_mem_sph hj0⟩
    hcont.continuousOn
  set a : Fin n → ℝ := fun j => |v j| with ha
  have hamem : a ∈ sph V := by
    refine ⟨fun j hj => by simp [ha, hv.1 j hj], ?_⟩
    simp only [ha, sq_abs]; exact hv.2
  have hle : v ⬝ᵥ (Q *ᵥ v) ≤ a ⬝ᵥ (Q *ᵥ a) := by
    rw [dot_quad, dot_quad]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hj : j ∈ V
    · by_cases hk : k ∈ V
      · have h1 : v j * v k ≤ a j * a k := by
          simp only [ha, ← abs_mul]; exact le_abs_self _
        have := mul_le_mul_of_nonneg_left h1 (hQ j hj k hk)
        nlinarith
      · simp [ha, hv.1 k hk]
    · simp [ha, hv.1 j hj]
  refine ⟨a, hamem, fun j => abs_nonneg _, fun z hz => ?_⟩
  exact quad_le_of_sph Q V _ (fun w hw => le_trans (hmax hw) hle) z hz

/-! ### The matrix `M` -/

open Classical in
/-- medium rows -/
noncomputable def med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsMedium A st i)

open Classical in
/-- large rows -/
noncomputable def lar (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsLarge A st i)

lemma mem_med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    i ∈ med A st ↔ IsMedium A st i := by simp [med]

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  unfold K
  positivity

lemma eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta K; positivity

lemma W_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    W A st j k = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i j * p A st i k) := by
  unfold W med
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma B_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    B A st j k = (1 / K) * ∑ i ∈ lar A st, if j = k then p A st i j else 0 := by
  unfold B lar
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]

lemma M_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = (W A st + B A st) j k + eta n * (oneV st j * oneV st k) := by
  unfold M
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma N_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    0 ≤ (W A st + B A st) j k := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  refine add_nonneg ?_ (mul_nonneg (by unfold K; norm_num) ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (w_nonneg ..) (mul_nonneg (p_nonneg ..) (p_nonneg ..))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    exacts [p_nonneg .., le_rfl]

lemma eta_le_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) {j k : Fin n} (hj : j ∈ st.V)
    (hk : k ∈ st.V) : eta n ≤ M A st j k := by
  rw [M_apply]
  have := N_nonneg A st j k
  simp only [oneV, if_pos hj, if_pos hk, mul_one]
  linarith

lemma dot_vecMulVec (a x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  have : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext j
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma quad_W (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (W A st *ᵥ x) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ x) ^ 2 := by
  unfold W med
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dot_vecMulVec]

lemma quad_B (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (B A st *ᵥ x) = (1 / K) * ∑ i ∈ lar A st, ∑ j, p A st i j * x j ^ 2 := by
  unfold B lar
  simp only [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ x) =
      x ⬝ᵥ ((W A st + B A st) *ᵥ x) + eta n * (oneV st ⬝ᵥ x) ^ 2 := by
  unfold M
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, dot_vecMulVec, smul_eq_mul]

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

/-! ### `L` as the largest Rayleigh value -/

/-- `L` is attained at a nonnegative unit vector and bounds the Rayleigh quotient. -/
theorem exists_L_max (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v ∈ sph st.V, (∀ j, 0 ≤ v j) ∧ v ⬝ᵥ (M A st *ᵥ v) = L A st ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  obtain ⟨v, hv, hv0, hmax⟩ := exists_max_nonneg (M A st) st.V hV
    (fun j hj k hk => le_trans (eta_nonneg n) (eta_le_M A st hj hk))
  have hL : L A st = v ⬝ᵥ (M A st *ᵥ v) := by
    unfold L
    rw [if_neg hV.ne_empty]
    refine IsGreatest.csSup_eq ⟨⟨v, hv.1, hv.2, rfl⟩, ?_⟩
    rintro ρ ⟨z, hz, hz1, rfl⟩
    have := hmax z hz
    rwa [hz1, mul_one] at this
  rw [hL]
  exact ⟨v, hv, hv0, rfl, hmax⟩

/-- Every vector supported on `V` has `zᵀMz ≤ L‖z‖²` (no nonemptiness needed). -/
theorem quad_le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) : z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : z = 0 := funext fun j => hz j (by simp [h])
    simp [this]
  · obtain ⟨_, _, _, _, hmax⟩ := exists_L_max A st h
    exact hmax z hz

/-! ### Facts at a clean state -/

lemma sum_p (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    ∑ j, p A st i j = q A st i := by
  unfold p b q
  rw [← Finset.sum_subset (Finset.subset_univ (st.T i))]
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
  · intro j _ hj; rw [if_neg hj]; ring

lemma p_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n)
    (hj : j ∉ st.T i) : p A st i j = 0 := by
  simp [p, b, hj]

lemma oneV_supp (st : St m n) : ∀ j, j ∉ st.V → oneV st j = 0 := fun j hj => by
  simp [oneV, hj]

lemma sum_oneV_sq (st : St m n) : ∑ j, oneV st j ^ 2 = st.V.card := by
  have : ∀ j, oneV st j ^ 2 = if j ∈ st.V then 1 else 0 := fun j => by
    unfold oneV; split_ifs <;> norm_num
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma p_dot_oneV (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m)
    (hT : st.T i ⊆ st.V) : p A st i ⬝ᵥ oneV st = q A st i := by
  rw [← sum_p]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · simp [oneV, hj]
  · rw [p_eq_zero A st i j (fun h => hj (hT h)), zero_mul]

lemma sum_q_le (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hT : ∀ i, st.T i ⊆ st.V)
    (hcol : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : ∑ i, q A st i ≤ st.V.card := by
  have h1 : ∀ i, q A st i ≤ ∑ j ∈ st.V, A i j ^ 2 := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (hT i) fun _ _ _ => sq_nonneg _
  calc ∑ i, q A st i ≤ ∑ i, ∑ j ∈ st.V, A i j ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ j ∈ st.V, ∑ i, A i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j ∈ st.V, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcol j
    _ = st.V.card := by simp

lemma q_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) : 0 ≤ q A st i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `1ᵀW1 = ∑ w q²` -/
lemma quad_W_one (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hT : ∀ i, st.T i ⊆ st.V) :
    oneV st ⬝ᵥ (W A st *ᵥ oneV st) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * q A st i ^ 2 := by
  rw [quad_W]
  simp only [p_dot_oneV A st _ (hT _)]

lemma quad_W_one_le (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    oneV st ⬝ᵥ (W A st *ᵥ oneV st) ≤ L A st * st.V.card := by
  have h := quad_le_L A st (oneV st) (oneV_supp st)
  rw [sum_oneV_sq, quad_M, add_mulVec, dotProduct_add] at h
  have := quad_B_nonneg A st (oneV st)
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ oneV st))
  linarith

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

theorem VecBalPoly.chk_lemma_4_1 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
      K < (st.V.card : ℝ) → L A st ≤ 2 →
      ((Finset.univ.filter (fun i => IsLarge A st i)).card +
        (Finset.univ.filter (fun iσ : Fin m × Bool =>
          IsMedium A st iσ.1 ∧ -1 ≤ u A st iσ.1 iσ.2)).card : ℝ) < 5 * st.V.card / K := by
  intro m n A st hcl hs hL
  obtain ⟨_, _, hT, _, hscale, hcol⟩ := hcl
  set s : ℝ := (st.V.card : ℝ) with hsdef
  have hK : K = 16 := rfl
  have hs0 : 0 < s := lt_trans (by rw [hK]; norm_num) hs
  set Lg := Finset.univ.filter (fun i => IsLarge A st i) with hLg
  set Ti := Finset.univ.filter (fun iσ : Fin m × Bool =>
    IsMedium A st iσ.1 ∧ -1 ≤ u A st iσ.1 iσ.2) with hTi
  have h1 : (Lg.card : ℝ) * 256 ≤ s := by
    have : ∑ i ∈ Lg, (256 : ℝ) ≤ ∑ i ∈ Lg, q A st i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have : K ^ 2 < q A st i := (Finset.mem_filter.1 hi).2
      rw [hK] at this; linarith
    rw [Finset.sum_const, nsmul_eq_mul] at this
    refine this.trans (le_trans ?_ (sum_q_le A st hT hcol))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => q_nonneg ..
  have h2 : (Ti.card : ℝ) * (31 / 4) ≤ 2 * s := by
    have hlow : ∀ x ∈ Ti, (31 / 4 : ℝ) ≤ w A st x.1 x.2 * q A st x.1 ^ 2 := by
      rintro ⟨i, σ⟩ hx
      obtain ⟨hmed, hu⟩ := (Finset.mem_filter.1 hx).2
      simp only at hmed hu ⊢
      obtain ⟨hq1, hq2, _⟩ := hscale i hmed
      have hq0 : 0 < q A st i := hmed.1
      have hr2 : 0 < st.r i ^ 2 := lt_of_lt_of_le hq0 hq1
      have hexp : (31 / 32 : ℝ) ≤ Real.exp (u A st i σ / (2 * K)) := by
        have := Real.add_one_le_exp (u A st i σ / (2 * K))
        have h' : -(1 / 32 : ℝ) ≤ u A st i σ / (2 * K) := by
          rw [hK, le_div_iff₀ (by norm_num)]; linarith
        linarith
      have hratio : (1 / 16 : ℝ) ≤ q A st i ^ 2 / st.r i ^ 4 := by
        rw [show st.r i ^ 4 = (st.r i ^ 2) ^ 2 by ring, le_div_iff₀ (by positivity)]
        nlinarith
      have e : w A st i σ * q A st i ^ 2 =
          128 * (q A st i ^ 2 / st.r i ^ 4) * Real.exp (u A st i σ / (2 * K)) := by
        unfold w
        have : K ^ 2 = 256 := by rw [hK]; norm_num
        rw [this]; ring
      rw [e]
      have : 128 * (1 / 16) * (31 / 32) ≤
          128 * (q A st i ^ 2 / st.r i ^ 4) * Real.exp (u A st i σ / (2 * K)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hexp (by norm_num)
          (mul_nonneg (by norm_num) (le_trans (by norm_num) hratio))
      linarith
    have hsum : ∑ x ∈ Ti, w A st x.1 x.2 * q A st x.1 ^ 2 ≤
        ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * q A st i ^ 2 := by
      rw [← Finset.sum_product (med A st) Finset.univ
        (fun x : Fin m × Bool => w A st x.1 x.2 * q A st x.1 ^ 2)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        (fun x _ _ => mul_nonneg (w_nonneg ..) (sq_nonneg _))
      rw [Finset.mem_product, mem_med]
      exact ⟨(Finset.mem_filter.1 hx).2.1, Finset.mem_univ _⟩
    rw [← quad_W_one A st hT] at hsum
    have h3 := Finset.sum_le_sum hlow
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 := quad_W_one_le A st
    have h5 : L A st * s ≤ 2 * s := mul_le_mul_of_nonneg_right hL hs0.le
    linarith
  rw [hK, lt_div_iff₀ (by norm_num)]
  linarith

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

theorem solution : type_of% @VecBalPoly.chk_lemma_4_1 := @VecBalPoly.chk_lemma_4_1
