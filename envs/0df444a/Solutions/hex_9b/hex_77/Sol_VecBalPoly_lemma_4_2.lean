-- Prove2me | solution 1 for VecBalPoly.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:47.879291+00:00
-- url     : https://prove2.me/submissions/b57518fc-3e2b-4102-ba33-f19fafa0b7f5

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

lemma N_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    (W A st + B A st) j k = (W A st + B A st) k j := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma M_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = M A st k j := by
  rw [M_apply, M_apply, N_symm, mul_comm (oneV st j)]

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

lemma quad_W_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (W A st *ᵥ x) := by
  rw [quad_W]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (w_nonneg ..) (sq_nonneg _)

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

lemma quad_M_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M A st *ᵥ x) := by
  rw [quad_M, add_mulVec, dotProduct_add]
  have := quad_W_nonneg A st x
  have := quad_B_nonneg A st x
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ x))
  linarith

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

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

theorem VecBalPoly.chk_lemma_4_2 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
      K < (st.V.card : ℝ) → 1 < L A st → L A st ≤ 2 →
      (Module.finrank ℝ (Submodule.span ℝ
          {v : st.V → ℝ | ∃ μ : ℝ, L A st / 2 ≤ μ ∧ MV A st *ᵥ v = μ • v}) : ℝ)
        ≤ 4 * st.V.card / K + 1 / 2 := by
  intro m n A st hcl hs hL1 hL2
  obtain ⟨_, _, hT, hspread, _, hcol⟩ := hcl
  set s : ℝ := (st.V.card : ℝ) with hsdef
  have hK : K = 16 := rfl
  have hs0 : 0 < s := lt_trans (by rw [hK]; norm_num) hs
  -- trace bound
  have htrW : ∑ j ∈ st.V, W A st j j ≤ L A st * s / 16 := by
    have h1 : ∑ j ∈ st.V, W A st j j ≤
        (∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * q A st i ^ 2) / 16 := by
      simp only [W_apply]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (w_nonneg ..)
      have hpq : ∀ j, p A st i j * p A st i j ≤ p A st i j * (q A st i / 16) := by
        intro j
        by_cases hj : j ∈ st.T i
        · refine mul_le_mul_of_nonneg_left ?_ (p_nonneg ..)
          have := hspread i j hj
          rw [hK] at this
          simpa [p, VecBalPoly.b, hj] using this
        · simp [p_eq_zero A st i j hj]
      calc ∑ j ∈ st.V, p A st i j * p A st i j
          ≤ ∑ j, p A st i j * p A st i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => mul_nonneg (p_nonneg ..) (p_nonneg ..)
        _ ≤ ∑ j, p A st i j * (q A st i / 16) := Finset.sum_le_sum fun j _ => hpq j
        _ = q A st i ^ 2 / 16 := by rw [← Finset.sum_mul, sum_p]; ring
    rw [← quad_W_one A st hT] at h1
    have := quad_W_one_le A st
    rw [← hsdef] at this
    linarith
  have htrB : ∑ j ∈ st.V, B A st j j ≤ s / 16 := by
    simp only [B_apply, if_true]
    rw [← Finset.mul_sum, Finset.sum_comm, hK]
    have : ∑ i ∈ lar A st, ∑ j ∈ st.V, p A st i j ≤ s := by
      refine le_trans ?_ (sum_q_le A st hT hcol)
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (lar A st))
          fun i _ _ => q_nonneg A st i)
      rw [← sum_p]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => p_nonneg ..
    linarith
  have htrE : ∑ j ∈ st.V, eta n * (oneV st j * oneV st j) ≤ 1 / 16 := by
    have : ∑ j ∈ st.V, eta n * (oneV st j * oneV st j) = eta n * s := by
      rw [Finset.sum_congr rfl (g := fun _ => eta n) (fun j hj => by simp [oneV, hj])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [this]
    have hsn : s ≤ n := by
      rw [hsdef]; exact_mod_cast (card_finset_fin_le st.V)
    have hn : (0 : ℝ) < n := lt_of_lt_of_le hs0 hsn
    unfold eta
    rw [hK, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have htr : ∑ j ∈ st.V, M A st j j ≤ L A st * s / 16 + s / 16 + 1 / 16 := by
    simp only [M_apply, Matrix.add_apply]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  -- spectral part
  have hH : (MV A st).IsHermitian := by
    refine Matrix.IsHermitian.ext fun j k => ?_
    simp only [star_trivial, MV, submatrix_apply]
    exact M_symm ..
  have hPSD : (MV A st).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [star_trivial]
    set z : Fin n → ℝ := fun j => if h : j ∈ st.V then x ⟨j, h⟩ else 0 with hz
    have hzx : ∀ j : st.V, z j.1 = x j := fun j => by simp [hz, j.2]
    have hz0 : ∀ j, j ∉ st.V → z j = 0 := fun j hj => by simp [hz, hj]
    have hres : ∀ f : Fin n → ℝ, (∀ j, j ∉ st.V → f j = 0) → ∑ j : st.V, f j.1 = ∑ j, f j := by
      intro f hf
      rw [Finset.sum_coe_sort st.V f]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j hj
    have : x ⬝ᵥ (MV A st *ᵥ x) = z ⬝ᵥ (M A st *ᵥ z) := by
      simp only [dotProduct, mulVec, MV, submatrix_apply, ← hzx]
      rw [← hres (fun j => z j * ∑ k, M A st j k * z k) (fun j hj => by simp [hz0 j hj])]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hres (fun k => M A st j.1 k * z k) (fun k hk => by simp [hz0 k hk])]
    rw [this]
    exact quad_M_nonneg ..
  set ev := hH.eigenvalues with hev
  set bas := hH.eigenvectorBasis with hbas
  set J := Finset.univ.filter (fun k : st.V => L A st / 2 ≤ ev k) with hJ
  have hev0 : ∀ k, 0 ≤ ev k := fun k => hPSD.eigenvalues_nonneg k
  have htrace : ∑ k, ev k = ∑ j ∈ st.V, M A st j j := by
    have h := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [hev, ← h, ← Finset.sum_coe_sort st.V (fun j => M A st j j)]
    rfl
  have hcard : (J.card : ℝ) * (L A st / 2) ≤ ∑ j ∈ st.V, M A st j j := by
    rw [← htrace, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hev0 k
  have hrank : Module.finrank ℝ (Submodule.span ℝ
      {v : st.V → ℝ | ∃ μ : ℝ, L A st / 2 ≤ μ ∧ MV A st *ᵥ v = μ • v}) ≤ J.card := by
    set G : Finset (st.V → ℝ) := J.image (fun k => (bas k).ofLp) with hG
    have hle : Submodule.span ℝ
        {v : st.V → ℝ | ∃ μ : ℝ, L A st / 2 ≤ μ ∧ MV A st *ᵥ v = μ • v}
          ≤ Submodule.span ℝ (G : Set (st.V → ℝ)) := by
      rw [Submodule.span_le]
      rintro v ⟨μ, hμ, hv⟩
      have hcoef : ∀ k, k ∉ J → (bas k).ofLp ⬝ᵥ v = 0 := by
        intro k hk
        have hlt : ev k < L A st / 2 := by
          simpa [hJ] using hk
        have hbk : MV A st *ᵥ (bas k).ofLp = ev k • (bas k).ofLp := hH.mulVec_eigenvectorBasis k
        have hsym : (bas k).ofLp ⬝ᵥ (MV A st *ᵥ v) = (MV A st *ᵥ (bas k).ofLp) ⬝ᵥ v := by
          rw [dotProduct_mulVec]
          have hT' : (MV A st)ᵀ = MV A st := by
            ext a c
            exact M_symm ..
          rw [← mulVec_transpose, hT']
        rw [hv, hbk, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
        have : (μ - ev k) * ((bas k).ofLp ⬝ᵥ v) = 0 := by rw [sub_mul, hsym, sub_self]
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      have hexp := bas.sum_repr' (WithLp.toLp 2 v)
      have hv' : v = ∑ k, ((bas k).ofLp ⬝ᵥ v) • (bas k).ofLp := by
        have := congrArg WithLp.ofLp hexp
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at this
        conv_lhs => rw [← this]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [SetLike.mem_coe, hv']
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : k ∈ J
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)
      · rw [hcoef k hk, zero_smul]; exact Submodule.zero_mem _
    refine le_trans (Submodule.finrank_mono hle) ?_
    exact le_trans (finrank_span_finset_le_card G) Finset.card_image_le
  have hfin : (J.card : ℝ) ≤ 4 * s / 16 + 1 / 2 := by
    have h := hcard.trans htr
    have hL0 : 0 < L A st := lt_trans one_pos hL1
    have h2 : (J.card : ℝ) * L A st ≤ (4 * s / 16 + 1 / 2) * L A st := by
      have : s ≤ s * L A st := le_mul_of_one_le_right hs0.le hL1.le
      linarith
    exact le_of_mul_le_mul_right h2 hL0
  rw [hK]
  exact le_trans (by exact_mod_cast hrank) hfin

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

theorem solution : type_of% @VecBalPoly.chk_lemma_4_2 := @VecBalPoly.chk_lemma_4_2
