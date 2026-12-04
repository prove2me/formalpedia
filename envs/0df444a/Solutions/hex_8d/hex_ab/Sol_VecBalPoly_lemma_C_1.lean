-- Prove2me | solution 1 for VecBalPoly.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:56:06.57105+00:00
-- url     : https://prove2.me/submissions/c57ad264-ce85-492a-b764-8170ed6b58a1

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi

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

/-- A maximiser of the Rayleigh quotient of a symmetric form is an eigenvector on `V`. -/
lemma eigen_of_max (Q : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ j k, Q j k = Q k j)
    (V : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ sph V) (c : ℝ) (hc : v ⬝ᵥ (Q *ᵥ v) = c)
    (hmax : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2) :
    ∀ j ∈ V, (Q *ᵥ v) j = c * v j := by
  intro j hj
  set u : Fin n → ℝ := Pi.single j 1 with hu
  have humem := single_mem_sph hj
  have h1 : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) j := by simp [hu]
  have h2 : v ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ v) j := by
    rw [dotProduct_mulVec]
    have : v ᵥ* Q = Q *ᵥ v := by
      funext k
      simp only [vecMul, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l k, mul_comm]
    rw [this]; simp [hu]
  have h3 : ∑ k, v k * u k = v j := by
    change v ⬝ᵥ u = v j
    simp [hu]
  set a := (Q *ᵥ v) j - c * v j with ha
  set b := u ⬝ᵥ (Q *ᵥ u) - c with hb
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := by
    intro t
    have hz : ∀ k, k ∉ V → (v + t • u) k = 0 := fun k hk => by
      have := humem.1 k hk
      simp [hv.1 k hk, hu, this]
    have := hmax _ hz
    have hL : (v + t • u) ⬝ᵥ (Q *ᵥ (v + t • u)) =
        c + 2 * t * (Q *ᵥ v) j + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, hc]
      ring
    have hR : ∑ k, (v + t • u) k ^ 2 = 1 + 2 * t * v j + t ^ 2 := by
      have : ∀ k, (v + t • u) k ^ 2 = v k ^ 2 + 2 * t * (v k * u k) + t ^ 2 * u k ^ 2 := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h3, hv.2, hu, humem.2, mul_one]
    rw [hL, hR] at this
    rw [ha, hb]; nlinarith
  have ha0 : a = 0 := by
    set d := |b| + 1 with hd
    have hdpos : 0 < d := by positivity
    have := key (a / d)
    have e : 2 * (a / d) * a + (a / d) ^ 2 * b = a ^ 2 * (2 * d + b) / d ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity), zero_mul] at this
    have h4 : 0 < 2 * d + b := by
      have := neg_abs_le b
      have := abs_nonneg b
      rw [hd]; linarith
    have h5 : a ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos h h4))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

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

lemma eta_pos_of (V : Finset (Fin n)) (hV : V.Nonempty) : 0 < eta n := by
  obtain ⟨j, _⟩ := hV
  have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold eta K; positivity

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

lemma L_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : 0 ≤ L A st := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · simp [L, h]
  · obtain ⟨v, _, _, hv, _⟩ := exists_L_max A st h
    rw [← hv]; exact quad_M_nonneg ..

/-- The top eigenvector of Lemma 4.3: strictly positive on `V`. -/
theorem exists_top (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) := by
  obtain ⟨v, hv, hv0, hval, hmax⟩ := exists_L_max A st hV
  have heig := eigen_of_max (M A st) (M_symm A st) st.V v hv (L A st) hval hmax
  have heta := eta_pos_of st.V hV
  have hex : ∃ k ∈ st.V, 0 < v k := by
    by_contra h
    push Not at h
    have : ∀ k, v k = 0 := fun k => by
      by_cases hk : k ∈ st.V
      · exact le_antisymm (h k hk) (hv0 k)
      · exact hv.1 k hk
    have h1 := hv.2
    simp [this] at h1
  obtain ⟨k0, hk0, hpos⟩ := hex
  refine ⟨v, hv.1, hv.2, fun j hj => ?_, heig⟩
  have h1 : 0 < (M A st *ᵥ v) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · by_cases hk : k ∈ st.V
      · exact mul_nonneg (le_trans heta.le (eta_le_M A st hj hk)) (hv0 k)
      · simp [hv.1 k hk]
    · exact mul_pos (lt_of_lt_of_le heta (eta_le_M A st hj hk0)) hpos
  rw [heig j hj] at h1
  exact pos_of_mul_pos_right h1 (L_nonneg A st)

lemma dot_eig_supp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v z : Fin n → ℝ) (c : ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) :
    z ⬝ᵥ (M A st *ᵥ v) = c * (z ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · rw [hv j hj]; ring
  · simp [hz j hj]

lemma dot_M_comm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ y) = y ⬝ᵥ (M A st *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  funext k
  simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [M_symm A st l k, mul_comm]

/-- Any eigenvalue (on `V`) with an eigenvector strictly positive on `V` equals `L`. -/
theorem eq_L_of_pos_eigen (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (c : ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hpos : ∀ j ∈ st.V, 0 < v j)
    (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) : c = L A st := by
  obtain ⟨t, hts, _, htpos, hteig⟩ := exists_top A st hV
  have h1 := dot_eig_supp A st v t c hts hv
  have h2 := dot_eig_supp A st t v (L A st) hs hteig
  rw [dot_M_comm, h2, dotProduct_comm v t] at h1
  have h3 : 0 < t ⬝ᵥ v := by
    obtain ⟨j0, hj0⟩ := hV
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (htpos _ hj0) (hpos _ hj0)⟩
    by_cases hk : k ∈ st.V
    · exact (mul_pos (htpos _ hk) (hpos _ hk)).le
    · simp [hts k hk]
  exact (mul_right_cancel₀ h3.ne' h1).symm

/-- The spectral gap of Lemma 4.3, for any top eigenvector which is positive on `V`. -/
theorem gap (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (z : Fin n → ℝ) (hz : ∀ j, j ∉ st.V → z j = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2 := by
  obtain ⟨v0, hv0, hv00, hmax⟩ := exists_max_nonneg (W A st + B A st) st.V hV
    (fun j _ k _ => N_nonneg A st j k)
  set lamN := v0 ⬝ᵥ ((W A st + B A st) *ᵥ v0) with hlam
  have hone : ∀ y : Fin n → ℝ, (∀ j, j ∉ st.V → y j = 0) → oneV st ⬝ᵥ y = ∑ j, y j := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ st.V
    · simp [oneV, hj]
    · simp [oneV, hj, hy j hj]
  have hsum1 : 1 ≤ (∑ j, v0 j) ^ 2 := by
    rw [← hv0.2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv00 j
  have hLge : lamN + eta n ≤ L A st := by
    have h1 := quad_le_L A st v0 hv0.1
    rw [hv0.2, mul_one, quad_M, hone v0 hv0.1, ← hlam] at h1
    have := mul_le_mul_of_nonneg_left hsum1 (eta_nonneg n)
    linarith
  set a := ∑ j, z j with ha
  set b := -∑ j, v j with hb
  have hbne : b ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hV
    have : 0 < ∑ j, v j := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, hpos _ hj0⟩
      by_cases hk : k ∈ st.V
      · exact (hpos _ hk).le
      · simp [hs k hk]
    rw [hb]; exact neg_ne_zero.2 this.ne'
  set y := a • v + b • z with hy
  have hys : ∀ j, j ∉ st.V → y j = 0 := fun j hj => by simp [hy, hs j hj, hz j hj]
  have hysum : ∑ j, y j = 0 := by
    simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ha]
    rw [hb]; ring
  have h1 := hmax y hys
  have hyM : y ⬝ᵥ ((W A st + B A st) *ᵥ y) = y ⬝ᵥ (M A st *ᵥ y) := by
    rw [quad_M, hone y hys, hysum]; ring
  have hvv : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
    rw [dot_eig_supp A st v v _ hs hv]
    have : v ⬝ᵥ v = 1 := by rw [← hv1]; simp only [dotProduct, sq]
    rw [this, mul_one]
  have hzMv : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
    rw [dot_eig_supp A st v z _ hz hv, hzv, mul_zero]
  have hvMz : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, hzMv]
  have hquad : y ⬝ᵥ (M A st *ᵥ y) = a ^ 2 * L A st + b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) := by
    simp only [hy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvv, hzMv, hvMz]
    ring
  have hnorm : ∑ j, y j ^ 2 = a ^ 2 + b ^ 2 * ∑ j, z j ^ 2 := by
    have : ∀ k, y k ^ 2 = a ^ 2 * v k ^ 2 + 2 * a * b * (z k * v k) + b ^ 2 * z k ^ 2 := by
      intro k; simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ k, z k * v k) = 0 from hzv, hv1]; ring
  rw [hyM, hquad, hnorm] at h1
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) ≤ b ^ 2 * (lamN * ∑ j, z j ^ 2) := by
    have : a ^ 2 * lamN ≤ a ^ 2 * L A st :=
      mul_le_mul_of_nonneg_left (by linarith [eta_nonneg n]) (sq_nonneg _)
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-! ### Facts at a clean state -/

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

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Smooth

open Matrix VecBalPoly VecBalPoly.Dev.Static Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### `max(t,0)^3` is `C²` -/

lemma hasDerivAt_max_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (k + 2)) ((k + 2 : ℕ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by omega)]
    rw [max_eq_right h.le, zero_pow (by omega : k + 1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by omega : k + 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (by omega : k + 2 ≠ 0), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (k + 2)) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · exact Asymptotics.isLittleO_pow_id (by omega)
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq e

lemma deriv_max_pow (k : ℕ) :
    deriv (fun t : ℝ => (max t 0) ^ (k + 2)) = fun x => ((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1) :=
  funext fun x => (hasDerivAt_max_pow k x).deriv

lemma contDiff_one_max_sq : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 0 x).differentiableAt, ?_⟩
  rw [deriv_max_pow 0]
  fun_prop

/-- `t ↦ max(t,0)³` is `C²`. -/
theorem contDiff_max_cube : ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 1 x).differentiableAt, by simp, ?_⟩
  rw [deriv_max_pow 1]
  exact contDiff_const.mul contDiff_one_max_sq

/-! ### Smoothness of the entries of `M` -/

lemma contDiff_apply_n (j : Fin n) : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y j) :=
  contDiff_apply ℝ ℝ j

lemma contDiff_u (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => u A { st with x := y } i σ) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => st.c i + ∑ j ∈ st.T i, A i j * y j) :=
    contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_n j))
  have hG : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.sub ((contDiff_apply_n j).pow 2))
  have := ((((contDiff_const (c := sgn σ)).mul hd).sub (contDiff_const (c := 2 * K ^ 3))).div_const
    (st.r i)).add (hG.div_const (2 * st.r i ^ 2))
  exact this.add (contDiff_const (c := 12 * K))

/-- Every entry of `M` is a smooth function of the coloring. -/
theorem contDiff_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => M A { st with x := y } j k) := by
  have e : (fun y : Fin n → ℝ => M A { st with x := y } j k) = fun y =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        K ^ 2 / (2 * st.r i ^ 4) * Real.exp (u A { st with x := y } i σ / (2 * K))
          * (p A st i j * p A st i k))
      + B A st j k + eta n * (oneV st j * oneV st k) := by
    funext y
    rw [M_apply, Matrix.add_apply, W_apply]
    rfl
  rw [e]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun σ _ => ?_).add contDiff_const).add
    contDiff_const
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_u A st i σ).div_const _))).mul contDiff_const

/-! ### The eigen-system and the inverse function theorem -/

/-- unknowns: coloring, vector, eigenvalue -/
abbrev E (n : ℕ) := (Fin n → ℝ) × ((Fin n → ℝ) × ℝ)

/-- the eigen-system `(y, v, l) ↦ (y, (M_V(y) v − l v ; v off V), ‖v‖²)` -/
noncomputable def sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : E n) : E n :=
  (z.1, fun j => if j ∈ st.V then
      (∑ k, M A { st with x := z.1 } j k * z.2.1 k) - z.2.2 * z.2.1 j else z.2.1 j,
    ∑ k, z.2.1 k ^ 2)

lemma contDiff_sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : ContDiff ℝ ∞ (sys A st) := by
  have hv : ∀ k : Fin n, ContDiff ℝ ∞ (fun z : E n => z.2.1 k) := fun k =>
    (contDiff_apply_n k).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun j => ?_)
    (ContDiff.sum fun k _ => (hv k).pow 2))
  split_ifs
  · refine (ContDiff.sum fun k _ => ?_).sub ((contDiff_snd.comp contDiff_snd).mul (hv j))
    exact ((contDiff_M A st j k).comp contDiff_fst).mul (hv k)
  · exact hv j

lemma sys_fderiv_injective (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (δ : E n) (hδ : fderiv ℝ (sys A st) (st.x, v, L A st) δ = 0) : δ = 0 := by
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  -- first component
  have h1 : δ.1 = 0 := by
    have h := hsys.fst
    have h' : HasFDerivAt (fun z : E n => (sys A st z).1)
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) z0 := hasFDerivAt_fst
    have := congrArg (fun T : E n →L[ℝ] (Fin n → ℝ) => T δ) (h.unique h')
    simp only [ContinuousLinearMap.comp_apply, hδ, map_zero,
      ContinuousLinearMap.coe_fst'] at this
    exact this.symm
  obtain ⟨δy, dv, dl⟩ := δ
  simp only at h1
  subst h1
  -- derivative along the line
  have hline : HasDerivAt (fun t : ℝ => z0 + t • ((0 : Fin n → ℝ), dv, dl))
      ((0 : Fin n → ℝ), dv, dl) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : Fin n → ℝ), dv, dl) : E n)).const_add z0
  have hcomp : HasDerivAt (fun t : ℝ => sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))) 0 0 := by
    have h0 : z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n) = z0 := by simp
    have := (h0.symm ▸ hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0)
      (z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n))).comp_hasDerivAt (0 : ℝ) hline
    rw [hδ] at this
    exact this
  have hcomp2 := hcomp.hasFDerivAt.snd
  have hA : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1) 0 0 := by
    have := hcomp2.fst.hasDerivAt
    simpa using this
  have hN : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.2) 0 0 := by
    have := hcomp2.snd.hasDerivAt
    simpa using this
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : ∀ t : ℝ, st.x + t • (0 : Fin n → ℝ) = st.x := fun t => by simp
  -- norm equation
  have hnorm : ∑ k, v k * dv k = 0 := by
    have h' : HasDerivAt (fun t : ℝ => ∑ k, (v k + t * dv k) ^ 2)
        (∑ k, 2 * (v k * dv k)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (hlin (v k) (dv k)).fun_pow 2
      refine this.congr_deriv ?_
      simp; ring
    have := h'.unique hN
    rw [← Finset.mul_sum] at this
    linarith
  -- off `V`
  have hoff : ∀ j, j ∉ st.V → dv j = 0 := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => v j + t * dv j := by
      funext t
      simp [sys, hj, hz0]
    rw [e] at h
    exact (hlin (v j) (dv j)).unique h
  have hon : ∀ j ∈ st.V, (M A st *ᵥ dv) j - L A st * dv j = dl * v j := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => (∑ k, M A st j k * (v k + t * dv k))
            - (L A st + t * dl) * (v j + t * dv j) := by
      funext t
      simp only [sys, hz0, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hx,
        if_pos hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h
    have h' : HasDerivAt (fun t : ℝ => (∑ k, M A st j k * (v k + t * dv k))
          - (L A st + t * dl) * (v j + t * dv j))
        ((∑ k, M A st j k * dv k) - (dl * v j + L A st * dv j)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ => (hlin (v k) (dv k)).const_mul _).sub ?_
      exact ((hlin (L A st) dl).mul (hlin (v j) (dv j))).congr_deriv (by ring)
    have := h'.unique h
    rw [Pi.zero_apply] at this
    have e2 : (M A st *ᵥ dv) j = ∑ k, M A st j k * dv k := rfl
    rw [e2]; linarith
  have hdvv : dv ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]; exact hnorm
  have hdl : dl = 0 := by
    have h1 : v ⬝ᵥ (M A st *ᵥ dv) = 0 := by
      rw [dot_M_comm, dot_eig_supp A st v dv _ hoff hv, hdvv, mul_zero]
    have h2 : v ⬝ᵥ (M A st *ᵥ dv) = ∑ j, (L A st * (v j * dv j) + dl * v j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · have := hon j hj
        rw [show (M A st *ᵥ dv) j = L A st * dv j + dl * v j by linarith]; ring
      · simp [hs j hj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, hv1] at h2
    linarith
  have heig : ∀ j ∈ st.V, (M A st *ᵥ dv) j = L A st * dv j := fun j hj => by
    have := hon j hj
    rw [hdl, zero_mul] at this
    linarith
  have hg := gap A st hV v hs hv1 hpos hv dv hoff hdvv
  rw [dot_eig_supp A st dv dv _ hoff heig] at hg
  have hsq : dv ⬝ᵥ dv = ∑ j, dv j ^ 2 := by simp only [dotProduct, sq]
  rw [hsq] at hg
  have heta := eta_pos_of st.V hV
  have hZ : 0 ≤ ∑ j, dv j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : ∑ j, dv j ^ 2 = 0 := by
    have : eta n * ∑ j, dv j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
  have hdv : dv = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (dv k))).1 hZ0 j
      (Finset.mem_univ j)
    simpa using this
  rw [hdv, hdl]; rfl

/-- `L` is smooth in the coloring at the state's own coloring (nonempty active set). -/
theorem contDiffAt_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) st.x := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  have hlam : ContDiffAt ℝ ∞ (fun y => (g (ι y)).2.2) st.x := hcomp.snd.snd
  refine hlam.congr_of_eventuallyEq ?_
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  exact (eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig).symm

/-- `L` is a smooth function of the coloring, for every state (`V, Tᵢ, cᵢ, rᵢ` fixed). -/
theorem contDiff_L_all (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : (fun y : Fin n → ℝ => L A { st with x := y }) = fun _ => 0 := by
      funext y; simp [L, h]
    rw [this]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffAt_L A { st with x := y } h

/-- `Φ(y) = max(L(y) − 1, 0)³ − η‖y‖²` is `C²` (every state). -/
theorem contDiff_phiAt (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ 2 (phiAt A st) := by
  have hL : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
    (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := contDiff_max_cube.comp (hL.sub (contDiff_const (c := (1 : ℝ))))
  have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => eta n * ∑ j, y j ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact h1.sub h2

end VecBalPoly.Dev.Smooth
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.C1

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### A smooth top eigenvector -/

/-- Near the state's coloring there is a smooth unit top eigenvector. -/
lemma exists_smooth_eigvec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ vf : (Fin n → ℝ) → (Fin n → ℝ), ContDiffAt ℝ ∞ vf st.x ∧ ∀ᶠ y in 𝓝 st.x,
      (∀ j, j ∉ st.V → vf y j = 0) ∧ ∑ j, vf y j ^ 2 = 1 ∧ (∀ j ∈ st.V, 0 < vf y j) ∧
      (∀ j ∈ st.V, (M A { st with x := y } *ᵥ vf y) j = L A { st with x := y } * vf y j) := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  refine ⟨fun y => (g (ι y)).2.1, hcomp.snd.fst, ?_⟩
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  have hnorm : ∑ j, zz.2.1 j ^ 2 = 1 := congrArg (fun z : E n => z.2.2) hy1
  have hL : zz.2.2 = L A { st with x := y } :=
    eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig
  exact ⟨hsupp, hnorm, hy2, fun j hj => by rw [← hL]; exact heig j hj⟩

/-! ### Norms and forms -/

noncomputable def nrm (a : Fin n → ℝ) : ℝ := Real.sqrt (∑ j, a j ^ 2)

lemma nrm_nonneg (a : Fin n → ℝ) : 0 ≤ nrm a := Real.sqrt_nonneg _

lemma nrm_sq (a : Fin n → ℝ) : nrm a ^ 2 = ∑ j, a j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma dot_self_nrm (a : Fin n → ℝ) : a ⬝ᵥ a = nrm a ^ 2 := by
  rw [nrm_sq]; simp only [dotProduct, sq]

lemma abs_dot_le (a b : Fin n → ℝ) : |a ⬝ᵥ b| ≤ nrm a * nrm b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  rw [mul_pow, nrm_sq, nrm_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- the bilinear form of a coefficient array -/
def form (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : ℝ := ∑ j, ∑ k, a j * X j k * b k

lemma form_eq (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    form X a b = a ⬝ᵥ (Matrix.of X *ᵥ b) := by
  simp only [form, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, mul_assoc]

lemma form_symm (X : Fin n → Fin n → ℝ) (hX : ∀ j k, X j k = X k j) (a b : Fin n → ℝ) :
    form X a b = form X b a := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hX]; ring

lemma hasDerivAt_form {X : ℝ → Fin n → Fin n → ℝ} {a b : ℝ → Fin n → ℝ}
    {X' : Fin n → Fin n → ℝ} {a' b' : Fin n → ℝ} {s : ℝ}
    (hX : ∀ j k, HasDerivAt (fun t => X t j k) (X' j k) s)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (a' j) s)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (b' j) s) :
    HasDerivAt (fun t => form (X t) (a t) (b t))
      (form (X s) a' (b s) + form X' (a s) (b s) + form (X s) (a s) b') s := by
  have h : HasDerivAt (fun t => ∑ j, ∑ k, a t j * X t j k * b t k)
      (∑ j, ∑ k, ((a' j * X s j k + a s j * X' j k) * b s k + a s j * X s j k * b' k)) s :=
    HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ((ha j).mul (hX j k)).mul (hb k)
  refine h.congr_deriv ?_
  unfold form
  simp only [add_mul, Finset.sum_add_distrib]

/-! ### Data along the segment -/

section Line

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : Fin n → ℝ)

/-- the state at parameter `s` of the segment -/
def stL (s : ℝ) : St m n := { st with x := st.x + s • k }

noncomputable def uL (i : Fin m) (σ : Bool) (s : ℝ) : ℝ := u A (stL st k s) i σ

noncomputable def u1 (i : Fin m) (σ : Bool) (s : ℝ) : ℝ :=
  sgn σ * (∑ j ∈ st.T i, A i j * k j) / st.r i
    - (∑ j ∈ st.T i, A i j ^ 2 * (st.x j + s * k j) * k j) / st.r i ^ 2

noncomputable def u2 (i : Fin m) : ℝ := -(∑ j ∈ st.T i, A i j ^ 2 * k j ^ 2) / st.r i ^ 2

lemma hasDerivAt_uL (i : Fin m) (σ : Bool) (s : ℝ) :
    HasDerivAt (uL A st k i σ) (u1 A st k i σ s) s := by
  have hy : ∀ j : Fin n, HasDerivAt (fun t : ℝ => st.x j + t * k j) (k j) s := fun j => by
    simpa using ((hasDerivAt_id s).mul_const (k j)).const_add (st.x j)
  have hd : HasDerivAt (fun t : ℝ => st.c i + ∑ j ∈ st.T i, A i j * (st.x j + t * k j))
      (∑ j ∈ st.T i, A i j * k j) s :=
    (HasDerivAt.fun_sum fun j _ => (hy j).const_mul (A i j)).const_add _
  have hG : HasDerivAt (fun t : ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - (st.x j + t * k j) ^ 2))
      (∑ j ∈ st.T i, A i j ^ 2 * -(2 * (st.x j + s * k j) * k j)) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine ((((hy j).fun_pow 2).const_sub 1).const_mul (A i j ^ 2)).congr_deriv ?_
    push_cast; ring
  have h := ((((hd.const_mul (sgn σ)).sub_const (2 * K ^ 3)).div_const (st.r i)).add
    (hG.div_const (2 * st.r i ^ 2))).add_const (12 * K)
  refine h.congr_deriv ?_
  have : ∑ j ∈ st.T i, A i j ^ 2 * -(2 * (st.x j + s * k j) * k j)
      = -2 * ∑ j ∈ st.T i, A i j ^ 2 * (st.x j + s * k j) * k j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; unfold u1; ring

lemma hasDerivAt_u1 (i : Fin m) (σ : Bool) (s : ℝ) :
    HasDerivAt (u1 A st k i σ) (u2 A st k i) s := by
  have hy : ∀ j : Fin n, HasDerivAt (fun t : ℝ => st.x j + t * k j) (k j) s := fun j => by
    simpa using ((hasDerivAt_id s).mul_const (k j)).const_add (st.x j)
  have h : HasDerivAt (fun t : ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (st.x j + t * k j) * k j)
      (∑ j ∈ st.T i, A i j ^ 2 * k j ^ 2) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (((hy j).const_mul (A i j ^ 2)).mul_const (k j)).congr_deriv (by ring)
  have := (h.div_const (st.r i ^ 2)).const_sub (sgn σ * (∑ j ∈ st.T i, A i j * k j) / st.r i)
  refine this.congr_deriv ?_
  unfold u2; ring

noncomputable def wL (i : Fin m) (σ : Bool) (s : ℝ) : ℝ := w A (stL st k s) i σ

noncomputable def c1 (i : Fin m) (σ : Bool) (s : ℝ) : ℝ := u1 A st k i σ s / 32

noncomputable def c2 (i : Fin m) (σ : Bool) (s : ℝ) : ℝ :=
  c1 A st k i σ s ^ 2 + u2 A st k i / 32

noncomputable def c3 (i : Fin m) (σ : Bool) (s : ℝ) : ℝ :=
  c1 A st k i σ s ^ 3 + 3 * c1 A st k i σ s * (u2 A st k i / 32)

lemma hasDerivAt_wL (i : Fin m) (σ : Bool) (s : ℝ) :
    HasDerivAt (wL A st k i σ) (wL A st k i σ s * c1 A st k i σ s) s := by
  have h := (((hasDerivAt_uL A st k i σ s).div_const (2 * K)).exp).const_mul
    (K ^ 2 / (2 * st.r i ^ 4))
  refine h.congr_deriv ?_
  have hK : (2 * K : ℝ) = 32 := by unfold K; norm_num
  unfold c1 wL w uL stL
  rw [hK]; ring

lemma hasDerivAt_c1 (i : Fin m) (σ : Bool) (s : ℝ) :
    HasDerivAt (c1 A st k i σ) (u2 A st k i / 32) s :=
  (hasDerivAt_u1 A st k i σ s).div_const 32

/-- weighted Gram array with extra coefficients -/
noncomputable def Sg (c : Fin m → Bool → ℝ → ℝ) (s : ℝ) (j l : Fin n) : ℝ :=
  ∑ i ∈ med A st, ∑ σ : Bool, wL A st k i σ s * c i σ s * (p A st i j * p A st i l)

lemma Sg_symm (c : Fin m → Bool → ℝ → ℝ) (s : ℝ) (j l : Fin n) :
    Sg A st k c s j l = Sg A st k c s l j :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

lemma hasDerivAt_Sg (c c' : Fin m → Bool → ℝ → ℝ) (s : ℝ)
    (h : ∀ i σ, HasDerivAt (fun t => wL A st k i σ t * c i σ t) (wL A st k i σ s * c' i σ s) s)
    (j l : Fin n) : HasDerivAt (fun t => Sg A st k c t j l) (Sg A st k c' s j l) s :=
  HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun σ _ => (h i σ).mul_const _

noncomputable def M0 (s : ℝ) (j l : Fin n) : ℝ := M A (stL st k s) j l

lemma M0_eq (s : ℝ) (j l : Fin n) :
    M0 A st k s j l = Sg A st k (fun _ _ _ => 1) s j l
      + (B A st j l + eta n * (oneV st j * oneV st l)) := by
  unfold M0 Sg
  rw [M_apply, Matrix.add_apply, W_apply]
  simp only [mul_one]
  rw [add_assoc]
  rfl

lemma hasDerivAt_M0 (s : ℝ) (j l : Fin n) :
    HasDerivAt (fun t => M0 A st k t j l) (Sg A st k (c1 A st k) s j l) s := by
  simp only [M0_eq]
  refine (hasDerivAt_Sg A st k _ (c1 A st k) s (fun i σ => ?_) j l).add_const _
  simpa using hasDerivAt_wL A st k i σ s

lemma hasDerivAt_S1 (s : ℝ) (j l : Fin n) :
    HasDerivAt (fun t => Sg A st k (c1 A st k) t j l) (Sg A st k (c2 A st k) s j l) s := by
  refine hasDerivAt_Sg A st k _ _ s (fun i σ => ?_) j l
  refine ((hasDerivAt_wL A st k i σ s).mul (hasDerivAt_c1 A st k i σ s)).congr_deriv ?_
  unfold c2; ring

lemma hasDerivAt_S2 (s : ℝ) (j l : Fin n) :
    HasDerivAt (fun t => Sg A st k (c2 A st k) t j l) (Sg A st k (c3 A st k) s j l) s := by
  refine hasDerivAt_Sg A st k _ _ s (fun i σ => ?_) j l
  have hc2 := ((hasDerivAt_c1 A st k i σ s).fun_pow 2).add_const (u2 A st k i / 32)
  refine ((hasDerivAt_wL A st k i σ s).mul hc2).congr_deriv ?_
  unfold c3; push_cast; ring

lemma form_Sg (c : Fin m → Bool → ℝ → ℝ) (s : ℝ) (a b : Fin n → ℝ) :
    form (Sg A st k c s) a b = ∑ x ∈ med A st ×ˢ (Finset.univ : Finset Bool),
      wL A st k x.1 x.2 s * c x.1 x.2 s * ((p A st x.1 ⬝ᵥ a) * (p A st x.1 ⬝ᵥ b)) := by
  rw [Finset.sum_product]
  have e : Matrix.of (Sg A st k c s) = ∑ i ∈ med A st, ∑ σ : Bool,
      (wL A st k i σ s * c i σ s) • vecMulVec (p A st i) (p A st i) := by
    ext j l
    simp only [Matrix.of_apply, Sg, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
  have hv : ∀ q : Fin n → ℝ, a ⬝ᵥ (vecMulVec q q *ᵥ b) = (q ⬝ᵥ a) * (q ⬝ᵥ b) := by
    intro q
    have : vecMulVec q q *ᵥ b = (q ⬝ᵥ b) • q := by
      funext j
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm a q, mul_comm]
  rw [form_eq, e]
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, hv]

/-! ### Bounds on the segment -/

variable (hcl : IsClean A st) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
  (hk : ∑ j, k j ^ 2 ≤ ε ^ 2) (hcube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, |st.x j + s * k j| ≤ 1)

include hcl in
lemma med_facts (i : Fin m) (hi : i ∈ med A st) :
    0 < st.r i ^ 2 ∧ q A st i ≤ st.r i ^ 2 ∧ ∀ j ∈ st.T i, (A i j / st.r i) ^ 2 ≤ 1 / 16 := by
  obtain ⟨_, _, _, hspread, hscale, _⟩ := hcl
  have hmed := (mem_med A st i).1 hi
  obtain ⟨hq1, _, _⟩ := hscale i hmed
  have hr2 : 0 < st.r i ^ 2 := lt_of_lt_of_le hmed.1 hq1
  refine ⟨hr2, hq1, fun j hj => ?_⟩
  have h1 := hspread i j hj
  have hK : (K : ℝ) = 16 := rfl
  rw [hK] at h1
  rw [div_pow, div_le_iff₀ hr2]
  linarith

include hcl hk in
lemma abs_u2_le (i : Fin m) (hi : i ∈ med A st) : |u2 A st k i| ≤ ε ^ 2 / 16 := by
  obtain ⟨hr2, _, ht⟩ := med_facts A st hcl i hi
  have e : u2 A st k i = -(∑ j ∈ st.T i, (A i j / st.r i) ^ 2 * k j ^ 2) := by
    unfold u2
    rw [neg_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc ∑ j ∈ st.T i, (A i j / st.r i) ^ 2 * k j ^ 2
      ≤ ∑ j ∈ st.T i, 1 / 16 * k j ^ 2 :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (ht j hj) (sq_nonneg _)
    _ ≤ ∑ j, 1 / 16 * k j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => mul_nonneg (by norm_num) (sq_nonneg _)
    _ ≤ ε ^ 2 / 16 := by rw [← Finset.mul_sum]; linarith

include hcl hε0 hk hcube in
lemma abs_u1_le (i : Fin m) (σ : Bool) (hi : i ∈ med A st) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |u1 A st k i σ s| ≤ 2 * ε := by
  obtain ⟨hr2, hq, ht⟩ := med_facts A st hcl i hi
  have hr : st.r i ≠ 0 := fun h => by simp [h] at hr2
  set f : Fin n → ℝ := fun j => A i j / st.r i * (sgn σ - A i j / st.r i * (st.x j + s * k j))
    with hf
  have e : u1 A st k i σ s = ∑ j ∈ st.T i, f j * k j := by
    unfold u1
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring
  have hfj : ∀ j ∈ st.T i, f j ^ 2 ≤ (A i j / st.r i) ^ 2 * 2 := by
    intro j hj
    have h1 := ht j hj
    have hy := hcube s hs j
    set a := A i j / st.r i with ha
    have h2 : |a| ≤ 1 / 4 := abs_le_of_sq_le_sq (le_trans h1 (by norm_num)) (by norm_num)
    have h3 : |a * (st.x j + s * k j)| ≤ 1 / 4 := by
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) hy) h2
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have h6 : (sgn σ - a * (st.x j + s * k j)) ^ 2 ≤ 2 := by
      cases σ <;> simp only [sgn] <;> nlinarith
    show (a * (sgn σ - a * (st.x j + s * k j))) ^ 2 ≤ a ^ 2 * 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  have hsumf : ∑ j ∈ st.T i, f j ^ 2 ≤ 2 := by
    refine le_trans (Finset.sum_le_sum hfj) ?_
    have : ∑ j ∈ st.T i, (A i j / st.r i) ^ 2 * 2 = q A st i / st.r i ^ 2 * 2 := by
      unfold q
      rw [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [div_pow]
    rw [this]
    have : q A st i / st.r i ^ 2 ≤ 1 := (div_le_one hr2).2 hq
    linarith
  have hsumk : ∑ j ∈ st.T i, k j ^ 2 ≤ ε ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _) hk
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  rw [e]
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  refine le_trans (mul_le_mul hsumf hsumk (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by norm_num)) ?_
  nlinarith [sq_nonneg ε]

include hcl hε0 hk hcube in
lemma abs_c_le (i : Fin m) (σ : Bool) (hi : i ∈ med A st) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |c1 A st k i σ s| ≤ ε ∧ |c2 A st k i σ s| ≤ ε ^ 2 ∧ |c3 A st k i σ s| ≤ ε ^ 3 := by
  have h1 := abs_u1_le A st k hcl ε hε0 hk hcube i σ hi s hs
  have h2 := abs_u2_le A st k hcl ε hk i hi
  have hc1 : |c1 A st k i σ s| ≤ ε / 16 := by
    unfold c1; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  have hd : |u2 A st k i / 32| ≤ ε ^ 2 / 512 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith
  have hsq : |c1 A st k i σ s| ^ 2 ≤ (ε / 16) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc1 2
  have hcu : |c1 A st k i σ s| ^ 3 ≤ (ε / 16) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hc1 3
  have he3 : 0 ≤ ε ^ 3 := pow_nonneg hε0 3
  refine ⟨by linarith, ?_, ?_⟩
  · unfold c2
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_pow]
    nlinarith [sq_nonneg ε]
  · unfold c3
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : 3 * |c1 A st k i σ s| * |u2 A st k i / 32| ≤ 3 * (ε / 16) * (ε ^ 2 / 512) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by norm_num)) hd (abs_nonneg _) (by positivity)
    nlinarith

lemma wL_nonneg (i : Fin m) (σ : Bool) (s : ℝ) : 0 ≤ wL A st k i σ s := w_nonneg ..

include hcl hε0 hε hk hcube in
lemma wL_le (i : Fin m) (σ : Bool) (hi : i ∈ med A st) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    wL A st k i σ s ≤ 2 * wL A st k i σ 0 := by
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := uL A st k i σ) (f' := u1 A st k i σ) (C := 2 * ε)
    (fun t _ => (hasDerivAt_uL A st k i σ t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact abs_u1_le A st k hcl ε hε0 hk hcube i σ hi t ht)
    (Set.left_mem_Icc.2 zero_le_one) hs
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at hmv
  have hd : uL A st k i σ s - uL A st k i σ 0 ≤ 1 / 2 := by
    refine le_trans (le_abs_self _) (le_trans hmv ?_)
    have : 2 * ε * s ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left hs.2 (by linarith)
    linarith
  have hexp : Real.exp (uL A st k i σ s / (2 * K)) ≤
      2 * Real.exp (uL A st k i σ 0 / (2 * K)) := by
    have hK : (2 * K : ℝ) = 32 := by unfold K; norm_num
    rw [hK]
    have h1 : Real.exp (uL A st k i σ s / 32) ≤
        Real.exp (1 / 64) * Real.exp (uL A st k i σ 0 / 32) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have := Real.abs_exp_sub_one_le (x := 1 / 64) (by rw [abs_of_pos] <;> norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)] at this
    have := le_abs_self (Real.exp (1 / 64) - 1)
    linarith
  have hC : 0 ≤ K ^ 2 / (2 * st.r i ^ 4) := by
    have : 0 ≤ st.r i ^ 4 := by positivity
    unfold K; positivity
  have := mul_le_mul_of_nonneg_left hexp hC
  have e : ∀ t, wL A st k i σ t = K ^ 2 / (2 * st.r i ^ 4) * Real.exp (uL A st k i σ t / (2 * K)) :=
    fun t => rfl
  rw [e, e]
  linarith

lemma stL_zero : stL st k 0 = st := by
  unfold stL
  simp

include hcl hε0 hε hk hcube in
/-- `aᵀW(s)a ≤ 4‖a‖²` along the segment. -/
lemma W_le (hL : L A st ≤ 2) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin n → ℝ)
    (ha : ∀ j, j ∉ st.V → a j = 0) :
    ∑ x ∈ med A st ×ˢ (Finset.univ : Finset Bool),
      wL A st k x.1 x.2 s * (p A st x.1 ⬝ᵥ a) ^ 2 ≤ 4 * nrm a ^ 2 ∧
    a ⬝ᵥ (M A (stL st k s) *ᵥ a) ≤ 4 * nrm a ^ 2 := by
  have hW : ∀ t : ℝ, a ⬝ᵥ (W A (stL st k t) *ᵥ a) = ∑ x ∈ med A st ×ˢ (Finset.univ : Finset Bool),
      wL A st k x.1 x.2 t * (p A st x.1 ⬝ᵥ a) ^ 2 := by
    intro t
    rw [quad_W, Finset.sum_product]
    rfl
  have h2 : a ⬝ᵥ (W A (stL st k s) *ᵥ a) ≤ 2 * (a ⬝ᵥ (W A st *ᵥ a)) := by
    have h0 := hW 0
    rw [stL_zero] at h0
    rw [hW, h0, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have := wL_le A st k hcl ε hε0 hε hk hcube x.1 x.2 (Finset.mem_product.1 hx).1 s hs
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (p A st x.1 ⬝ᵥ a))
    linarith
  have h3 : a ⬝ᵥ (M A st *ᵥ a) ≤ 2 * nrm a ^ 2 := by
    rw [nrm_sq]
    exact le_trans (quad_le_L A st a ha)
      (mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdec : ∀ s' : St m n, a ⬝ᵥ (M A s' *ᵥ a) = a ⬝ᵥ (W A s' *ᵥ a) + a ⬝ᵥ (B A s' *ᵥ a)
      + eta n * (oneV s' ⬝ᵥ a) ^ 2 := by
    intro s'
    rw [quad_M, add_mulVec, dotProduct_add]
  have hB : B A (stL st k s) = B A st := rfl
  have hone : oneV (stL st k s) = oneV st := rfl
  have h4 := hdec st
  have h5 := hdec (stL st k s)
  rw [hB, hone] at h5
  have hBn := quad_B_nonneg A st a
  have hEn := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ a))
  have hWn := quad_W_nonneg A st a
  refine ⟨?_, by linarith⟩
  rw [← hW]; linarith

include hcl hε0 hε hk hcube in
lemma abs_form_Sg_le (hL : L A st ≤ 2) (c : Fin m → Bool → ℝ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (s : ℝ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i σ, i ∈ med A st → |c i σ s| ≤ δ)
    (a b : Fin n → ℝ) (ha : ∀ j, j ∉ st.V → a j = 0) (hb : ∀ j, j ∉ st.V → b j = 0) :
    |form (Sg A st k c s) a b| ≤ 4 * δ * (nrm a * nrm b) := by
  rw [form_Sg]
  set I := med A st ×ˢ (Finset.univ : Finset Bool) with hI
  set P : Fin m × Bool → ℝ := fun x => Real.sqrt (wL A st k x.1 x.2 s) * |p A st x.1 ⬝ᵥ a| with hP
  set Q : Fin m × Bool → ℝ := fun x => Real.sqrt (wL A st k x.1 x.2 s) * |p A st x.1 ⬝ᵥ b| with hQ
  have hPQ : ∑ x ∈ I, P x * Q x ≤ 4 * (nrm a * nrm b) := by
    have hsq : ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        ∑ x ∈ I, (Real.sqrt (wL A st k x.1 x.2 s) * |p A st x.1 ⬝ᵥ z|) ^ 2 ≤ 4 * nrm z ^ 2 := by
      intro z hz
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        (W_le A st k hcl ε hε0 hε hk hcube hL s hs z hz).1
      rw [mul_pow, Real.sq_sqrt (wL_nonneg ..), sq_abs]
    have hn := mul_nonneg (nrm_nonneg a) (nrm_nonneg b)
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by linarith))
    refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_
    refine le_trans (mul_le_mul (hsq a ha) (hsq b hb) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg _))) (le_of_eq (by ring))
  have : |∑ x ∈ I, wL A st k x.1 x.2 s * c x.1 x.2 s * ((p A st x.1 ⬝ᵥ a) * (p A st x.1 ⬝ᵥ b))|
      ≤ ∑ x ∈ I, δ * (P x * Q x) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x hx => ?_)
    have hw := wL_nonneg A st k x.1 x.2 s
    have e : δ * (P x * Q x) = wL A st k x.1 x.2 s * δ *
        (|p A st x.1 ⬝ᵥ a| * |p A st x.1 ⬝ᵥ b|) := by
      have := Real.mul_self_sqrt hw
      simp only [hP, hQ]
      linear_combination δ * |p A st x.1 ⬝ᵥ a| * |p A st x.1 ⬝ᵥ b| * this
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hw)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact hc _ _ (Finset.mem_product.1 hx).1
  refine le_trans this ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left hPQ hδ
  linarith

end Line

/-! ### Derivative bounds for the top eigenvalue -/

/-- The eigenvalue perturbation estimates, abstractly. -/
lemma eig_bounds (V : Finset (Fin n)) (η κ ε : ℝ) (hη : 0 < η) (hκ : η⁻¹ = κ) (hε : 0 ≤ ε)
    (X0 X1 X2 X3 : Fin n → Fin n → ℝ)
    (h1s : ∀ j l, X1 j l = X1 l j)
    (h2s : ∀ j l, X2 j l = X2 l j)
    (v v1 v2 : Fin n → ℝ) (lam l1 l2 l3 : ℝ)
    (hv : ∀ j, j ∉ V → v j = 0) (hv1s : ∀ j, j ∉ V → v1 j = 0) (hv2s : ∀ j, j ∉ V → v2 j = 0)
    (hn : ∑ j, v j ^ 2 = 1) (hn1 : v ⬝ᵥ v1 = 0) (hn2 : v1 ⬝ᵥ v1 + v ⬝ᵥ v2 = 0)
    (he0 : ∀ j ∈ V, ∑ l, X0 j l * v l = lam * v j)
    (he1 : ∀ j ∈ V, ∑ l, (X1 j l * v l + X0 j l * v1 l) = l1 * v j + lam * v1 j)
    (he2 : ∀ j ∈ V, ∑ l, (X2 j l * v l + 2 * (X1 j l * v1 l) + X0 j l * v2 l)
      = l2 * v j + 2 * l1 * v1 j + lam * v2 j)
    (hgap : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ v = 0 →
      form X0 z z ≤ (lam - η) * ∑ j, z j ^ 2)
    (hb1 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ V → a j = 0) → (∀ j, j ∉ V → b j = 0) →
      |form X1 a b| ≤ 4 * ε * (nrm a * nrm b))
    (hb2 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ V → a j = 0) → (∀ j, j ∉ V → b j = 0) →
      |form X2 a b| ≤ 4 * ε ^ 2 * (nrm a * nrm b))
    (hb3 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ V → a j = 0) → (∀ j, j ∉ V → b j = 0) →
      |form X3 a b| ≤ 4 * ε ^ 3 * (nrm a * nrm b))
    (hl1 : l1 = form X1 v v)
    (hl2 : l2 = form X1 v1 v + form X2 v v + form X1 v v1)
    (hl3 : l3 = (form X1 v2 v + form X2 v1 v + form X1 v1 v1)
      + (form X2 v1 v + form X3 v v + form X2 v v1)
      + (form X1 v1 v1 + form X2 v v1 + form X1 v v2)) :
    |l1| ≤ 4 * ε ∧ |l2| ≤ (4 + 32 * κ) * ε ^ 2 ∧
      |l3| ≤ (4 + 96 * κ + 768 * κ ^ 2) * ε ^ 3 := by
  have hκ0 : 0 ≤ κ := by rw [← hκ]; exact (inv_pos.2 hη).le
  have hκη : κ * η = 1 := by rw [← hκ]; exact inv_mul_cancel₀ hη.ne'
  have hnv : nrm v = 1 := by unfold nrm; rw [hn, Real.sqrt_one]
  have cancel : ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → η * x ^ 2 ≤ c * x → x ≤ κ * c := by
    intro x c hx hc h
    rcases hx.eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hκ0 hc
    · have h1 : η * x ≤ c := le_of_mul_le_mul_right (by linarith) hpos
      have := mul_le_mul_of_nonneg_left h1 hκ0
      rwa [← mul_assoc, hκη, one_mul] at this
  -- pairing a vector supported on `V` with the identities
  have pair : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → ∀ f g : Fin n → ℝ,
      (∀ j ∈ V, f j = g j) → z ⬝ᵥ f = z ⬝ᵥ g := by
    intro z hz f g h
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ V
    · rw [h j hj]
    · simp [hz j hj]
  have hform : ∀ (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ),
      a ⬝ᵥ (fun j => ∑ l, X j l * b l) = form X a b := by
    intro X a b
    unfold form dotProduct
    simp only [Finset.mul_sum, mul_assoc]
  -- identity (0) paired
  have p0 : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → form X0 z v = lam * (z ⬝ᵥ v) := by
    intro z hz
    rw [← hform, pair z hz (fun j => ∑ l, X0 j l * v l) (lam • v) he0, dotProduct_smul,
      smul_eq_mul]
  have p1 : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) →
      form X1 z v + form X0 z v1 = l1 * (z ⬝ᵥ v) + lam * (z ⬝ᵥ v1) := by
    intro z hz
    have := pair z hz (fun j => ∑ l, (X1 j l * v l + X0 j l * v1 l)) (l1 • v + lam • v1) he1
    have e : (fun j => ∑ l, (X1 j l * v l + X0 j l * v1 l))
        = (fun j => ∑ l, X1 j l * v l) + fun j => ∑ l, X0 j l * v1 l := by
      funext j; rw [Pi.add_apply, Finset.sum_add_distrib]
    rw [e, dotProduct_add, hform, hform, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at this
    exact this
  have p2 : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) →
      form X2 z v + 2 * form X1 z v1 + form X0 z v2
        = l2 * (z ⬝ᵥ v) + 2 * l1 * (z ⬝ᵥ v1) + lam * (z ⬝ᵥ v2) := by
    intro z hz
    have := pair z hz (fun j => ∑ l, (X2 j l * v l + 2 * (X1 j l * v1 l) + X0 j l * v2 l))
      (l2 • v + (2 * l1) • v1 + lam • v2) he2
    have e : (fun j => ∑ l, (X2 j l * v l + 2 * (X1 j l * v1 l) + X0 j l * v2 l))
        = (fun j => ∑ l, X2 j l * v l) + (2 : ℝ) • (fun j => ∑ l, X1 j l * v1 l)
          + fun j => ∑ l, X0 j l * v2 l := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e] at this
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hform] at this
    exact this
  have hb1' : |l1| ≤ 4 * ε := by
    have := hb1 v v hv hv
    rwa [hnv, mul_one, mul_one, ← hl1] at this
  -- first derivative of the eigenvector
  have hN1 : nrm v1 ≤ κ * (4 * ε) := by
    refine cancel _ _ (nrm_nonneg _) (by linarith) ?_
    have hg := hgap v1 hv1s (by rw [dotProduct_comm]; exact hn1)
    rw [← nrm_sq] at hg
    have h := p1 v1 hv1s
    rw [dotProduct_comm v1 v, hn1, mul_zero, zero_add, dot_self_nrm] at h
    have h2 := (le_abs_self _).trans (hb1 v1 v hv1s hv)
    rw [hnv, mul_one] at h2
    linarith
  have hN1' : nrm v1 ≤ 4 * κ * ε := le_trans hN1 (le_of_eq (by ring))
  have hb2' : |l2| ≤ (4 + 32 * κ) * ε ^ 2 := by
    have e : l2 = form X2 v v + 2 * form X1 v1 v := by
      rw [hl2, form_symm X1 h1s v v1]; ring
    have a1 := hb2 v v hv hv
    have a2 := hb1 v1 v hv1s hv
    rw [hnv] at a1 a2
    rw [mul_one, mul_one] at a1
    rw [mul_one] at a2
    have a3 : |form X1 v1 v| ≤ 4 * ε * (4 * κ * ε) :=
      a2.trans (mul_le_mul_of_nonneg_left hN1' (by linarith))
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- second derivative of the eigenvector
  set a : ℝ := v ⬝ᵥ v2 with ha
  set z : Fin n → ℝ := v2 - a • v with hz
  have hzs : ∀ j, j ∉ V → z j = 0 := fun j hj => by simp [hz, hv j hj, hv2s j hj]
  have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_nrm, hnv, one_pow]
  have hzv : z ⬝ᵥ v = 0 := by
    rw [hz, sub_dotProduct, smul_dotProduct, hvv, dotProduct_comm v2 v, ← ha, smul_eq_mul]; ring
  have hv2dec : v2 = z + a • v := by rw [hz]; abel
  have hzz : z ⬝ᵥ v2 = nrm z ^ 2 := by
    conv_lhs => rw [hv2dec]
    rw [dotProduct_add, dotProduct_smul, hzv, smul_zero, add_zero, dot_self_nrm]
  have habs_a : |a| = nrm v1 ^ 2 := by
    have e : a = -(nrm v1 ^ 2) := by rw [← dot_self_nrm]; linarith
    rw [e, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hNz : nrm z ≤ κ * (4 * ε ^ 2 + 16 * ε * nrm v1) := by
    refine cancel _ _ (nrm_nonneg _)
      (add_nonneg (by positivity) (mul_nonneg (by linarith) (nrm_nonneg _))) ?_
    have hg := hgap z hzs hzv
    rw [← nrm_sq] at hg
    have h := p2 z hzs
    rw [hzv, mul_zero, zero_add, hzz] at h
    have e0 : form X0 z v2 = form X0 z z + a * form X0 z v := by
      conv_lhs => rw [hv2dec]
      rw [form_eq, form_eq, form_eq, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [e0, p0 z hzs, hzv, mul_zero, mul_zero, add_zero] at h
    have t1 := (le_abs_self _).trans (hb2 z v hzs hv)
    rw [hnv, mul_one] at t1
    have t2 := (le_abs_self _).trans (hb1 z v1 hzs hv1s)
    have t3 : |2 * l1 * (z ⬝ᵥ v1)| ≤ 2 * (4 * ε) * (nrm z * nrm v1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb1' (by norm_num)) (abs_dot_le _ _)
        (abs_nonneg _) (by linarith)
    have t4 := neg_abs_le (2 * l1 * (z ⬝ᵥ v1))
    linarith
  have hN2 : nrm v2 ≤ (4 * κ + 80 * κ ^ 2) * ε ^ 2 := by
    have h1 : nrm v2 ≤ nrm z + |a| := by
      have e : nrm v2 ^ 2 = nrm z ^ 2 + a ^ 2 := by
        rw [← dot_self_nrm]
        conv_lhs => rw [hv2dec]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, hzv, dotProduct_comm v z, hzv, hvv, dot_self_nrm]
        simp only [smul_eq_mul]; ring
      have : nrm v2 ^ 2 ≤ (nrm z + |a|) ^ 2 := by
        have := mul_nonneg (nrm_nonneg z) (abs_nonneg a)
        rw [e, add_sq, sq_abs]; linarith
      exact (le_abs_self _).trans
        (abs_le_of_sq_le_sq this (add_nonneg (nrm_nonneg _) (abs_nonneg _)))
    have h2 : |a| ≤ (4 * κ * ε) ^ 2 := by
      rw [habs_a]; exact pow_le_pow_left₀ (nrm_nonneg _) hN1' 2
    have h3 : nrm z ≤ κ * (4 * ε ^ 2 + 16 * ε * (4 * κ * ε)) := by
      refine hNz.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
      have := mul_le_mul_of_nonneg_left hN1' (show (0 : ℝ) ≤ 16 * ε by linarith)
      linarith
    nlinarith
  refine ⟨hb1', hb2', ?_⟩
  have e : l3 = form X3 v v + 4 * form X2 v1 v + 2 * form X1 v2 v + 2 * form X1 v1 v1 := by
    rw [hl3, form_symm X1 h1s v v2, form_symm X2 h2s v v1]; ring
  have a1 := hb3 v v hv hv
  rw [hnv, mul_one, mul_one] at a1
  have a2 := hb2 v1 v hv1s hv
  rw [hnv, mul_one] at a2
  have a2' : |form X2 v1 v| ≤ 4 * ε ^ 2 * (4 * κ * ε) :=
    a2.trans (mul_le_mul_of_nonneg_left hN1' (by positivity))
  have a3 := hb1 v2 v hv2s hv
  rw [hnv, mul_one] at a3
  have a3' : |form X1 v2 v| ≤ 4 * ε * ((4 * κ + 80 * κ ^ 2) * ε ^ 2) :=
    a3.trans (mul_le_mul_of_nonneg_left hN2 (by linarith))
  have a4 := hb1 v1 v1 hv1s hv1s
  have a4' : |form X1 v1 v1| ≤ 4 * ε * ((4 * κ * ε) * (4 * κ * ε)) :=
    a4.trans (mul_le_mul_of_nonneg_left (mul_le_mul hN1' hN1' (nrm_nonneg _)
      (le_trans (nrm_nonneg _) hN1')) (by linarith))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  rw [abs_mul 4, abs_mul 2, abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

section Main

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : Fin n → ℝ)

noncomputable def lam (s : ℝ) : ℝ := L A (stL st k s)

lemma contDiff_lam : ContDiff ℝ ∞ (lam A st k) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => st.x + s • k) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (contDiff_L_all A st).comp h

lemma hasDerivAt_deriv_of_smooth {f : ℝ → ℝ} {s : ℝ} (h : ContDiffAt ℝ ∞ f s) :
    (∀ᶠ t in 𝓝 s, HasDerivAt f (deriv f t) t) ∧
    (∀ᶠ t in 𝓝 s, HasDerivAt (deriv f) (deriv (deriv f) t) t) := by
  have h3 : ContDiffAt ℝ 3 f s := h.of_le (WithTop.coe_le_coe.2 le_top)
  have h' := h3.eventually (by simp)
  constructor
  · filter_upwards [h'] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  · filter_upwards [h'] with t ht
    have : ContDiffAt ℝ 2 (deriv f) t := by
      have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) t := ht.fderiv_right (by norm_num)
      exact h1.clm_apply contDiffAt_const
    exact (this.differentiableAt (by norm_num)).hasDerivAt

lemma smooth_deriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 h).2

/-- derivative bounds for `λ(s) = L(x + sk)` on the segment -/
lemma lam_bounds (hcl : IsClean A st) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hk : ∑ j, k j ^ 2 ≤ ε ^ 2) (hks : ∀ j, j ∉ st.V → k j = 0)
    (hcube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, |st.x j + s * k j| ≤ 1)
    (hL : L A st ≤ 2) (hV : st.V.Nonempty) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv (lam A st k) s| ≤ 4 * ε ∧
    |deriv (deriv (lam A st k)) s| ≤ (4 + 32 * (K * n)) * ε ^ 2 ∧
    |deriv (deriv (deriv (lam A st k))) s| ≤
      (4 + 96 * (K * n) + 768 * (K * n) ^ 2) * ε ^ 3 := by
  obtain ⟨vf, hvf, hev⟩ := exists_smooth_eigvec A (stL st k s) hV
  have hline : ContDiff ℝ ∞ (fun t : ℝ => st.x + t • k) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  set V : ℝ → Fin n → ℝ := fun t => vf (st.x + t • k) with hVdef
  have hVs : ∀ j, ContDiffAt ℝ ∞ (fun t => V t j) s := by
    intro j
    have h1 : ContDiffAt ℝ ∞ vf (st.x + s • k) := hvf
    have h2 : ContDiffAt ℝ ∞ (fun t => vf (st.x + t • k)) s :=
      h1.comp s hline.contDiffAt
    exact (contDiff_apply_n j).contDiffAt.comp s h2
  have hid : ∀ᶠ t in 𝓝 s, (∀ j, j ∉ st.V → V t j = 0) ∧ ∑ j, V t j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < V t j) ∧ (∀ j ∈ st.V, ∑ l, M0 A st k t j l * V t l = lam A st k t * V t j) :=
    (hline.continuous.tendsto s).eventually hev
  set V1 : ℝ → Fin n → ℝ := fun t j => deriv (fun t => V t j) t with hV1
  set V2 : ℝ → Fin n → ℝ := fun t j => deriv (deriv (fun t => V t j)) t with hV2
  have hd1 : ∀ᶠ t in 𝓝 s, ∀ j, HasDerivAt (fun t => V t j) (V1 t j) t := by
    rw [eventually_all]
    exact fun j => (hasDerivAt_deriv_of_smooth (hVs j)).1
  have hd2 : ∀ᶠ t in 𝓝 s, ∀ j, HasDerivAt (fun t => V1 t j) (V2 t j) t := by
    rw [eventually_all]
    exact fun j => (hasDerivAt_deriv_of_smooth (hVs j)).2
  set l1 := deriv (lam A st k) with hl1def
  set l2 := deriv l1 with hl2def
  have hl0 : ∀ t, HasDerivAt (lam A st k) (l1 t) t := fun t =>
    ((contDiff_lam A st k).differentiable (by simp) t).hasDerivAt
  have hl1 : ∀ t, HasDerivAt l1 (l2 t) t := fun t =>
    ((smooth_deriv (contDiff_lam A st k)).differentiable (by simp) t).hasDerivAt
  have hl2 : ∀ t, HasDerivAt l2 (deriv l2 t) t := fun t =>
    ((smooth_deriv (smooth_deriv (contDiff_lam A st k))).differentiable (by simp) t).hasDerivAt
  set X1 : ℝ → Fin n → Fin n → ℝ := Sg A st k (c1 A st k) with hX1
  set X2 : ℝ → Fin n → Fin n → ℝ := Sg A st k (c2 A st k) with hX2
  set X3 : ℝ → Fin n → Fin n → ℝ := Sg A st k (c3 A st k) with hX3
  have d0 : ∀ t j l, HasDerivAt (fun t => M0 A st k t j l) (X1 t j l) t :=
    fun t j l => hasDerivAt_M0 A st k t j l
  have d1 : ∀ t j l, HasDerivAt (fun t => X1 t j l) (X2 t j l) t :=
    fun t j l => hasDerivAt_S1 A st k t j l
  have d2 : ∀ t j l, HasDerivAt (fun t => X2 t j l) (X3 t j l) t :=
    fun t j l => hasDerivAt_S2 A st k t j l
  have h0s : ∀ t j l, M0 A st k t j l = M0 A st k t l j := fun t j l => M_symm _ _ _ _
  have h1s : ∀ t j l, X1 t j l = X1 t l j := fun t => Sg_symm A st k _ t
  have h2s : ∀ t j l, X2 t j l = X2 t l j := fun t => Sg_symm A st k _ t
  -- identity (1)
  have e1 : ∀ᶠ t in 𝓝 s, ∀ j ∈ st.V, ∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l)
      = l1 t * V t j + lam A st k t * V1 t j := by
    filter_upwards [hid.eventually_nhds, hd1] with t ht h1 j hj
    have hL' : HasDerivAt (fun t => ∑ l, M0 A st k t j l * V t l)
        (∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l)) t :=
      HasDerivAt.fun_sum fun l _ => (d0 t j l).mul (h1 l)
    have hR := (hl0 t).mul (h1 j)
    have heq : (fun t => ∑ l, M0 A st k t j l * V t l) =ᶠ[𝓝 t] fun t => lam A st k t * V t j := by
      filter_upwards [ht] with t' ht' using ht'.2.2.2 j hj
    exact hL'.unique (hR.congr_of_eventuallyEq heq)
  have e2 : ∀ᶠ t in 𝓝 s, ∀ j ∈ st.V,
      ∑ l, (X2 t j l * V t l + 2 * (X1 t j l * V1 t l) + M0 A st k t j l * V2 t l)
        = l2 t * V t j + 2 * l1 t * V1 t j + lam A st k t * V2 t j := by
    filter_upwards [e1.eventually_nhds, hd1, hd2] with t ht h1 h2 j hj
    have hL' : HasDerivAt (fun t => ∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l))
        (∑ l, (X2 t j l * V t l + X1 t j l * V1 t l
          + (X1 t j l * V1 t l + M0 A st k t j l * V2 t l))) t :=
      HasDerivAt.fun_sum fun l _ => ((d1 t j l).mul (h1 l)).add ((d0 t j l).mul (h2 l))
    have hR := ((hl1 t).mul (h1 j)).add ((hl0 t).mul (h2 j))
    have heq : (fun t => ∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l))
        =ᶠ[𝓝 t] fun t => l1 t * V t j + lam A st k t * V1 t j := by
      filter_upwards [ht] with t' ht' using ht' j hj
    have := hL'.unique (hR.congr_of_eventuallyEq heq)
    have e : ∑ l, (X2 t j l * V t l + 2 * (X1 t j l * V1 t l) + M0 A st k t j l * V2 t l)
        = ∑ l, (X2 t j l * V t l + X1 t j l * V1 t l
          + (X1 t j l * V1 t l + M0 A st k t j l * V2 t l)) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [e, this]; ring
  -- normalisation
  have n1 : ∀ᶠ t in 𝓝 s, V t ⬝ᵥ V1 t = 0 := by
    filter_upwards [hid.eventually_nhds, hd1] with t ht h1
    have hL' : HasDerivAt (fun t => ∑ j, V t j ^ 2) (∑ j, 2 * (V t j * V1 t j)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      refine ((h1 j).fun_pow 2).congr_deriv ?_
      push_cast; ring
    have heq : (fun t => ∑ j, V t j ^ 2) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [ht] with t' ht' using ht'.2.1
    have := hL'.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq)
    rw [← Finset.mul_sum] at this
    unfold dotProduct
    linarith
  have n2 : V1 s ⬝ᵥ V1 s + V s ⬝ᵥ V2 s = 0 := by
    have h1 := hd1.self_of_nhds
    have h2 := hd2.self_of_nhds
    have hL' : HasDerivAt (fun t => ∑ j, V t j * V1 t j)
        (∑ j, (V1 s j * V1 s j + V s j * V2 s j)) s :=
      HasDerivAt.fun_sum fun j _ => (h1 j).mul (h2 j)
    have heq : (fun t => ∑ j, V t j * V1 t j) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [n1] with t' ht' using ht'
    have := hL'.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)
    rw [Finset.sum_add_distrib] at this
    exact this
  -- supports
  have s1 : ∀ᶠ t in 𝓝 s, ∀ j, j ∉ st.V → V1 t j = 0 := by
    filter_upwards [hid.eventually_nhds, hd1] with t ht h1 j hj
    have heq : (fun t => V t j) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [ht] with t' ht' using ht'.1 j hj
    exact (h1 j).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
  -- formula for l1 near s
  have f1 : ∀ᶠ t in 𝓝 s, l1 t = form (X1 t) (V t) (V t) := by
    filter_upwards [hid, e1, n1, s1] with t ht h1 hn1 hs1
    obtain ⟨hsupp, hnorm, _, heig⟩ := ht
    have hform : ∀ (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ),
        ∑ j, a j * (∑ l, X j l * b l) = form X a b := by
      intro X a b
      unfold form
      simp only [Finset.mul_sum, mul_assoc]
    have hsum : ∑ j, V t j * (∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l))
        = ∑ j, V t j * (l1 t * V t j + lam A st k t * V1 t j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · rw [h1 j hj]
      · simp [hsupp j hj]
    have eL : ∑ j, V t j * (∑ l, (X1 t j l * V t l + M0 A st k t j l * V1 t l))
        = form (X1 t) (V t) (V t) + form (M0 A st k t) (V t) (V1 t) := by
      rw [← hform, ← hform, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_add_distrib, mul_add]
    have eR : ∑ j, V t j * (l1 t * V t j + lam A st k t * V1 t j)
        = l1 t * ∑ j, V t j ^ 2 + lam A st k t * (V t ⬝ᵥ V1 t) := by
      unfold dotProduct
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e0 : form (M0 A st k t) (V t) (V1 t) = 0 := by
      rw [form_symm _ (h0s t), ← hform]
      have : ∑ j, V1 t j * (∑ l, M0 A st k t j l * V t l)
          = lam A st k t * (V t ⬝ᵥ V1 t) := by
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ st.V
        · rw [heig j hj]; ring
        · simp [hs1 j hj, hsupp j hj]
      rw [this, hn1, mul_zero]
    rw [eL, eR, hnorm, hn1, e0] at hsum
    linarith
  have f2 : ∀ᶠ t in 𝓝 s, l2 t = form (X1 t) (V1 t) (V t) + form (X2 t) (V t) (V t)
      + form (X1 t) (V t) (V1 t) := by
    filter_upwards [f1.eventually_nhds, hd1] with t ht h1
    have hF := hasDerivAt_form (X := X1) (a := V) (b := V) (s := t) (d1 t) h1 h1
    exact (hl1 t).unique (hF.congr_of_eventuallyEq ht)
  have f3 : deriv l2 s =
      (form (X1 s) (V2 s) (V s) + form (X2 s) (V1 s) (V s) + form (X1 s) (V1 s) (V1 s))
      + (form (X2 s) (V1 s) (V s) + form (X3 s) (V s) (V s) + form (X2 s) (V s) (V1 s))
      + (form (X1 s) (V1 s) (V1 s) + form (X2 s) (V s) (V1 s) + form (X1 s) (V s) (V2 s)) := by
    have h1 := hd1.self_of_nhds
    have h2 := hd2.self_of_nhds
    have hA := hasDerivAt_form (X := X1) (a := V1) (b := V) (s := s) (d1 s) h2 h1
    have hB := hasDerivAt_form (X := X2) (a := V) (b := V) (s := s) (d2 s) h1 h1
    have hC := hasDerivAt_form (X := X1) (a := V) (b := V1) (s := s) (d1 s) h1 h2
    exact (hl2 s).unique (((hA.add hB).add hC).congr_of_eventuallyEq f2)
  have s2 : ∀ j, j ∉ st.V → V2 s j = 0 := by
    intro j hj
    have heq : (fun t => V1 t j) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [s1] with t' ht' using ht' j hj
    exact (hd2.self_of_nhds j).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)
  obtain ⟨hsupp, hnorm, hpos, heig⟩ := hid.self_of_nhds
  have heta : 0 < eta n := eta_pos_of st.V hV
  have hηinv : (eta n)⁻¹ = K * n := by unfold eta; rw [one_div, inv_inv]
  have hgap : ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) → z ⬝ᵥ V s = 0 →
      form (M0 A st k s) z z ≤ (lam A st k s - eta n) * ∑ j, z j ^ 2 := by
    intro z hz hzv
    have := gap A (stL st k s) hV (V s) hsupp hnorm hpos heig z hz hzv
    rw [form_eq]
    exact this
  have hc := abs_c_le A st k hcl ε hε0 hk hcube
  have B1 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ st.V → a j = 0) → (∀ j, j ∉ st.V → b j = 0) →
      |form (X1 s) a b| ≤ 4 * ε * (nrm a * nrm b) := fun a b ha hb =>
    abs_form_Sg_le A st k hcl ε hε0 hε hk hcube hL _ ε hε0 s hs
      (fun i σ hi => (hc i σ hi s hs).1) a b ha hb
  have B2 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ st.V → a j = 0) → (∀ j, j ∉ st.V → b j = 0) →
      |form (X2 s) a b| ≤ 4 * ε ^ 2 * (nrm a * nrm b) := fun a b ha hb =>
    abs_form_Sg_le A st k hcl ε hε0 hε hk hcube hL _ (ε ^ 2) (sq_nonneg _) s hs
      (fun i σ hi => (hc i σ hi s hs).2.1) a b ha hb
  have B3 : ∀ a b : Fin n → ℝ, (∀ j, j ∉ st.V → a j = 0) → (∀ j, j ∉ st.V → b j = 0) →
      |form (X3 s) a b| ≤ 4 * ε ^ 3 * (nrm a * nrm b) := fun a b ha hb =>
    abs_form_Sg_le A st k hcl ε hε0 hε hk hcube hL _ (ε ^ 3) (pow_nonneg hε0 3) s hs
      (fun i σ hi => (hc i σ hi s hs).2.2) a b ha hb
  exact eig_bounds st.V (eta n) (K * n) ε heta hηinv hε0 (M0 A st k s) (X1 s) (X2 s) (X3 s)
    (h1s s) (h2s s) (V s) (V1 s) (V2 s) (lam A st k s) (l1 s) (l2 s) (deriv l2 s)
    hsupp s1.self_of_nhds s2 hnorm n1.self_of_nhds n2 heig e1.self_of_nhds e2.self_of_nhds
    hgap B1 B2 B3 f1.self_of_nhds f2.self_of_nhds f3

end Main

/-! ### Taylor and assembly -/

lemma taylor_le (g g1 g2 : ℝ → ℝ) (C : ℝ) (h1 : ∀ s, HasDerivAt g (g1 s) s)
    (h2 : ∀ s, HasDerivAt g1 (g2 s) s) (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, g2 s - g2 0 ≤ C * s) :
    g 1 - g 0 - g1 0 - g2 0 / 2 ≤ C / 6 := by
  have mono : ∀ f f' : ℝ → ℝ, (∀ s, HasDerivAt f (f' s) s) → (∀ s ∈ Set.Icc (0 : ℝ) 1, f' s ≤ 0) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ f 0 := by
    intro f f' hf hf' s hs
    have : AntitoneOn f (Set.Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun t _ => (hf t).continuousAt.continuousWithinAt)
        (fun t _ => (hf t).hasDerivWithinAt)
        (fun t ht => hf' t (interior_subset ht))
    exact this (Set.left_mem_Icc.2 zero_le_one) hs hs.1
  have R1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, g1 s - g1 0 - s * g2 0 - C * s ^ 2 / 2 ≤ 0 := by
    intro s hs
    have := mono (fun s => g1 s - g1 0 - s * g2 0 - C * s ^ 2 / 2) (fun s => g2 s - g2 0 - C * s)
      (fun t => by
        have a := ((h2 t).sub_const (g1 0)).sub ((hasDerivAt_id t).mul_const (g2 0))
        have b := ((hasDerivAt_pow 2 t).const_mul C).div_const 2
        refine (a.sub b).congr_deriv ?_
        push_cast; ring)
      (fun t ht => by have := h3 t ht; linarith) s hs
    simpa using this
  have := mono (fun s => g s - g 0 - s * g1 0 - s ^ 2 * g2 0 / 2 - C * s ^ 3 / 6)
    (fun s => g1 s - g1 0 - s * g2 0 - C * s ^ 2 / 2)
    (fun t => by
      have a := ((h1 t).sub_const (g 0)).sub ((hasDerivAt_id t).mul_const (g1 0))
      have b := ((hasDerivAt_pow 2 t).mul_const (g2 0)).div_const 2
      have c := ((hasDerivAt_pow 3 t).const_mul C).div_const 6
      refine ((a.sub b).sub c).congr_deriv ?_
      push_cast; ring)
    R1 1 (Set.right_mem_Icc.2 zero_le_one)
  simp at this
  linarith

lemma taylor_abs (g g1 g2 : ℝ → ℝ) (C : ℝ) (h1 : ∀ s, HasDerivAt g (g1 s) s)
    (h2 : ∀ s, HasDerivAt g1 (g2 s) s) (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g2 s - g2 0| ≤ C * s) :
    |g 1 - g 0 - g1 0 - g2 0 / 2| ≤ C / 6 := by
  rw [abs_le]
  constructor
  · have := taylor_le (fun s => -g s) (fun s => -g1 s) (fun s => -g2 s) C (fun s => (h1 s).neg)
      (fun s => (h2 s).neg) (fun s hs => by have := (abs_le.1 (h3 s hs)).1; linarith)
    linarith
  · exact taylor_le g g1 g2 C h1 h2 (fun s hs => (abs_le.1 (h3 s hs)).2)

/-- Lipschitz estimate for the second derivative of `max(λ-1,0)^3`. -/
lemma g2_diff (a a0 d d0 e e0 B1 B2 B3 s : ℝ) (hs : 0 ≤ s) (ha0 : 0 ≤ a) (ha1 : a ≤ 3)
    (hb0 : 0 ≤ a0) (hb1 : a0 ≤ 3) (haa : |a - a0| ≤ B1 * s) (hd : |d| ≤ B1) (hd0 : |d0| ≤ B1)
    (hdd : |d - d0| ≤ B2 * s) (he : |e| ≤ B2) (hee : |e - e0| ≤ B3 * s) :
    |(6 * a * d * d + 3 * a ^ 2 * e) - (6 * a0 * d0 * d0 + 3 * a0 ^ 2 * e0)|
      ≤ (6 * B1 ^ 3 + 54 * B1 * B2 + 27 * B3) * s := by
  have hB1 : 0 ≤ B1 := le_trans (abs_nonneg _) hd
  have hB2 : 0 ≤ B2 := le_trans (abs_nonneg _) he
  have key : ∀ x y X Y : ℝ, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := by
    intro x y X Y hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  have t1 : |(a - a0) * (d * d)| ≤ B1 * s * (B1 * B1) := key _ _ _ _ haa (key _ _ _ _ hd hd)
  have hsumd : |d + d0| ≤ 2 * B1 := by
    refine (abs_add_le _ _).trans (by linarith)
  have ha3 : |a0| ≤ 3 := by rwa [abs_of_nonneg hb0]
  have t2 : |a0 * ((d - d0) * (d + d0))| ≤ 3 * (B2 * s * (2 * B1)) :=
    key _ _ _ _ ha3 (key _ _ _ _ hdd hsumd)
  have hsuma : |a + a0| ≤ 6 := by rw [abs_of_nonneg (by linarith)]; linarith
  have t3 : |(a - a0) * (a + a0) * e| ≤ B1 * s * 6 * B2 := key _ _ _ _ (key _ _ _ _ haa hsuma) he
  have hasq : |a0 ^ 2| ≤ 9 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have t4 : |a0 ^ 2 * (e - e0)| ≤ 9 * (B3 * s) := key _ _ _ _ hasq hee
  have eq : (6 * a * d * d + 3 * a ^ 2 * e) - (6 * a0 * d0 * d0 + 3 * a0 ^ 2 * e0)
      = 6 * ((a - a0) * (d * d)) + 6 * (a0 * ((d - d0) * (d + d0)))
        + 3 * ((a - a0) * (a + a0) * e) + 3 * (a0 ^ 2 * (e - e0)) := by ring
  rw [eq, abs_le]
  obtain ⟨p1, q1⟩ := abs_le.1 t1
  obtain ⟨p2, q2⟩ := abs_le.1 t2
  obtain ⟨p3, q3⟩ := abs_le.1 t3
  obtain ⟨p4, q4⟩ := abs_le.1 t4
  constructor <;> linarith

lemma segment_bound (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : Fin n → ℝ)
    (hcl : IsClean A st) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hk : ∑ j, k j ^ 2 ≤ ε ^ 2) (hks : ∀ j, j ∉ st.V → k j = 0)
    (hcube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, |st.x j + s * k j| ≤ 1)
    (hL : L A st ≤ 2) (hV : st.V.Nonempty) (hn : 17 ≤ n) :
    |phiAt A st (st.x + k) - phiAt A st st.x - fderiv ℝ (phiAt A st) st.x k
      - fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y k) st.x k / 2|
      ≤ Hc * (n : ℝ) ^ 2 / 6 * ε ^ 3 := by
  set g : ℝ → ℝ := fun s => phiAt A st (st.x + s • k) with hg
  set l := lam A st k with hl
  set l1 := deriv l with hl1d
  set l2 := deriv l1 with hl2d
  have hl0 : ∀ t, HasDerivAt l (l1 t) t := fun t =>
    ((contDiff_lam A st k).differentiable (by simp) t).hasDerivAt
  have hl1 : ∀ t, HasDerivAt l1 (l2 t) t := fun t =>
    ((smooth_deriv (contDiff_lam A st k)).differentiable (by simp) t).hasDerivAt
  have hl2 : ∀ t, HasDerivAt l2 (deriv l2 t) t := fun t =>
    ((smooth_deriv (smooth_deriv (contDiff_lam A st k))).differentiable (by simp) t).hasDerivAt
  set a : ℝ → ℝ := fun s => max (l s - 1) 0 with ha
  set g1 : ℝ → ℝ := fun s => 3 * a s ^ 2 * l1 s - eta n * ∑ j, 2 * (st.x j + s * k j) * k j with hg1
  set g2 : ℝ → ℝ := fun s => (6 * a s * l1 s * l1 s + 3 * a s ^ 2 * l2 s)
    - eta n * ∑ j, 2 * k j ^ 2 with hg2
  have hy : ∀ (s : ℝ) (j : Fin n), HasDerivAt (fun t : ℝ => st.x j + t * k j) (k j) s := fun s j => by
    simpa using ((hasDerivAt_id s).mul_const (k j)).const_add (st.x j)
  have ge : g = fun s => max (l s - 1) 0 ^ 3 - eta n * ∑ j, (st.x j + s * k j) ^ 2 := by
    funext s; rfl
  have D1 : ∀ s, HasDerivAt g (g1 s) s := by
    intro s
    rw [ge]
    have h3 := (hasDerivAt_max_pow 1 (l s - 1)).comp s ((hl0 s).sub_const 1)
    have hq : HasDerivAt (fun t => ∑ j, (st.x j + t * k j) ^ 2)
        (∑ j, 2 * (st.x j + s * k j) * k j) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      refine ((hy s j).fun_pow 2).congr_deriv ?_
      push_cast; ring
    refine (h3.sub (hq.const_mul (eta n))).congr_deriv ?_
    simp only [hg1, ha]; push_cast; ring
  have D2 : ∀ s, HasDerivAt g1 (g2 s) s := by
    intro s
    have h2 : HasDerivAt (fun t => a t ^ 2) (2 * a s * l1 s) s := by
      have := (hasDerivAt_max_pow 0 (l s - 1)).comp s ((hl0 s).sub_const 1)
      refine this.congr_deriv ?_
      simp only [ha]; push_cast; ring
    have hq : HasDerivAt (fun t => ∑ j, 2 * (st.x j + t * k j) * k j)
        (∑ j, 2 * k j ^ 2) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (((hy s j).const_mul 2).mul_const (k j)).congr_deriv (by ring)
    refine (((h2.const_mul 3).mul (hl1 s)).sub (hq.const_mul (eta n))).congr_deriv ?_
    simp only [hg2]; ring
  -- bounds
  have hb := fun s hs => lam_bounds A st k hcl ε hε0 hε hk hks hcube hL hV s hs
  have hl4 : ∀ s ∈ Set.Icc (0 : ℝ) 1, a s ≤ 3 := by
    intro s hs
    have hV' : (stL st k s).V.Nonempty := hV
    obtain ⟨v, hv, _, hval, _⟩ := exists_L_max A (stL st k s) hV'
    have := (W_le A st k hcl ε hε0 hε hk hcube hL s hs v hv.1).2
    rw [hval, nrm_sq, hv.2] at this
    have h4 : l s ≤ 4 := by simp only [hl, lam]; linarith
    exact max_le (by linarith) (by norm_num)
  set B1 := 4 * ε with hB1
  set B2 := (4 + 32 * (K * n)) * ε ^ 2 with hB2
  set B3 := (4 + 96 * (K * n) + 768 * (K * n) ^ 2) * ε ^ 3 with hB3
  have mvt : ∀ (f f' : ℝ → ℝ) (C : ℝ), (∀ t, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |f' t| ≤ C) → ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s - f 0| ≤ C * s := by
    intro f f' C hf hf' s hs
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := C) (fun t _ => (hf t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hf' t ht)
      (Set.left_mem_Icc.2 zero_le_one) hs
    rwa [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
  have G : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g2 s - g2 0| ≤ (6 * B1 ^ 3 + 54 * B1 * B2 + 27 * B3) * s := by
    intro s hs
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    have e : g2 s - g2 0 = (6 * a s * l1 s * l1 s + 3 * a s ^ 2 * l2 s)
        - (6 * a 0 * l1 0 * l1 0 + 3 * a 0 ^ 2 * l2 0) := by
      simp only [hg2]; ring
    rw [e]
    have haa : |a s - a 0| ≤ B1 * s := by
      refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
      rw [show l s - 1 - (l 0 - 1) = l s - l 0 by ring]
      exact mvt l l1 B1 hl0 (fun t ht => (hb t ht).1) s hs
    exact g2_diff _ _ _ _ _ _ B1 B2 B3 s hs.1 (le_max_right _ _) (hl4 s hs) (le_max_right _ _)
      (hl4 0 h0) haa (hb s hs).1 (hb 0 h0).1
      (mvt l1 l2 B2 hl1 (fun t ht => (hb t ht).2.1) s hs) (hb s hs).2.1
      (mvt l2 (deriv l2) B3 hl2 (fun t ht => (hb t ht).2.2) s hs)
  have T := taylor_abs g g1 g2 _ D1 D2 G
  have hC : 6 * B1 ^ 3 + 54 * B1 * B2 + 27 * B3 ≤ Hc * (n : ℝ) ^ 2 * ε ^ 3 := by
    have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
    have hK : (K : ℝ) = 16 := rfl
    have e : 6 * B1 ^ 3 + 54 * B1 * B2 + 27 * B3
        = (1356 + 152064 * (n : ℝ) + 5308416 * (n : ℝ) ^ 2) * ε ^ 3 := by
      rw [hB1, hB2, hB3, hK]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0 3)
    unfold Hc
    nlinarith
  -- identify the derivatives
  have hphi : ContDiff ℝ 2 (phiAt A st) := contDiff_phiAt A st
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => st.x + t • k) k s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const k).const_add st.x
  have hx0 : st.x + (0 : ℝ) • k = st.x := by simp
  have E1 : ∀ s, g1 s = fderiv ℝ (phiAt A st) (st.x + s • k) k := by
    intro s
    have h := ((hphi.differentiable (by norm_num)) (st.x + s • k)).hasFDerivAt.comp_hasDerivAt s
      (hline s)
    exact (D1 s).unique h
  have hF : ContDiff ℝ 1 (fun y => fderiv ℝ (phiAt A st) y k) :=
    (hphi.fderiv_right (by norm_num)).clm_apply contDiff_const
  have E2 : g2 0 = fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y k) st.x k := by
    have h := ((hF.differentiable (by norm_num)) (st.x + (0 : ℝ) • k)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hline 0)
    rw [hx0] at h
    have e : g1 = (fun y => fderiv ℝ (phiAt A st) y k) ∘ fun t : ℝ => st.x + t • k :=
      funext E1
    have h' := D2 0
    rw [e] at h'
    exact h'.unique h
  have g10 : g1 0 = fderiv ℝ (phiAt A st) st.x k := by rw [E1, hx0]
  have g00 : g 0 = phiAt A st st.x := by simp only [hg, hx0]
  have g01 : g 1 = phiAt A st (st.x + k) := by simp only [hg, one_smul]
  rw [g10, E2, g00, g01] at T
  refine T.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hC (by norm_num)

end VecBalPoly.Dev.C1

section
open VecBalPoly VecBalPoly.Dev.C1 VecBalPoly.Dev.Smooth

theorem VecBalPoly.chk_lemma_C_1 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
      K < (st.V.card : ℝ) → L A st ≤ 2 →
      ∀ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) → ∑ j, h j ^ 2 ≤ 1 →
      ∀ t : ℝ, -1 / 4 ≤ t → t ≤ 1 / 4 →
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ j, |st.x j + θ * t * h j| ≤ 1) →
      |phiAt A st (st.x + t • h) - phiAt A st st.x - t * dPhi A st h -
          t ^ 2 / 2 * d2Phi A st h| ≤ Hc * (n : ℝ) ^ 2 / 6 * |t| ^ 3 := by
  intro m n A st hcl hs hL h hsupp hh t ht1 ht2 hcube
  have hK : (K : ℝ) = 16 := rfl
  have hcard : 16 < st.V.card := by
    rw [hK] at hs; exact_mod_cast hs
  have hV : st.V.Nonempty := Finset.card_pos.1 (by omega)
  have hn : 17 ≤ n := by
    have := card_finset_fin_le st.V
    omega
  have hε : |t| ≤ 1 / 4 := abs_le.2 ⟨by linarith, ht2⟩
  have hk : ∑ j, (t • h) j ^ 2 ≤ |t| ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) hh
  have main := segment_bound A st (t • h) hcl |t| (abs_nonneg _) hε hk
    (fun j hj => by simp [hsupp j hj])
    (fun s hs j => by
      have := hcube s hs j
      simpa [mul_assoc] using this)
    hL hV hn
  have hphi : ContDiff ℝ 2 (phiAt A st) := contDiff_phiAt A st
  have e1 : fderiv ℝ (phiAt A st) st.x (t • h) = t * dPhi A st h := by
    rw [map_smul, smul_eq_mul]; rfl
  have e2 : fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (t • h)) st.x (t • h)
      = t ^ 2 * d2Phi A st h := by
    have hF : ContDiff ℝ 1 (fun y => fderiv ℝ (phiAt A st) y h) :=
      (hphi.fderiv_right (by norm_num)).clm_apply contDiff_const
    have e : (fun y => fderiv ℝ (phiAt A st) y (t • h))
        = fun y => t * fderiv ℝ (phiAt A st) y h := by
      funext y; rw [map_smul, smul_eq_mul]
    rw [e, fderiv_const_mul ((hF.differentiable (by norm_num)) st.x), _root_.smul_apply,
      map_smul, smul_eq_mul, smul_eq_mul]
    unfold d2Phi
    ring
  rw [e1, e2] at main
  have e3 : t ^ 2 / 2 * d2Phi A st h = t ^ 2 * d2Phi A st h / 2 := by ring
  rw [e3]
  exact main

end
end

theorem solution : type_of% @VecBalPoly.chk_lemma_C_1 := @VecBalPoly.chk_lemma_C_1
