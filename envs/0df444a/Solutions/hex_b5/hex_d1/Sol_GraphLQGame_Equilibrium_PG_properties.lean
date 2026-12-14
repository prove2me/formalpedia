-- Prove2me | solution 1 for GraphLQGame.Equilibrium.PG_properties
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:57:02.481038+00:00
-- url     : https://prove2.me/submissions/6973c7d5-1984-4e2f-8cce-f0ba751b7e31

import Mathlib
import Definitions.hex_56.hex_c8.Def_GraphLQGame_Equilibrium_Graph
import Definitions.hex_76.hex_fa.Def_GraphLQGame_Equilibrium_Equilibrium

open GraphLQGame.Equilibrium

namespace P2M_b5d1a94a

open Matrix

/-! ### Generic matrix facts for `M = 1 - a • L` -/

section Generic

variable {m : Type*} [Fintype m]

variable [DecidableEq m] in
lemma comm_M (L : Matrix m m ℝ) (a : ℝ) : L * (1 - a • L) = (1 - a • L) * L := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

variable [DecidableEq m] in
lemma comm_inv {L M Minv : Matrix m m ℝ} (hLM : L * M = M * L) (h1 : M * Minv = 1)
    (h2 : Minv * M = 1) : L * Minv = Minv * L := by
  calc L * Minv = (Minv * M) * L * Minv := by rw [h2, one_mul]
    _ = Minv * (M * L) * Minv := by simp only [mul_assoc]
    _ = Minv * (L * M) * Minv := by rw [hLM]
    _ = Minv * L * (M * Minv) := by simp only [mul_assoc]
    _ = Minv * L := by rw [h1, mul_one]

lemma dot_self_nonneg (v : m → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

lemma dot_transpose (A : Matrix m m ℝ) (v w : m → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

variable [DecidableEq m] in
/-- the key quadratic identity -/
lemma quad_M (L : Matrix m m ℝ) (hL : Lᵀ = L) (a : ℝ) (y : m → ℝ) :
    ((1 - a • L) *ᵥ y) ⬝ᵥ ((-L) *ᵥ y) = y ⬝ᵥ ((-L) *ᵥ y) + a * ((L *ᵥ y) ⬝ᵥ (L *ᵥ y)) := by
  rw [dot_transpose, transpose_sub, transpose_one, transpose_smul, hL, mulVec_mulVec]
  have : (1 - a • L) * (-L) = -L + a • (L * L) := by
    simp only [sub_mul, one_mul, smul_mul_assoc, mul_neg]
    abel
  rw [this, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec]
  congr 2
  rw [dotProduct_comm, dot_transpose, hL]

end Generic

section NProps

variable {m : Type*} [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) (a : ℝ)

lemma N_quad (hL : Lᵀ = L) (hU : IsUnit (1 - a • L).det) (x : m → ℝ) :
    x ⬝ᵥ (((-L) * (1 - a • L)⁻¹) *ᵥ x) =
      ((1 - a • L)⁻¹ *ᵥ x) ⬝ᵥ ((-L) *ᵥ ((1 - a • L)⁻¹ *ᵥ x)) +
        a * ((L *ᵥ ((1 - a • L)⁻¹ *ᵥ x)) ⬝ᵥ (L *ᵥ ((1 - a • L)⁻¹ *ᵥ x))) := by
  rw [← mulVec_mulVec]
  set y := (1 - a • L)⁻¹ *ᵥ x with hy
  have hx : (1 - a • L) *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  rw [← quad_M L hL a y, hx]

lemma N_comm (hU : IsUnit (1 - a • L).det) : L * (1 - a • L)⁻¹ = (1 - a • L)⁻¹ * L :=
  comm_inv (comm_M L a) (mul_nonsing_inv _ hU) (nonsing_inv_mul _ hU)

lemma N_transpose (hL : Lᵀ = L) (hU : IsUnit (1 - a • L).det) :
    ((-L) * (1 - a • L)⁻¹)ᵀ = (-L) * (1 - a • L)⁻¹ := by
  rw [transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_one, transpose_smul,
    transpose_neg, hL, mul_neg, neg_mul, N_comm L a hU]

lemma N_psd (hL : Lᵀ = L) (hnegL : (-L).PosSemidef) (ha : 0 ≤ a)
    (hU : IsUnit (1 - a • L).det) : ((-L) * (1 - a • L)⁻¹).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, N_transpose L a hL hU]
  · rw [star_trivial, N_quad L a hL hU]
    have h1 := hnegL.dotProduct_mulVec_nonneg ((1 - a • L)⁻¹ *ᵥ x)
    rw [star_trivial] at h1
    have h2 := dot_self_nonneg (L *ᵥ ((1 - a • L)⁻¹ *ᵥ x))
    positivity

lemma N_diag_pos (hL : Lᵀ = L) (hnegL : (-L).PosSemidef) (ha : 0 ≤ a)
    (hU : IsUnit (1 - a • L).det) (i : m) (hLi : L i i ≠ 0) :
    0 < ((-L) * (1 - a • L)⁻¹) i i := by
  have hdiag : ((-L) * (1 - a • L)⁻¹) i i =
      (Pi.single i (1:ℝ)) ⬝ᵥ (((-L) * (1 - a • L)⁻¹) *ᵥ Pi.single i 1) := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hdiag, N_quad L a hL hU]
  set y := (1 - a • L)⁻¹ *ᵥ Pi.single i (1:ℝ) with hy
  have h1 : 0 ≤ y ⬝ᵥ ((-L) *ᵥ y) := by
    have := hnegL.dotProduct_mulVec_nonneg y
    rwa [star_trivial] at this
  have h2 := dot_self_nonneg (L *ᵥ y)
  have h3 : y ⬝ᵥ ((-L) *ᵥ y) ≠ 0 := by
    intro h0
    have h4 : (-L) *ᵥ y = 0 := by
      apply (hnegL.dotProduct_mulVec_zero_iff y).mp
      rw [star_trivial]; exact h0
    have hc := N_comm L a hU
    have h5 : (1 - a • L)⁻¹ *ᵥ ((-L) *ᵥ Pi.single i 1) = 0 := by
      rw [mulVec_mulVec, mul_neg, ← hc, ← neg_mul, ← mulVec_mulVec, ← hy, h4]
    have h6 : (-L) *ᵥ Pi.single i (1:ℝ) = 0 := by
      have := congrArg (fun v => (1 - a • L) *ᵥ v) h5
      simpa [mulVec_mulVec, mul_nonsing_inv _ hU] using this
    have h7 := congrFun h6 i
    simp [mulVec, dotProduct, Pi.single_apply] at h7
    exact hLi h7
  have : 0 < y ⬝ᵥ ((-L) *ᵥ y) := lt_of_le_of_ne h1 (Ne.symm h3)
  positivity

end NProps

section Deriv

variable {m : Type*} [Fintype m] [DecidableEq m] (L : Matrix m m ℝ) (a : ℝ)

lemma det_shift (hU : IsUnit (1 - a • L).det) (x : ℝ) :
    (1 - x • L : Matrix m m ℝ) = (1 - a • L) * (1 + (x - a) • (-((1 - a • L)⁻¹ * L))) := by
  rw [mul_add, mul_one, mul_smul_comm, mul_neg, ← mul_assoc, mul_nonsing_inv _ hU, one_mul,
    smul_neg, sub_smul]
  abel

lemma hasDerivAt_det (hU : IsUnit (1 - a • L).det) :
    HasDerivAt (fun x : ℝ => (1 - x • L).det)
      ((1 - a • L).det * (-((1 - a • L)⁻¹ * L)).trace) a := by
  set B := -((1 - a • L)⁻¹ * L) with hB
  set P := (det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).divX.divX with hP
  have key : (fun x : ℝ => (1 - x • L).det) = fun x => (1 - a • L).det *
      (1 + B.trace * (x - a) + P.eval (x - a) * (x - a) ^ 2) := by
    funext x
    rw [det_shift L a hU x, det_mul, det_one_add_smul]
  rw [key]
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 a := (hasDerivAt_id a).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => P.eval (x - a)) (P.derivative.eval (a - a)) a :=
    (P.hasDerivAt (a - a)).comp_sub_const a a
  have h3 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) ((2:ℕ) * (a - a) ^ (2 - 1) * 1) a := h1.pow 2
  have h4 : HasDerivAt (fun x : ℝ => 1 + B.trace * (x - a) + P.eval (x - a) * (x - a) ^ 2)
      (B.trace * 1 + (P.derivative.eval (a - a) * (a - a) ^ 2 +
        P.eval (a - a) * ((2:ℕ) * (a - a) ^ (2 - 1) * 1))) a :=
    ((h1.const_mul B.trace).const_add 1).add (h2.mul h3)
  have h5 : HasDerivAt (fun x : ℝ => (1 - a • L).det *
      (1 + B.trace * (x - a) + P.eval (x - a) * (x - a) ^ 2))
      ((1 - a • L).det * (B.trace * 1 + (P.derivative.eval (a - a) * (a - a) ^ 2 +
        P.eval (a - a) * ((2:ℕ) * (a - a) ^ (2 - 1) * 1)))) a :=
    h4.const_mul _
  exact h5.congr_deriv (by simp)

end Deriv

/-! ### Graph-specific facts -/

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma degree_aut (φ : G ≃g G) (u : Fin n) : G.degree (φ u) = G.degree u := by
  have h : (G.degree (φ u) : ℝ) = G.degree u := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) (φ u), G.degree_eq_sum_if_adj (R := ℝ) u]
    rw [← Equiv.sum_comp φ.toEquiv]
    apply Finset.sum_congr rfl
    intro j _
    simp only [RelIso.coe_fn_toEquiv, φ.map_adj_iff]
  exact_mod_cast h

lemma degree_const (hT : IsTransitive G) (u v : Fin n) : G.degree u = G.degree v := by
  obtain ⟨φ, hφ⟩ := hT u v
  rw [← hφ, degree_aut]

lemma lap_aut (φ : G ≃g G) (i j : Fin n) : lap G (φ i) (φ j) = lap G i j := by
  simp only [lap, φ.map_adj_iff, degree_aut, EmbeddingLike.apply_eq_iff_eq]

lemma lap_diag (i : Fin n) : lap G i i = -1 := by simp [lap]

variable (k : ℕ) (hk : ∀ i, G.degree i = k)
include hk

lemma lap_apply' (i j : Fin n) :
    lap G i j = (if G.Adj i j then (k : ℝ)⁻¹ else 0) - if i = j then 1 else 0 := by
  simp only [lap, hk]

lemma lap_transpose : (lap G)ᵀ = lap G := by
  ext i j
  simp only [transpose_apply, lap_apply' G k hk, G.adj_comm j i, eq_comm (a := j)]

lemma neg_lap_eq (hk0 : k ≠ 0) : -lap G = (k : ℝ)⁻¹ • G.lapMatrix ℝ := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  ext i j
  rw [neg_apply, lap_apply' G k hk, Matrix.smul_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, diagonal_apply, SimpleGraph.adjMatrix_apply, hk]
  by_cases h1 : i = j
  · subst h1; simp [hk']
  · by_cases h2 : G.Adj i j <;> simp [h1, h2]

lemma neg_lap_psd (hk0 : k ≠ 0) : (-lap G).PosSemidef := by
  rw [neg_lap_eq G k hk hk0]
  exact (SimpleGraph.posSemidef_lapMatrix ℝ G).smul (by positivity)

lemma lap_ones (hk0 : k ≠ 0) : lap G *ᵥ (fun _ => (1:ℝ)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  ext i
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, lap_apply' G k hk,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : ∑ j, (if G.Adj i j then (k:ℝ)⁻¹ else 0) = (k:ℝ)⁻¹ * G.degree i := by
    rw [G.degree_eq_sum_if_adj (R := ℝ) i, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [this, hk, inv_mul_cancel₀ hk', sub_self]

end Graph

section Main

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma N_aut (a : ℝ) (φ : G ≃g G) (i : Fin n) :
    ((-lap G) * (1 - a • lap G)⁻¹) (φ i) (φ i) = ((-lap G) * (1 - a • lap G)⁻¹) i i := by
  set e : Fin n ≃ Fin n := φ.toEquiv with he
  have hLe : ∀ i j, lap G (e i) (e j) = lap G i j := fun i j => by
    simp only [he, RelIso.coe_fn_toEquiv, lap_aut]
  have hL : (-lap G).submatrix e e = -lap G := by
    ext i j
    simp only [submatrix_apply, Matrix.neg_apply, hLe]
  have hM : (1 - a • lap G).submatrix e e = 1 - a • lap G := by
    ext i j
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, hLe, one_apply,
      EmbeddingLike.apply_eq_iff_eq]
  have hMinv : ((1 - a • lap G)⁻¹).submatrix e e = (1 - a • lap G)⁻¹ := by
    rw [← inv_submatrix_equiv, hM]
  have hN : ((-lap G) * (1 - a • lap G)⁻¹).submatrix e e = (-lap G) * (1 - a • lap G)⁻¹ := by
    rw [← submatrix_mul_equiv _ _ e e e, hL, hMinv]
  have := congrFun (congrFun hN i) i
  simpa only [submatrix_apply, he, RelIso.coe_fn_toEquiv] using this

lemma main_props (hn : 0 < n) (hT : IsTransitive G) (hN : NoIsolated G) (c : ℝ) (hc : 0 < c)
    (a : ℝ) (ha : 0 ≤ a) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P = -(c * deriv (QG G) a) • lap G * (1 - a • lap G)⁻¹) :
    (∀ i : Fin n, P i i = (n : ℝ)⁻¹ * P.trace ∧ 0 < (n : ℝ)⁻¹ * P.trace) ∧
      (P.transpose = P ∧ P.PosSemidef ∧
        Module.End.HasEigenvalue (Matrix.toLin' (lap G)) 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' P) 0 ∧
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' P)) =
          Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (lap G)))) ∧
      P * lap G = lap G * P := by
  -- degrees are constant
  have hk : ∀ i, G.degree i = G.degree ⟨0, hn⟩ := fun i => degree_const G hT i _
  have hk0 : G.degree ⟨0, hn⟩ ≠ 0 := (hN _).ne'
  have hLt := lap_transpose G _ hk
  have hnegL := neg_lap_psd G _ hk hk0
  have hMpd : (1 - a • lap G).PosDef := by
    have : (1 : Matrix (Fin n) (Fin n) ℝ) - a • lap G = 1 + a • (-lap G) := by
      rw [smul_neg, sub_eq_add_neg]
    rw [this]
    exact PosDef.one.add_posSemidef (hnegL.smul ha)
  have hdet : 0 < (1 - a • lap G).det := hMpd.det_pos
  have hU : IsUnit (1 - a • lap G).det := hdet.ne'.isUnit
  have hNpsd := N_psd (lap G) a hLt hnegL ha hU
  have hNdiag : ∀ i, 0 < ((-lap G) * (1 - a • lap G)⁻¹) i i := fun i =>
    N_diag_pos (lap G) a hLt hnegL ha hU i (by rw [lap_diag]; norm_num)
  have hNtr : 0 < ((-lap G) * (1 - a • lap G)⁻¹).trace := by
    unfold Matrix.trace
    exact Finset.sum_pos (fun i _ => hNdiag i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- the derivative of `Q_G` at `a` is positive
  have hQ : HasDerivAt (QG G) ((1 - a • lap G).det * (-((1 - a • lap G)⁻¹ * lap G)).trace *
      (n:ℝ)⁻¹ * (1 - a • lap G).det ^ ((n:ℝ)⁻¹ - 1)) a :=
    (hasDerivAt_det (lap G) a hU).rpow_const (Or.inl hdet.ne')
  have htrB : (-((1 - a • lap G)⁻¹ * lap G)).trace =
      ((-lap G) * (1 - a • lap G)⁻¹).trace := by
    rw [trace_neg, neg_mul, trace_neg, trace_mul_comm]
  have hQpos : 0 < deriv (QG G) a := by
    rw [hQ.deriv, htrB]
    have hn' : (0:ℝ) < (n:ℝ)⁻¹ := by positivity
    have := Real.rpow_pos_of_pos hdet ((n:ℝ)⁻¹ - 1)
    positivity
  have hb : 0 < c * deriv (QG G) a := mul_pos hc hQpos
  -- `P = b • N`
  have hPN : P = (c * deriv (QG G) a) • ((-lap G) * (1 - a • lap G)⁻¹) := by
    rw [hP, smul_mul_assoc, neg_smul, ← smul_neg, ← neg_mul]
  -- commutation
  have hcomm := N_comm (lap G) a hU
  have hcomm' : (-lap G) * (1 - a • lap G)⁻¹ = (1 - a • lap G)⁻¹ * (-lap G) := by
    rw [neg_mul, mul_neg, hcomm]
  -- kernel of `P` equals kernel of `L`
  have hker : LinearMap.ker (Matrix.toLin' P) = LinearMap.ker (Matrix.toLin' (lap G)) := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [hPN, smul_mulVec, hcomm', ← mulVec_mulVec]
    constructor
    · intro h
      have h1 : (1 - a • lap G)⁻¹ *ᵥ ((-lap G) *ᵥ x) = 0 := by
        rcases smul_eq_zero.mp h with h0 | h0
        · exact absurd h0 hb.ne'
        · exact h0
      have h2 : (-lap G) *ᵥ x = 0 := by
        have := congrArg (fun v => (1 - a • lap G) *ᵥ v) h1
        simp only [mulVec_mulVec, mulVec_zero] at this
        rwa [← mul_assoc, mul_nonsing_inv _ hU, one_mul] at this
      rw [neg_mulVec, neg_eq_zero] at h2
      exact h2
    · intro h
      rw [neg_mulVec, h, neg_zero, mulVec_zero, smul_zero]
  -- the all-ones vector is in the kernel of `L`
  have hones : (fun _ => (1:ℝ)) ∈ LinearMap.ker (Matrix.toLin' (lap G)) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact lap_ones G _ hk hk0
  have hones0 : (fun _ : Fin n => (1:ℝ)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  have hkerL : LinearMap.ker (Matrix.toLin' (lap G)) ≠ ⊥ := by
    intro h
    rw [h] at hones
    exact hones0 ((Submodule.mem_bot ℝ).mp hones)
  -- constant diagonal of `N`
  have hNconst : ∀ i j : Fin n, ((-lap G) * (1 - a • lap G)⁻¹) i i =
      ((-lap G) * (1 - a • lap G)⁻¹) j j := by
    intro i j
    obtain ⟨φ, hφ⟩ := hT j i
    rw [← hφ, N_aut G a φ j]
  refine ⟨fun i => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have htr : ((-lap G) * (1 - a • lap G)⁻¹).trace =
        (n:ℝ) * ((-lap G) * (1 - a • lap G)⁻¹) i i := by
      unfold Matrix.trace
      simp only [diag_apply]
      rw [Finset.sum_congr rfl (fun j _ => hNconst j i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [hPN, trace_smul, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, htr]
    refine ⟨by field_simp, ?_⟩
    have := hNdiag i
    positivity
  · rw [hPN, transpose_smul, N_transpose (lap G) a hLt hU]
  · rw [hPN]; exact hNpsd.smul hb.le
  · rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero]
    exact hkerL
  · rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, hker]
    exact hkerL
  · rw [hker]
  · rw [hPN, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [mul_assoc, ← hcomm, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [neg_mul, mul_neg]

end Main

end P2M_b5d1a94a

open P2M_b5d1a94a in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n)
    (hT : IsTransitive G) (hN : NoIsolated G) (c T : ℝ) (hc : 0 < c) (hTpos : 0 < T)
    (f : ℝ → ℝ) (hf : IsFSol c T (QG G) f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∀ i : Fin n, PG G c T f t i i = (n : ℝ)⁻¹ * (PG G c T f t).trace ∧
        0 < (n : ℝ)⁻¹ * (PG G c T f t).trace) ∧
      ((PG G c T f t).transpose = PG G c T f t ∧ (PG G c T f t).PosSemidef ∧
        Module.End.HasEigenvalue (Matrix.toLin' (lap G)) 0 ∧
        Module.End.HasEigenvalue (Matrix.toLin' (PG G c T f t)) 0 ∧
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (PG G c T f t))) =
          Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (lap G)))) ∧
      PG G c T f t * lap G = lap G * PG G c T f t := by
  have ha : 0 ≤ f (T - t) := hf.2.2.1 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact main_props G hn hT hN c hc (f (T - t)) ha (PG G c T f t) rfl
