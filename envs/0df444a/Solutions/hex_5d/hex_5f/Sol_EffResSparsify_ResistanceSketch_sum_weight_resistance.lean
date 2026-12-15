-- Prove2me | solution 1 for EffResSparsify.ResistanceSketch.sum_weight_resistance
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:51:24.669552+00:00
-- url     : https://prove2.me/submissions/8a4bff53-69a3-4eb4-9a23-578b32339e41

import Mathlib
import Definitions.hex_bd.hex_25.Def_HarmonicGames_Decomposition_Pinv
import Definitions.hex_3d.hex_8f.Def_EffResSparsify_ResistanceSketch_Graph

open Matrix EffResSparsify.ResistanceSketch

namespace M313b

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma trace_symm (f : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) :
    Matrix.trace (Matrix.toEuclideanLin.symm f) = LinearMap.trace ℝ _ f := by
  set A := Matrix.toEuclideanLin.symm f with hA
  have hf : f = Matrix.toEuclideanLin A := by rw [hA, LinearEquiv.apply_symm_apply]
  rw [hf, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun V ℝ).toBasis, LinearMap.toMatrix_toLin]

lemma symm_comp (f g : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) :
    Matrix.toEuclideanLin.symm (f ∘ₗ g) =
      Matrix.toEuclideanLin.symm f * Matrix.toEuclideanLin.symm g := by
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul
    _ (EuclideanSpace.basisFun V ℝ).toBasis, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

open HarmonicGames.Decomposition in
lemma pinv_isProj (T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V) :
    LinearMap.IsProj (LinearMap.ker T)ᗮ (pinv T ∘ₗ T) := by
  constructor
  · intro x
    simp only [LinearMap.comp_apply, pinv]
    exact Submodule.coe_mem _
  · intro x hx
    simp only [LinearMap.comp_apply, pinv]
    have hmem : T x ∈ LinearMap.range (T ∘ₗ (LinearMap.ker T)ᗮ.subtype) := ⟨⟨x, hx⟩, rfl⟩
    have h1 : ((LinearMap.range (T ∘ₗ (LinearMap.ker T)ᗮ.subtype)).orthogonalProjectionOnto (T x)) =
        ⟨T x, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := LinearMap.range (T ∘ₗ (LinearMap.ker T)ᗮ.subtype)) ⟨T x, hmem⟩
    rw [ContinuousLinearMap.coe_coe, h1]
    have h2 : (LinearEquiv.ofInjective _ (pinv_restrict_injective T)) ⟨x, hx⟩ = ⟨T x, hmem⟩ := rfl
    rw [← h2, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl

namespace WG
open WGraph

lemma inc_mulVec (G : WGraph V E) (z : V → ℝ) (e : E) :
    (G.incidence *ᵥ z) e = z (G.head e) - z (G.tail e) := by
  have hne := G.head_ne_tail e
  simp only [WGraph.incidence, Matrix.mulVec, dotProduct]
  have : ∀ x : V, (if x = G.head e then (1:ℝ) else if x = G.tail e then -1 else 0) * z x
      = (if x = G.head e then z (G.head e) else 0) - (if x = G.tail e then z (G.tail e) else 0) := by
    intro x
    by_cases h1 : x = G.head e
    · subst h1; simp [hne]
    · by_cases h2 : x = G.tail e
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma lap_mulVec (G : WGraph V E) (z : V → ℝ) :
    G.laplacian *ᵥ z = G.incidenceᵀ *ᵥ (G.weightMatrix *ᵥ (G.incidence *ᵥ z)) := by
  rw [WGraph.laplacian, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma quad (G : WGraph V E) (z : V → ℝ) :
    z ⬝ᵥ (G.laplacian *ᵥ z) = ∑ e, G.w e * (z (G.head e) - z (G.tail e)) ^ 2 := by
  rw [lap_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [WGraph.weightMatrix, Matrix.mulVec_diagonal, dotProduct, inc_mulVec]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma lap_one (G : WGraph V E) : G.laplacian *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  rw [lap_mulVec]
  have : G.incidence *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext e; rw [inc_mulVec]; simp
  rw [this]; simp

lemma ker_const (G : WGraph V E) (hG : G.IsConnected) (z : V → ℝ) (hz : G.laplacian *ᵥ z = 0) :
    ∀ u v, z u = z v := by
  have hq : ∑ e, G.w e * (z (G.head e) - z (G.tail e)) ^ 2 = 0 := by
    rw [← quad, hz]; simp
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
    mul_nonneg (G.w_pos e).le (sq_nonneg _))).mp hq
  have hedge : ∀ e, z (G.head e) = z (G.tail e) := by
    intro e
    have h := hterm e (Finset.mem_univ e)
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (G.w_pos e).ne'
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linarith
  have hadj : ∀ a b, G.toSimpleGraph.Adj a b → z a = z b := by
    intro a b h
    rw [WGraph.toSimpleGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
    · subst he1 he2; exact hedge e
    · subst he1 he2; exact (hedge e).symm
  intro u v
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hadj _ _ h).trans ih

lemma ker_eq (G : WGraph V E) (hG : G.IsConnected) :
    LinearMap.ker (Matrix.toEuclideanLin G.laplacian) =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : V => (1 : ℝ))} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx' : G.laplacian *ᵥ (WithLp.ofLp x) = 0 := by
      have := congrArg WithLp.ofLp hx
      simpa [Matrix.toEuclideanLin] using this
    obtain ⟨v0⟩ := hG.nonempty
    refine ⟨WithLp.ofLp x v0, ?_⟩
    have hc := ker_const G hG _ hx'
    ext u
    simp [hc u v0]
  · rintro ⟨a, rfl⟩
    have h := lap_one G
    apply (WithLp.ofLp_injective 2)
    simp only [map_smul]
    simp [Matrix.toEuclideanLin, h]

lemma finrank_ker (G : WGraph V E) (hG : G.IsConnected) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.laplacian)) = 1 := by
  rw [ker_eq G hG]
  apply finrank_span_singleton
  obtain ⟨v0⟩ := hG.nonempty
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ V => WithLp.ofLp x v0) h
  simp at this

end WG

lemma diag_entry (A : Matrix E V ℝ) (M : Matrix V V ℝ) (i : E) :
    (A * M * Aᵀ) i i = A i ⬝ᵥ (M *ᵥ A i) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem main (G : WGraph V E) (hconn : G.IsConnected) :
    ∑ e, G.w e * G.R (G.tail e) (G.head e) = (Fintype.card V : ℝ) - 1 := by
  set M := G.lapPinv with hM
  set B := G.incidence with hB
  have hrow : ∀ e, WGraph.chi (G.tail e) - WGraph.chi (G.head e) = -(B e) := by
    intro e
    have hne := G.head_ne_tail e
    funext v
    simp only [WGraph.chi, hB, WGraph.incidence, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
    by_cases h1 : v = G.head e
    · subst h1; simp [hne]
    · by_cases h2 : v = G.tail e
      · subst h2; simp [h1]
      · simp [h1, h2]
  have h1 : ∀ e, G.R (G.tail e) (G.head e) = (B * M * Bᵀ) e e := by
    intro e
    rw [diag_entry, WGraph.R, hrow, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have h2 : ∑ e, G.w e * G.R (G.tail e) (G.head e) = Matrix.trace (M * G.laplacian) := by
    simp_rw [h1]
    rw [WGraph.laplacian, ← hB]
    have : M * (Bᵀ * G.weightMatrix * B) = (M * Bᵀ * G.weightMatrix) * B := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    have : B * (M * Bᵀ * G.weightMatrix) = (B * M * Bᵀ) * Matrix.diagonal G.w := by
      simp only [Matrix.mul_assoc, WGraph.weightMatrix]
    rw [this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [h2]
  set T := Matrix.toEuclideanLin G.laplacian with hT
  have hL : G.laplacian = Matrix.toEuclideanLin.symm T := by
    rw [hT, LinearEquiv.symm_apply_apply]
  have hMT : M * G.laplacian =
      Matrix.toEuclideanLin.symm (HarmonicGames.Decomposition.pinv T ∘ₗ T) := by
    rw [symm_comp, hM, WGraph.lapPinv, ← hT, ← hL]
  rw [hMT, trace_symm, (pinv_isProj T).trace]
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
  rw [finrank_euclideanSpace, hT, WG.finrank_ker G hconn] at hsum
  rw [hT]
  have : ((1 + Module.finrank ℝ ↥(LinearMap.ker (Matrix.toEuclideanLin G.laplacian))ᗮ : ℕ) : ℝ) =
      (Fintype.card V : ℝ) := by rw [hsum]
  push_cast at this
  linarith

end M313b

open EffResSparsify.ResistanceSketch Matrix in
theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : WGraph V E) (hconn : G.IsConnected) :
    ∑ e, G.w e * G.R (G.tail e) (G.head e) = (Fintype.card V : ℝ) - 1 :=
  M313b.main G hconn
