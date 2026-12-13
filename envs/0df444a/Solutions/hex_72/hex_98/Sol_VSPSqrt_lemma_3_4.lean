-- Prove2me | solution 1 for VSPSqrt.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-13T00:09:03.750313+00:00
-- url     : https://prove2.me/submissions/802a2d83-9021-4424-a0a5-0ca23548f120

import Mathlib
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Theorems.hex_1a.hex_7e.Thm_VSPSqrt_lemma_2_2
import Theorems.hex_15.hex_01.Thm_VSPSqrt_lemma_3_2

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace VSPSqrt.L34Aux

open VSPSqrt

/-! ## 0. Basic instances and definitions (shared by all modules; do not change) -/

lemma measurable_symOfRaw (N : ℕ) : Measurable (symOfRaw N) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold symOfRaw
  split_ifs <;> fun_prop

instance instProbGoe (N : ℕ) : IsProbabilityMeasure (goe N) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw N).aemeasurable

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instProbPair (n : ℕ) : IsProbabilityMeasure (gaussPair n) := by
  unfold gaussPair; infer_instance

/-- `t = X^T S_H X` with `X = y/|y|`. -/
noncomputable def tH (n : ℕ) (H : Submodule ℝ (Vec n)) (y : Vec n) : ℝ :=
  reflForm n H (direction y)

/-- The kernel `K_j` as a function of `t`: `Kk n j x H = kap n j (reflForm n H x)` (by `rfl`). -/
noncomputable def kap (n j : ℕ) (s : ℝ) : ℝ :=
  if j = 0 then 1 else (lamN n + j) / lamN n * gegenbauer j (lamN n) s

lemma Kk_eq_kap (n j : ℕ) (x : Vec n) (H : Submodule ℝ (Vec n)) :
    Kk n j x H = kap n j (reflForm n H x) := rfl

/-- Reference subspace `H₀ = span(e_0, …, e_{n/2-1})`. -/
noncomputable def H0 (n : ℕ) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ (Set.range fun i : Fin (n / 2) =>
    EuclideanSpace.single (⟨i.1, by have := i.2; omega⟩ : Fin n) (1 : ℝ))

/-- `τ(g) = 𝔼 g(t)` for the (H-independent) law of `t`. -/
noncomputable def tau (n : ℕ) (g : ℝ → ℝ) : ℝ := ∫ y, g (tH n (H0 n) y) ∂(gaussVec n)

/-- `N_j = 𝔼 K_j(t)^2`. -/
noncomputable def Nk (n j : ℕ) : ℝ := tau n (fun s => kap n j s ^ 2)

/-- Real part of `F_k` (which is real by Lemma 2.2). -/
noncomputable def Fre (k n : ℕ) (y : Vec n) (G : Mat n) : ℝ := (Fk k n y G).re

/-- Per-`G` coefficient `c_j(G) = 𝔼_Y[F_k(Y,G) K_j(X,H(G))] / N_j`. -/
noncomputable def cco (n k j : ℕ) (G : Mat n) : ℝ :=
  (∫ y, Fre k n y G * kap n j (tH n (topHalf n G) y) ∂(gaussVec n)) / Nk n j

/-- `α_j = 𝔼_G c_j(G)`. -/
noncomputable def alph (n k j : ℕ) : ℝ := ∫ G, cco n k j G ∂(goe n)

/-- Conjugation `G ↦ U G U^T` of a matrix by a linear isometry `U` (matrix of `U ∘ G ∘ U⁻¹`). -/
noncomputable def conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) : Mat n :=
  Matrix.of fun i j => U (Matrix.toEuclideanLin G (U.symm (EuclideanSpace.single j 1))) i

/-- `y^T G y`. -/
noncomputable def quadG {n : ℕ} (G : Mat n) (y : Vec n) : ℝ := ∑ i, ∑ j, y i * G i j * y j

/-- `tr(G S_H)` with `H = H(G)`, `S_H = 2 P_H - I`. -/
noncomputable def trS {n : ℕ} (G : Mat n) : ℝ :=
  (G * ((2 : ℝ) • projMat (topHalf n G) - 1)).trace

/-- `M_{2k} = 𝔼 |Y|^{2k}`. -/
noncomputable def Mk (n k : ℕ) : ℝ := ∫ y, ‖y‖ ^ (2 * k) ∂(gaussVec n)

/-- Leading coefficient of `K_k` as a polynomial in `t`. -/
noncomputable def lead (n k : ℕ) : ℝ :=
  (lamN n + k) / lamN n * (2 : ℝ) ^ k * (ascPochhammer ℝ k).eval (lamN n) / (k.factorial : ℝ)





-- ===== module A =====

section A_spectral

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ} {T : E →ₗ[ℝ] E}

lemma A_T_b (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (i : Fin N) :
    T (hT.eigenvectorBasis hn i) = hT.eigenvalues hn i • hT.eigenvectorBasis hn i := by
  simp

lemma A_inner_b_T (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (i : Fin N) (v : E) :
    inner ℝ (hT.eigenvectorBasis hn i) (T v) =
      hT.eigenvalues hn i * inner ℝ (hT.eigenvectorBasis hn i) v := by
  rw [← hT, A_T_b, real_inner_smul_left]

lemma A_quad (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (v : E) :
    inner ℝ v (T v) = ∑ i, hT.eigenvalues hn i * inner ℝ (hT.eigenvectorBasis hn i) v ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner v (T v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A_inner_b_T, real_inner_comm]; ring

lemma A_normsq (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (v : E) :
    ‖v‖ ^ 2 = ∑ i, inner ℝ (hT.eigenvectorBasis hn i) v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis hn).sum_inner_mul_inner v v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]; ring

/-- Span of the eigenvectors whose index satisfies `p`. -/
noncomputable def A_W (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop) :
    Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun j : {j // p j} => hT.eigenvectorBasis hn j)

lemma A_W_finrank (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop)
    [DecidablePred p] : finrank ℝ (A_W hT hn p) = (Finset.univ.filter p).card := by
  rw [A_W, finrank_span_eq_card]
  · exact Fintype.card_subtype p
  · exact (hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective

lemma A_W_inner (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop) {v : E}
    (hv : v ∈ A_W hT hn p) (j : Fin N) (hj : ¬ p j) :
    inner ℝ (hT.eigenvectorBasis hn j) v = 0 := by
  classical
  have : A_W hT hn p ≤ LinearMap.ker (innerₛₗ ℝ (hT.eigenvectorBasis hn j)) := by
    rw [A_W, Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    have hjk : j ≠ k := fun h => hj (h ▸ hk)
    simp [hjk]
  simpa using this hv

lemma A_mem_W (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop) (v : E)
    (hv : ∀ j, ¬ p j → inner ℝ (hT.eigenvectorBasis hn j) v = 0) : v ∈ A_W hT hn p := by
  rw [← (hT.eigenvectorBasis hn).sum_repr' v]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : p j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · rw [hv j hj, zero_smul]; exact Submodule.zero_mem _

lemma A_b_mem_W (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop) (j : Fin N)
    (hj : p j) : hT.eigenvectorBasis hn j ∈ A_W hT hn p :=
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

lemma A_Hc_eq (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (c : ℝ) :
    (⨆ (μ : ℝ) (_ : c ≤ μ), Module.End.eigenspace T μ) =
      A_W hT hn (fun j => c ≤ hT.eigenvalues hn j) := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    intro v hv
    apply A_mem_W
    intro j hj
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 := A_inner_b_T hT hn j v
    rw [hv, real_inner_smul_right] at h1
    have hne : μ - hT.eigenvalues hn j ≠ 0 := by
      push Not at hj; intro h; linarith
    have : (μ - hT.eigenvalues hn j) * inner ℝ (hT.eigenvectorBasis hn j) v = 0 := by
      rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp this).resolve_left hne
  · rw [A_W, Submodule.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (hT.eigenvalues hn j) (Submodule.mem_iSup_of_mem hj ?_)
    rw [Module.End.mem_eigenspace_iff]
    exact A_T_b hT hn j

lemma A_proj_W (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (p : Fin N → Prop)
    [DecidablePred p] (v : E) :
    (A_W hT hn p).starProjection v =
      ∑ j, (if p j then inner ℝ (hT.eigenvectorBasis hn j) v else 0) • hT.eigenvectorBasis hn j := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : p j
    · rw [if_pos hj]; exact Submodule.smul_mem _ _ (A_b_mem_W hT hn p j hj)
    · rw [if_neg hj, zero_smul]; exact Submodule.zero_mem _
  · intro w hw
    nth_rw 1 [← (hT.eigenvectorBasis hn).sum_repr' v]
    rw [← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← sub_smul, real_inner_smul_left]
    by_cases hj : p j
    · rw [if_pos hj, sub_self, zero_mul]
    · rw [real_inner_comm, A_W_inner hT hn p hw j hj, mul_zero]

/-- Courant–Fischer (one direction). -/
lemma A_cf (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (V : Submodule ℝ E) (i : Fin N)
    (hV : i.val + 1 ≤ finrank ℝ V) (a : ℝ)
    (h : ∀ v ∈ V, a * ‖v‖ ^ 2 ≤ inner ℝ v (T v)) : a ≤ hT.eigenvalues hn i := by
  classical
  set W := A_W hT hn (fun j => i ≤ j) with hWdef
  have hW : finrank ℝ W = N - i := by
    rw [A_W_finrank, ← Fin.card_Ici i]
    congr 1; ext j; simp
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h2 : finrank ℝ ↥(V ⊔ W) ≤ N := hn ▸ Submodule.finrank_le _
  have hNi : i.val < N := i.2
  have h3 : V ⊓ W ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h1; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hvV := (Submodule.mem_inf.mp hv).1
  have hvW := (Submodule.mem_inf.mp hv).2
  have key : inner ℝ v (T v) ≤ hT.eigenvalues hn i * ‖v‖ ^ 2 := by
    rw [A_quad hT hn, A_normsq hT hn, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases hj : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (sq_nonneg _)
    · rw [A_W_inner hT hn _ hvW j hj]; simp
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right ((h v hvV).trans key) hpos

lemma A_cf' (hT : T.IsSymmetric) (hn : finrank ℝ E = N) (i : Fin N) :
    ∃ V : Submodule ℝ E, i.val + 1 ≤ finrank ℝ V ∧
      ∀ v ∈ V, hT.eigenvalues hn i * ‖v‖ ^ 2 ≤ inner ℝ v (T v) := by
  classical
  refine ⟨A_W hT hn (fun j => j ≤ i), ?_, ?_⟩
  · rw [A_W_finrank, ← Fin.card_Iic i]
    apply le_of_eq; congr 1; ext j; simp
  · intro v hv
    rw [A_quad hT hn, A_normsq hT hn, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases hj : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hj) (sq_nonneg _)
    · rw [A_W_inner hT hn _ hv j hj]; simp

lemma A_weyl1 {T' : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (hn : finrank ℝ E = N) (ε : ℝ)
    (h : ∀ v, inner ℝ v (T v) - ε * ‖v‖ ^ 2 ≤ inner ℝ v (T' v)) (i : Fin N) :
    hT.eigenvalues hn i - ε ≤ hT'.eigenvalues hn i := by
  obtain ⟨V, hV, hV'⟩ := A_cf' hT hn i
  refine A_cf hT' hn V i hV _ fun v hv => ?_
  have := hV' v hv
  have := h v
  nlinarith

lemma A_weyl {T' : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (hn : finrank ℝ E = N) (ε : ℝ)
    (h : ∀ v, |inner ℝ v (T v) - inner ℝ v (T' v)| ≤ ε * ‖v‖ ^ 2) (i : Fin N) :
    |hT.eigenvalues hn i - hT'.eigenvalues hn i| ≤ ε := by
  have h1 := A_weyl1 hT hT' hn ε (fun v => by have := abs_le.mp (h v); linarith) i
  have h2 := A_weyl1 hT' hT hn ε (fun v => by have := abs_le.mp (h v); linarith) i
  rw [abs_le]; constructor <;> linarith

end A_spectral


section A_topHalf

open Module

lemma A_symm {n : ℕ} {G : Mat n} (hG : G.IsHermitian) : (Matrix.toEuclideanLin G).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hG

lemma A_topHalf_eq {n : ℕ} (hn2 : 2 ≤ n) (G : Mat n) (hG : G.IsHermitian) :
    topHalf n G = A_W (A_symm hG) finrank_euclideanSpace
      (fun j => hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ ≤
        (A_symm hG).eigenvalues finrank_euclideanSpace j) := by
  have hm : 0 < n / 2 := by omega
  rw [topHalf, dif_pos ⟨hG, hm⟩]
  exact A_Hc_eq (A_symm hG) _ _

theorem A_topHalf_spec {n : ℕ} (hn2 : 2 ≤ n) (G : Mat n) (hG : G.IsHermitian) :
    (∀ v ∈ topHalf n G, Matrix.toEuclideanLin G v ∈ topHalf n G) ∧
    ∃ c : ℝ, (∀ v ∈ topHalf n G, c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin G v)) ∧
      (∀ v ∈ (topHalf n G)ᗮ, inner ℝ v (Matrix.toEuclideanLin G v) ≤ c * ‖v‖ ^ 2) := by
  rw [A_topHalf_eq hn2 G hG]
  set hT := A_symm hG
  set c := hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩
  refine ⟨?_, c, ?_, ?_⟩
  · intro v hv
    apply A_mem_W; intro j hj
    rw [A_inner_b_T, A_W_inner hT _ _ hv j hj, mul_zero]
  · intro v hv
    rw [A_quad hT finrank_euclideanSpace, A_normsq hT finrank_euclideanSpace, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases hj : c ≤ hT.eigenvalues finrank_euclideanSpace j
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · rw [A_W_inner hT _ _ hv j hj]; simp
  · intro v hv
    rw [A_quad hT finrank_euclideanSpace, A_normsq hT finrank_euclideanSpace, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    by_cases hj : c ≤ hT.eigenvalues finrank_euclideanSpace j
    · rw [Submodule.inner_right_of_mem_orthogonal (A_b_mem_W hT _ _ j hj) hv]; simp
    · push Not at hj; exact mul_le_mul_of_nonneg_right hj.le (sq_nonneg _)

lemma A_conjU_lin {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) :
    Matrix.toEuclideanLin (conjU U G) = U.toLinearEquiv.conj (Matrix.toEuclideanLin G) := by
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro j
  ext i
  simp [conjU, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, LinearEquiv.conj_apply]

lemma A_eigenspace_conj {E : Type*} [AddCommGroup E] [Module ℝ E] (e : E ≃ₗ[ℝ] E)
    (f : E →ₗ[ℝ] E) (μ : ℝ) :
    Module.End.eigenspace (e.conj f) μ = (Module.End.eigenspace f μ).map (e : E →ₗ[ℝ] E) := by
  ext v
  rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    LinearEquiv.conj_apply]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  constructor
  · intro h; have := congrArg e.symm h; simpa using this
  · intro h; rw [h, map_smul, LinearEquiv.apply_symm_apply]

lemma A_conjU_herm {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) :
    (conjU U G).IsHermitian ↔ G.IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, ← Matrix.isSymmetric_toEuclideanLin_iff,
    A_conjU_lin]
  constructor
  · intro h x y
    have := h (U x) (U y)
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.inner_map_map] at this
    simpa using this
  · intro h x y
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    have hx : x = U (U.symm x) := (U.apply_symm_apply x).symm
    have hy : y = U (U.symm y) := (U.apply_symm_apply y).symm
    rw [hx, hy]
    simp only [LinearIsometryEquiv.coe_symm_toLinearEquiv, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]
    exact h _ _

theorem A_topHalf_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) :
    topHalf n (conjU U G) = (topHalf n G).map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) := by
  by_cases h : G.IsHermitian ∧ 0 < n / 2
  · have h' : (conjU U G).IsHermitian ∧ 0 < n / 2 := ⟨(A_conjU_herm U G).mpr h.1, h.2⟩
    have he : h'.1.eigenvalues₀ = h.1.eigenvalues₀ := by
      show (A_symm h'.1).eigenvalues finrank_euclideanSpace =
        (A_symm h.1).eigenvalues finrank_euclideanSpace
      rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, A_conjU_lin]
      exact LinearEquiv.charpoly_conj _ _
    rw [topHalf, topHalf, dif_pos h, dif_pos h', he]
    simp_rw [Submodule.map_iSup, A_conjU_lin, A_eigenspace_conj]
  · have h' : ¬ ((conjU U G).IsHermitian ∧ 0 < n / 2) := by rwa [A_conjU_herm]
    rw [topHalf, topHalf, dif_neg h, dif_neg h', Submodule.map_bot]

end A_topHalf


section A_meas

open Module

instance A_instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

/-- Sorted eigenvalues (decreasing), `0` for non-symmetric matrices. -/
noncomputable def A_eig {n : ℕ} (G : Mat n) (i : Fin (Fintype.card (Fin n))) : ℝ :=
  if h : G.IsHermitian then h.eigenvalues₀ i else 0

lemma A_eig_herm {n : ℕ} {G : Mat n} (hG : G.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    A_eig G i = (A_symm hG).eigenvalues finrank_euclideanSpace i := by
  rw [A_eig, dif_pos hG]; rfl

lemma A_mat_bound {n : ℕ} (D : Mat n) (v : Vec n) :
    |inner ℝ v (Matrix.toEuclideanLin D v)| ≤ (∑ a, ∑ b, |D a b|) * ‖v‖ ^ 2 := by
  have h1 : inner ℝ v (Matrix.toEuclideanLin D v) = ∑ a, ∑ b, v a * D a b * v b := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      mul_comm, mul_left_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  have hv : ∀ a, |v a| ≤ ‖v‖ := fun a => by simpa using PiLp.norm_apply_le v a
  rw [h1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have ha := hv a
  have hb := hv b
  have h0 : 0 ≤ |D a b| := abs_nonneg _
  calc |v a| * |D a b| * |v b| = |D a b| * (|v a| * |v b|) := by ring
    _ ≤ |D a b| * (‖v‖ * ‖v‖) := by gcongr
    _ = |D a b| * ‖v‖ ^ 2 := by ring

lemma A_eig_lip {n : ℕ} (G G' : Mat n) (hG : G.IsHermitian) (hG' : G'.IsHermitian)
    (i : Fin (Fintype.card (Fin n))) :
    |A_eig G i - A_eig G' i| ≤ ∑ a, ∑ b, |G a b - G' a b| := by
  rw [A_eig_herm hG, A_eig_herm hG']
  refine A_weyl (A_symm hG) (A_symm hG') finrank_euclideanSpace _ (fun v => ?_) i
  rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
  simpa [Matrix.sub_apply] using A_mat_bound (G - G') v

lemma A_eig_contOn {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    ContinuousOn (fun G : Mat n => A_eig G i) {G | G.IsHermitian} := by
  intro G0 hG0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hS : Continuous (fun G : Mat n => ∑ a, ∑ b, |G a b - G0 a b|) := by fun_prop
  have h0 : (fun G : Mat n => ∑ a, ∑ b, |G a b - G0 a b|) G0 = 0 := by simp
  refine squeeze_zero' (g := fun G : Mat n => ∑ a, ∑ b, |G a b - G0 a b|)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with G hG
    rw [Real.norm_eq_abs]; exact A_eig_lip G G0 hG hG0 i
  · have := hS.tendsto G0
    simp only [sub_self, abs_zero, Finset.sum_const_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

lemma A_measSet_herm (n : ℕ) : MeasurableSet {G : Mat n | G.IsHermitian} :=
  (isClosed_eq (by fun_prop) continuous_id).measurableSet

lemma A_eig_meas {n : ℕ} (i : Fin (Fintype.card (Fin n))) :
    Measurable (fun G : Mat n => A_eig G i) := by
  classical
  have : (fun G : Mat n => A_eig G i) =
      {G : Mat n | G.IsHermitian}.piecewise (fun G => A_eig G i) (fun _ => 0) := by
    funext G
    by_cases h : G.IsHermitian
    · unfold Set.piecewise; rw [if_pos (show G ∈ {G : Mat n | G.IsHermitian} from h)]
    · unfold Set.piecewise; rw [if_neg (show G ∉ {G : Mat n | G.IsHermitian} from h)]
      exact dif_neg h
  rw [this]
  exact (A_eig_contOn i).measurable_piecewise continuousOn_const (A_measSet_herm n)

end A_meas


section A_meas2

open Module Filter Topology

/-- Multiplicity of the `j`-th eigenvalue. -/
noncomputable def A_cnt {n : ℕ} (G : Mat n) (j : Fin (Fintype.card (Fin n))) : ℝ :=
  ∑ i, if A_eig G i = A_eig G j then (1 : ℝ) else 0

/-- Weights `1_{λ_j < λ_{i0}} / mult(λ_j)`. -/
noncomputable def A_wt {n : ℕ} (G : Mat n) (i0 j : Fin (Fintype.card (Fin n))) : ℝ :=
  if A_eig G j < A_eig G i0 then (A_cnt G j)⁻¹ else 0

noncomputable def A_K {n : ℕ} (G : Mat n) : ℝ :=
  1 + ∑ a, ∑ b, (A_eig G a - A_eig G b) ^ 2

/-- Approximants of the spectral projection onto eigenvalues `≥ λ_{i0}`. -/
noncomputable def A_Q {n : ℕ} (i0 : Fin (Fintype.card (Fin n))) (N : ℕ) (G : Mat n) :
    Vec n →L[ℝ] Vec n :=
  1 - ∑ j, A_wt G i0 j •
    (1 - (A_K G)⁻¹ • (Matrix.toEuclideanCLM (𝕜 := ℝ) G - A_eig G j • 1) ^ 2) ^ N

lemma A_Q_meas {n : ℕ} (i0 : Fin (Fintype.card (Fin n))) (N : ℕ) :
    @Measurable _ _ _ (borel (Vec n →L[ℝ] Vec n)) (A_Q i0 N) := by
  letI : MeasurableSpace (Vec n →L[ℝ] Vec n) := borel _
  haveI : BorelSpace (Vec n →L[ℝ] Vec n) := ⟨rfl⟩
  have hT : Measurable (fun G : Mat n => Matrix.toEuclideanCLM (𝕜 := ℝ) G) := by
    let f : Mat n →ₗ[ℝ] (Vec n →L[ℝ] Vec n) :=
      { toFun := fun G => Matrix.toEuclideanCLM (𝕜 := ℝ) G, map_add' := map_add _,
        map_smul' := map_smul _ }
    exact (LinearMap.continuous_of_finiteDimensional f).measurable
  have hcnt : ∀ j, Measurable (fun G : Mat n => A_cnt G j) := fun j =>
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_eq_fun (A_eig_meas i) (A_eig_meas j)) measurable_const
        measurable_const
  have hw : ∀ j, Measurable (fun G : Mat n => A_wt G i0 j) := fun j =>
    Measurable.ite (measurableSet_lt (A_eig_meas j) (A_eig_meas i0)) (hcnt j).inv
      measurable_const
  have hK : Measurable (fun G : Mat n => A_K G) :=
    measurable_const.add (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      ((A_eig_meas a).sub (A_eig_meas b)).pow_const 2)
  unfold A_Q
  exact measurable_const.sub (Finset.measurable_sum _ fun j _ => (hw j).smul
    ((measurable_const.sub (hK.inv.smul ((hT.sub ((A_eig_meas j).smul
      measurable_const)).pow_const 2))).pow_const N))

lemma A_ev_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →L[ℝ] E)
    (x : E) (a : ℝ) (h : A x = a • x) (N : ℕ) : (A ^ N) x = a ^ N • x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, h, map_smul, ih, smul_smul]
    congr 1; ring

lemma A_Q_b {n : ℕ} {G : Mat n} (hG : G.IsHermitian) (i0 : Fin (Fintype.card (Fin n)))
    (N : ℕ) (k : Fin (Fintype.card (Fin n))) :
    A_Q i0 N G ((A_symm hG).eigenvectorBasis finrank_euclideanSpace k) =
      (1 - ∑ j, A_wt G i0 j * (1 - (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2) ^ N) •
        (A_symm hG).eigenvectorBasis finrank_euclideanSpace k := by
  set b := (A_symm hG).eigenvectorBasis finrank_euclideanSpace k
  have hTb : Matrix.toEuclideanCLM (𝕜 := ℝ) G b = A_eig G k • b := by
    rw [A_eig_herm hG]; exact A_T_b (A_symm hG) _ k
  have h1 : ∀ j, (Matrix.toEuclideanCLM (𝕜 := ℝ) G - A_eig G j • 1) b =
      (A_eig G k - A_eig G j) • b := by
    intro j
    rw [ContinuousLinearMap.sub_apply, hTb, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_smul]
  have h2 : ∀ j, ((1 - (A_K G)⁻¹ • (Matrix.toEuclideanCLM (𝕜 := ℝ) G - A_eig G j • 1) ^ 2 :
      Vec n →L[ℝ] Vec n)) b =
      (1 - (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2) • b := by
    intro j
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, A_ev_pow _ _ _ (h1 j), smul_smul, sub_smul, one_smul]
  unfold A_Q
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  simp_rw [ContinuousLinearMap.smul_apply, A_ev_pow _ _ _ (h2 _), smul_smul, ← Finset.sum_smul,
    sub_smul, one_smul]

lemma A_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℝ E) (A : E →L[ℝ] E) (q : Fin N → ℝ)
    (h : ∀ k, A (b k) = q k • b k) :
    A = ∑ k, q k • (innerSL ℝ (b k)).smulRight (b k) := by
  ext v
  nth_rw 1 [← b.sum_repr' v]
  rw [map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, h, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_comm]
  simp

lemma A_proj_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : finrank ℝ E = N) (p : Fin N → Prop) [DecidablePred p] :
    (A_W hT hn p).starProjection = ∑ k, (if p k then (1 : ℝ) else 0) •
      (innerSL ℝ (hT.eigenvectorBasis hn k)).smulRight (hT.eigenvectorBasis hn k) := by
  apply A_diag
  intro k
  by_cases hk : p k
  · rw [if_pos hk, one_smul]
    exact Submodule.starProjection_eq_self_iff.mpr (A_b_mem_W hT hn p k hk)
  · rw [if_neg hk, zero_smul]
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm]; exact A_W_inner hT hn p hu k hk

lemma A_q_tendsto {n : ℕ} (G : Mat n) (i0 k : Fin (Fintype.card (Fin n))) :
    Tendsto (fun N : ℕ =>
      1 - ∑ j, A_wt G i0 j * (1 - (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2) ^ N) atTop
      (𝓝 (if A_eig G i0 ≤ A_eig G k then 1 else 0)) := by
  have hK : ∀ a b, (A_eig G a - A_eig G b) ^ 2 < A_K G := by
    intro a b
    have h1 : (A_eig G a - A_eig G b) ^ 2 ≤ ∑ b', (A_eig G a - A_eig G b') ^ 2 :=
      Finset.single_le_sum (f := fun b' => (A_eig G a - A_eig G b') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b', (A_eig G a - A_eig G b') ^ 2 ≤ ∑ a', ∑ b', (A_eig G a' - A_eig G b') ^ 2 :=
      Finset.single_le_sum (f := fun a' => ∑ b', (A_eig G a' - A_eig G b') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    unfold A_K; linarith
  have hKpos : 0 < A_K G := lt_of_le_of_lt (sq_nonneg _) (hK k k)
  have hlim : ∀ j, Tendsto (fun N : ℕ => (1 - (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2) ^ N)
      atTop (𝓝 (if A_eig G j = A_eig G k then 1 else 0)) := by
    intro j
    by_cases h : A_eig G j = A_eig G k
    · rw [if_pos h, h]; simp
    · rw [if_neg h]
      have hd : 0 < (A_eig G k - A_eig G j) ^ 2 := by
        have : A_eig G k - A_eig G j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        positivity
      have h1 : (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2 ≤ 1 := by
        rw [inv_mul_le_iff₀ hKpos]; linarith [hK k j]
      have h2 : 0 < (A_K G)⁻¹ * (A_eig G k - A_eig G j) ^ 2 := by positivity
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hT := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)) |>.sub
    (tendsto_finsetSum Finset.univ fun j _ => (hlim j).const_mul (A_wt G i0 j))
  convert hT using 2
  have hsum : ∑ j, A_wt G i0 j * (if A_eig G j = A_eig G k then 1 else 0) =
      A_wt G i0 k * A_cnt G k := by
    rw [A_cnt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : A_eig G j = A_eig G k
    · rw [if_pos h]; simp only [A_wt, A_cnt, h]
    · rw [if_neg h]; simp
  rw [hsum]
  have hc : 0 < A_cnt G k := by
    have : (if A_eig G k = A_eig G k then (1 : ℝ) else 0) ≤ A_cnt G k :=
      Finset.single_le_sum (f := fun i => if A_eig G i = A_eig G k then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
    simp at this; linarith
  unfold A_wt
  by_cases h : A_eig G k < A_eig G i0
  · rw [if_pos h, if_neg (not_le.mpr h), inv_mul_cancel₀ hc.ne']; ring
  · rw [if_neg h, if_pos (not_lt.mp h)]; ring

lemma A_Q_tendsto {n : ℕ} (hn2 : 2 ≤ n) (G : Mat n) (hG : G.IsHermitian) :
    Tendsto (fun N => A_Q ⟨n / 2 - 1, by simp; omega⟩ N G) atTop
      (𝓝 (topHalf n G).starProjection) := by
  rw [A_topHalf_eq hn2 G hG, A_proj_diag]
  have hQ : ∀ N, A_Q ⟨n / 2 - 1, by simp; omega⟩ N G = _ := fun N =>
    A_diag _ _ _ (A_Q_b hG ⟨n / 2 - 1, by simp; omega⟩ N)
  simp_rw [hQ]
  refine tendsto_finsetSum _ fun k _ => Tendsto.smul_const ?_ _
  have e : (if hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ ≤
      (A_symm hG).eigenvalues finrank_euclideanSpace k then (1 : ℝ) else 0) =
      if A_eig G ⟨n / 2 - 1, by simp; omega⟩ ≤ A_eig G k then 1 else 0 := by
    rw [A_eig_herm hG, A_eig_herm hG]; rfl
  rw [e]
  exact A_q_tendsto G _ k

theorem A_measurable_topHalf (n : ℕ) : Measurable (topHalf n) := by
  letI : MeasurableSpace (Vec n →L[ℝ] Vec n) := borel _
  haveI : BorelSpace (Vec n →L[ℝ] Vec n) := ⟨rfl⟩
  have hsp : Measurable (fun G : Mat n => (topHalf n G).starProjection) := by
    by_cases hm : 2 ≤ n
    · classical
      refine measurable_of_tendsto_metrizable (f := fun N G =>
        if G.IsHermitian then A_Q ⟨n / 2 - 1, by simp; omega⟩ N G else 0) (fun N => ?_) ?_
      · exact Measurable.ite (A_measSet_herm n) (A_Q_meas _ N) measurable_const
      · rw [tendsto_pi_nhds]
        intro G
        by_cases hG : G.IsHermitian
        · simp only [if_pos hG]; exact A_Q_tendsto hm G hG
        · simp only [if_neg hG]
          have : topHalf n G = ⊥ := by rw [topHalf, dif_neg (fun h => hG h.1)]
          rw [this, Submodule.starProjection_bot]
          exact tendsto_const_nhds
    · have : ∀ G, topHalf n G = ⊥ := fun G => by rw [topHalf, dif_neg (by omega)]
      have h0 : (fun G : Mat n => (topHalf n G).starProjection) = fun _ => 0 := by
        funext G; rw [this G, Submodule.starProjection_bot]
      rw [h0]; exact measurable_const
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (topHalf n) (MeasurableSpace.comap
    (fun H : Submodule ℝ (Vec n) => H.starProjection) (borel _)) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp hsp

end A_meas2



section A_null

open Module Matrix

lemma A_ms_ne {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    MeasurableSet {x | f x ≠ 0} :=
  hf (measurableSet_singleton 0).compl

/-- Zero sets of nonzero polynomials are null for products of atomless measures. -/
lemma A_Z (ν : Measure ℝ) [SigmaFinite ν] (hν : ∀ s : Set ℝ, s.Finite → ν s = 0) :
    ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℝ), P ≠ 0 →
      ∀ᵐ x ∂(Measure.pi fun _ : Fin k => ν), MvPolynomial.eval x P ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro P hP
    refine Filter.Eventually.of_forall fun x hx => hP ?_
    apply MvPolynomial.funext
    intro y
    have : y = x := Subsingleton.elim _ _
    rw [this, hx, map_zero]
  | succ k ih =>
    intro P hP
    set Q := MvPolynomial.finSuccEquiv ℝ k P with hQ
    have hQ0 : Q ≠ 0 := by
      intro h; apply hP
      exact (MvPolynomial.finSuccEquiv ℝ k).injective (by rw [← hQ, h, map_zero])
    have hL : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
    have hmeas : Measurable (fun x : Fin (k + 1) → ℝ => MvPolynomial.eval x P) :=
      (MvPolynomial.continuous_eval P).measurable
    rw [← hmp.symm.map_eq, ae_map_iff (MeasurableEquiv.measurable _).aemeasurable (A_ms_ne hmeas)]
    have hset := A_ms_ne (hmeas.comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm.measurable)
    have hsymm : ∀ z : ℝ × (Fin k → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm z = Fin.cons z.1 z.2 := by
      intro z; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    simp only [Function.comp_def, hsymm] at hset
    simp only [hsymm]
    rw [Measure.ae_prod_iff_ae_ae hset, Measure.ae_ae_comm hset]
    filter_upwards [ih _ hL] with s hs
    have hQs : Polynomial.map (MvPolynomial.eval s) Q ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff Q.natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hs this
    rw [ae_iff]
    refine measure_mono_null ?_ (hν _ (Polynomial.finite_setOf_isRoot hQs))
    intro y hy
    simp only [ne_eq, Decidable.not_not, Set.mem_setOf_eq] at hy
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at hy
    exact hy

lemma A_Z' {σ : Type*} [Fintype σ] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : ∀ s : Set ℝ, s.Finite → ν s = 0) (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : σ => ν), MvPolynomial.eval x P ≠ 0 := by
  classical
  set e := Fintype.equivFin σ
  have hmp := measurePreserving_piCongrLeft (fun _ : σ => ν) e.symm
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
    (A_ms_ne (MvPolynomial.continuous_eval P).measurable)]
  have hP' : MvPolynomial.rename e P ≠ 0 := fun h =>
    hP (MvPolynomial.rename_injective _ e.injective (by rw [h, map_zero]))
  filter_upwards [A_Z ν hν _ _ hP'] with x hx
  have : (MeasurableEquiv.piCongrLeft (fun _ : σ => ℝ) e.symm x) = x ∘ e := by
    funext s
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : σ => ℝ) e.symm x (e s)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  rw [this, ← MvPolynomial.eval_rename]; exact hx

lemma A_raw_map (n : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1).map
      Function.uncurry = Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1 := by
  have := Measure.infinitePi_map_curry_symm (fun (_ : Fin n) (_ : Fin n) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi, MeasurableEquiv.coe_curry_symm] at this
  exact this

/-- Krylov matrix with columns `G^d 1`. -/
noncomputable def A_kry {n : ℕ} (G : Mat n) : Mat n :=
  Matrix.of fun i (d : Fin n) => (G ^ (d : ℕ) *ᵥ fun _ => (1 : ℝ)) i

noncomputable def A_Gsym (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
  Matrix.of fun i j => if i = j then MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (i, i)
    else if i < j then MvPolynomial.X (i, j) else MvPolynomial.X (j, i)

noncomputable def A_Psym (n : ℕ) : MvPolynomial (Fin n × Fin n) ℝ :=
  (Matrix.of fun i (d : Fin n) =>
    (A_Gsym n ^ (d : ℕ) *ᵥ fun _ => (1 : MvPolynomial (Fin n × Fin n) ℝ)) i).det

lemma A_eval_Psym (n : ℕ) (g : Fin n → Fin n → ℝ) :
    MvPolynomial.eval (Function.uncurry g) (A_Psym n) = (A_kry (symOfRaw n g)).det := by
  rw [A_Psym, RingHom.map_det]
  congr 1
  have hG : (A_Gsym n).map (MvPolynomial.eval (Function.uncurry g)) = symOfRaw n g := by
    ext a b
    simp only [A_Gsym, symOfRaw, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  ext i d
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, A_kry]
  rw [RingHom.map_mulVec, Matrix.map_pow, hG]
  congr 1
  funext x; simp

lemma A_Psym_ne (n : ℕ) : A_Psym n ≠ 0 := by
  intro h
  have := A_eval_Psym n (fun i j => if i = j then (i : ℝ) / Real.sqrt 2 else 0)
  rw [h, map_zero] at this
  have hsym : symOfRaw n (fun i j => if i = j then (i : ℝ) / Real.sqrt 2 else 0) =
      Matrix.diagonal (fun i : Fin n => (i : ℝ)) := by
    ext a b
    simp only [symOfRaw, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp; field_simp
    · by_cases hlt : a < b
      · simp [hab, hlt]
      · simp [hab, hlt, Ne.symm hab]
  have hkry : A_kry (Matrix.diagonal fun i : Fin n => (i : ℝ)) =
      Matrix.vandermonde (fun i : Fin n => (i : ℝ)) := by
    ext i d
    simp [A_kry, Matrix.diagonal_pow, Matrix.mulVec_diagonal, Matrix.vandermonde]
  rw [hsym, hkry] at this
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr
    (fun a b hab => Fin.ext (by exact_mod_cast hab))) this.symm

lemma A_aeval_ev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →L[ℝ] E)
    (x : E) (a : ℝ) (h : A x = a • x) (p : Polynomial ℝ) :
    (Polynomial.aeval A p) x = p.eval a • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ContinuousLinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, ContinuousLinearMap.mul_apply, A_ev_pow A x a h,
      Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, smul_smul]

lemma A_kry_det_eq_zero {n : ℕ} (G : Mat n) (hG : G.IsHermitian)
    (hni : ¬ Function.Injective hG.eigenvalues₀) : (A_kry G).det = 0 := by
  classical
  set hT := A_symm hG
  set lam := hT.eigenvalues finrank_euclideanSpace
  set S := Finset.univ.image lam
  have hS : S.card < n := by
    have h1 : S.card ≤ (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).card :=
      Finset.card_image_le
    have h2 : S.card ≠ (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).card := by
      intro h
      apply hni
      have := Finset.card_image_iff.mp h
      intro a b hab
      exact this (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b))
        hab
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  set p : Polynomial ℝ := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hp_deg : p.natDegree = S.card := Polynomial.natDegree_finset_prod_X_sub_C_eq_card S id
  have hp_monic : p.Monic := Polynomial.monic_prod_of_monic _ _ fun μ _ => Polynomial.monic_X_sub_C μ
  have hroot : ∀ k, p.eval (lam k) = 0 := by
    intro k
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem lam (Finset.mem_univ k)) (by simp)
  have haeval : Polynomial.aeval (Matrix.toEuclideanCLM (𝕜 := ℝ) G) p = 0 := by
    rw [A_diag (hT.eigenvectorBasis finrank_euclideanSpace)
      (Polynomial.aeval (Matrix.toEuclideanCLM (𝕜 := ℝ) G) p) (fun _ => 0) ?_]
    · simp
    · intro k
      rw [A_aeval_ev _ _ (lam k) (A_T_b hT finrank_euclideanSpace k), hroot, zero_smul]
  have hmat : Polynomial.aeval G p = 0 := by
    have := Polynomial.aeval_algHom_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) G p
    rw [haeval] at this
    exact (map_eq_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).injective).mp this.symm
  set c : Fin n → ℝ := fun d => p.coeff d
  have hc : c ≠ 0 := by
    intro h
    have := congrFun h ⟨S.card, hS⟩
    simp only [c, Pi.zero_apply] at this
    rw [← hp_deg, Polynomial.coeff_natDegree, hp_monic.leadingCoeff] at this
    exact one_ne_zero this
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, ?_⟩
  have h0 : (Polynomial.aeval G p) *ᵥ (fun _ => (1 : ℝ)) = 0 := by rw [hmat, Matrix.zero_mulVec]
  rw [Polynomial.aeval_eq_sum_range' (hp_deg ▸ hS)] at h0
  funext i
  have := congrFun h0 i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at this
  simp only [Matrix.mulVec, dotProduct, A_kry, Matrix.of_apply, c, Pi.zero_apply]
  rw [← this, ← Fin.sum_univ_eq_sum_range (fun d => p.coeff d * (G ^ d *ᵥ fun _ => (1 : ℝ)) i) n]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.mulVec, dotProduct]; ring

lemma A_finrank_gap {n : ℕ} (hn2 : 2 ≤ n) (G : Mat n) (hG : G.IsHermitian)
    (hgap : hG.eigenvalues₀ ⟨n / 2, by simp; omega⟩ <
      hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩) :
    finrank ℝ (topHalf n G) = n / 2 := by
  classical
  rw [A_topHalf_eq hn2 G hG, A_W_finrank]
  have : (Finset.univ.filter fun j => hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ ≤
      (A_symm hG).eigenvalues finrank_euclideanSpace j) =
      Finset.Iio (⟨n / 2, by simp; omega⟩ : Fin (Fintype.card (Fin n))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h
      by_contra hj
      push Not at hj
      have h2 : hG.eigenvalues₀ j ≤ hG.eigenvalues₀ ⟨n / 2, by simp; omega⟩ :=
        hG.eigenvalues₀_antitone hj
      have h3 : hG.eigenvalues₀ ⟨n / 2 - 1, by simp; omega⟩ ≤ hG.eigenvalues₀ j := h
      linarith
    · intro h
      apply hG.eigenvalues₀_antitone
      rw [Fin.le_def]; rw [Fin.lt_def] at h; simp only at h ⊢; omega
  rw [this, Fin.card_Iio]

lemma A_symOfRaw_herm {n : ℕ} (g : Fin n → Fin n → ℝ) : (symOfRaw n g).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [symOfRaw, star_trivial]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h : i < j
    · have : ¬ j < i := lt_asymm h
      simp [hij, Ne.symm hij, h, this]
    · have : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hij)
      simp [hij, Ne.symm hij, h, this]

theorem A_ae_finrank_topHalf (n : ℕ) (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᵐ G ∂(goe n), Module.finrank ℝ (topHalf n G) = n / 2 := by
  have hgood : ∀ G : Mat n, G.IsHermitian → (A_kry G).det ≠ 0 →
      finrank ℝ (topHalf n G) = n / 2 := by
    intro G hG hdet
    apply A_finrank_gap hn2 G hG
    have hle : (⟨n / 2 - 1, by simp; omega⟩ : Fin (Fintype.card (Fin n))) ≤ ⟨n / 2, by simp; omega⟩ := by
      rw [Fin.le_def]; simp only; omega
    rcases (hG.eigenvalues₀_antitone hle).lt_or_eq with h | h
    · exact h
    · exfalso; apply hdet; apply A_kry_det_eq_zero G hG
      intro hinj
      have := hinj h
      rw [Fin.ext_iff] at this; simp only at this; omega
  have hcont : Continuous (fun G : Mat n => (A_kry G).det) := by
    unfold A_kry
    fun_prop
  have hmeasS : MeasurableSet {G : Mat n | G.IsHermitian ∧ (A_kry G).det ≠ 0} :=
    (A_measSet_herm n).inter (A_ms_ne hcont.measurable)
  have hν : ∀ s : Set ℝ, s.Finite → gaussianReal 0 1 s = 0 := fun s hs =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero (hs.measure_zero volume)
  have hae : ∀ᵐ G ∂(goe n), G.IsHermitian ∧ (A_kry G).det ≠ 0 := by
    unfold goe
    rw [ae_map_iff (measurable_symOfRaw n).aemeasurable hmeasS]
    have h1 := A_Z' (gaussianReal 0 1) hν (A_Psym n) (A_Psym_ne n)
    have hunc : Measurable (Function.uncurry : (Fin n → Fin n → ℝ) → Fin n × Fin n → ℝ) :=
      (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable
    rw [← A_raw_map, ae_map_iff hunc.aemeasurable
      (A_ms_ne (MvPolynomial.continuous_eval _).measurable)] at h1
    filter_upwards [h1] with g hg
    refine ⟨A_symOfRaw_herm g, ?_⟩
    rw [← A_eval_Psym]; exact hg
  filter_upwards [hae] with G hG
  exact hgood G hG.1 hG.2

end A_null



theorem measurable_topHalf (n : ℕ) : Measurable (topHalf n) := A_measurable_topHalf n

theorem topHalf_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) :
    topHalf n (conjU U G) = (topHalf n G).map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) :=
  A_topHalf_conjU U G

theorem ae_finrank_topHalf (n : ℕ) (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ᵐ G ∂(goe n), Module.finrank ℝ (topHalf n G) = n / 2 :=
  A_ae_finrank_topHalf n hn hn2

theorem topHalf_spec {n : ℕ} (hn2 : 2 ≤ n) (G : Mat n) (hG : G.IsHermitian) :
    (∀ v ∈ topHalf n G, Matrix.toEuclideanLin G v ∈ topHalf n G) ∧
    ∃ c : ℝ, (∀ v ∈ topHalf n G, c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin G v)) ∧
      (∀ v ∈ (topHalf n G)ᗮ, inner ℝ v (Matrix.toEuclideanLin G v) ≤ c * ‖v‖ ^ 2) :=
  A_topHalf_spec hn2 G hG


-- ===== module C1 =====

section C1

lemma C1_norm_direction_le {n : ℕ} (y : Vec n) : ‖direction y‖ ≤ 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖y‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

lemma C1_reflForm_eq {n : ℕ} (H : Submodule ℝ (Vec n)) (x : Vec n) :
    reflForm n H x = 2 * ‖H.starProjection x‖ ^ 2 - ‖x‖ ^ 2 := by
  unfold reflForm
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have : inner ℝ x (H.starProjection x) = ‖H.starProjection x‖ ^ 2 := by
    have := H.re_inner_starProjection_eq_normSq x
    rw [real_inner_comm]
    simpa using this
  rw [this]

lemma C1_measurable_direction (n : ℕ) : Measurable (fun y : Vec n => direction y) := by
  unfold direction; fun_prop

lemma C1_continuous_reflForm2 (n : ℕ) :
    Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) := by
  have h : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact continuous_inner.comp (continuous_snd.prodMk ((h.const_smul (2:ℝ)).sub continuous_snd))

lemma C1_measurable_starProj (n : ℕ) :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma C1_tH_mem (n : ℕ) (H : Submodule ℝ (Vec n)) (y : Vec n) :
    tH n H y ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold tH
  rw [C1_reflForm_eq]
  have h1 := C1_norm_direction_le y
  have h2 := H.norm_starProjection_apply_le (direction y)
  have h3 : 0 ≤ ‖H.starProjection (direction y)‖ := norm_nonneg _
  have h4 : 0 ≤ ‖direction y‖ := norm_nonneg _
  constructor <;> nlinarith

lemma C1_measurable_tH (n : ℕ) (H : Submodule ℝ (Vec n)) : Measurable (tH n H) := by
  have hm : Measurable (fun y : Vec n => (H.starProjection, direction y)) :=
    measurable_const.prodMk (C1_measurable_direction n)
  have heq : tH n H =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun y : Vec n => (H.starProjection, direction y)) := by
    funext p; rfl
  rw [heq]
  exact (C1_continuous_reflForm2 n).measurable.comp hm

lemma C1_H0_li (n : ℕ) : LinearIndependent ℝ (fun i : Fin (n / 2) =>
    EuclideanSpace.single (⟨i.1, by have := i.2; omega⟩ : Fin n) (1 : ℝ)) := by
  have h := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).comp
    (fun i : Fin (n / 2) => (⟨i.1, by have := i.2; omega⟩ : Fin n))
    (fun a b hab => by ext; simpa using congrArg Fin.val hab)
  exact h.linearIndependent

lemma C1_finrank_H0 (n : ℕ) : Module.finrank ℝ (H0 n) = n / 2 := by
  unfold H0
  rw [finrank_span_eq_card (C1_H0_li n), Fintype.card_fin]

lemma C1_exists_U (n : ℕ) (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    ∃ U : Vec n ≃ₗᵢ[ℝ] Vec n, (H0 n).map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) = H := by
  have hr : Module.finrank ℝ (H0 n) = Module.finrank ℝ H := by rw [C1_finrank_H0, hH]
  let e : H0 n ≃ₗᵢ[ℝ] H :=
    (stdOrthonormalBasis ℝ (H0 n)).equiv (stdOrthonormalBasis ℝ H) (finCongr hr)
  let L : H0 n →ₗᵢ[ℝ] Vec n := H.subtypeₗᵢ.comp e.toLinearIsometry
  let U : Vec n ≃ₗᵢ[ℝ] Vec n := L.extend.toLinearIsometryEquiv rfl
  have hU : ∀ s : H0 n, U s = (e s : Vec n) := fun s => by
    simp only [U, LinearIsometry.coe_toLinearIsometryEquiv, LinearIsometry.extend_apply]
    rfl
  refine ⟨U, ?_⟩
  have hle : (H0 n).map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    have := hU ⟨x, hx⟩
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at this ⊢
    rw [this]; exact (e ⟨x, hx⟩).2
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearEquiv.finrank_map_eq, hr]

lemma C1_direction_U {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) :
    direction (U y) = U (direction y) := by
  unfold direction
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.map_smul]

lemma C1_tH_U {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (K : Submodule ℝ (Vec n)) (y : Vec n) :
    tH n (K.map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n)) (U y) = tH n K y := by
  unfold tH
  rw [C1_direction_U, C1_reflForm_eq, C1_reflForm_eq, LinearIsometryEquiv.norm_map]
  congr 3
  have := Submodule.starProjection_map_apply U K (U (direction y))
  rw [this, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]

lemma C1_lamN_pos (n : ℕ) (hn4 : 4 ≤ n) : 0 < lamN n := by
  unfold lamN
  have : (4:ℝ) ≤ n := by exact_mod_cast hn4
  exact div_pos (by linarith) (by norm_num)

lemma C1_lead_pos (n j : ℕ) (hn4 : 4 ≤ n) : 0 < lead n j := by
  have hl := C1_lamN_pos n hn4
  unfold lead
  exact div_pos (mul_pos (mul_pos (div_pos (add_pos_of_pos_of_nonneg hl (Nat.cast_nonneg j)) hl)
    (pow_pos two_pos _)) (ascPochhammer_pos _ _ hl)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

lemma C1_gauss_openPos (n : ℕ) : (gaussVec n).IsOpenPosMeasure := by
  have h1 : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold gaussVec
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective _)

lemma C1_tH_val (n : ℕ) (hn4 : 4 ≤ n) (s : ℝ) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    ∃ y : Vec n, y ≠ 0 ∧ tH n (H0 n) y = s := by
  set e0 : Vec n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1 with he0d
  set em : Vec n := EuclideanSpace.single (⟨n / 2, by omega⟩ : Fin n) 1 with hemd
  set a := Real.sqrt ((1 + s) / 2)
  set b := Real.sqrt ((1 - s) / 2)
  have ha : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith [hs.1])
  have hb : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith [hs.2])
  have he0 : e0 ∈ H0 n := Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
  have hem : em ∈ (H0 n)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hemd, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg]
      · simp
      · intro h; have := congrArg Fin.val h; simp at this; omega
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have he0n : ‖e0‖ = 1 := by rw [he0d, PiLp.norm_single, norm_one]
  have hemn : ‖em‖ = 1 := by rw [hemd, PiLp.norm_single, norm_one]
  have h0m : inner ℝ e0 em = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp hem e0 he0
  have hinner : inner ℝ (a • e0) (b • em) = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, h0m, mul_zero, mul_zero]
  set y := a • e0 + b • em with hyd
  have hnorm : ‖y‖ = 1 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
    rw [norm_smul, norm_smul, he0n, hemn, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul_abs_self, abs_mul_abs_self] at h
    have h1 : ‖y‖ * ‖y‖ = 1 := by rw [hyd, h, ← sq, ← sq, ha, hb]; ring
    nlinarith [norm_nonneg y]
  have hP : (H0 n).starProjection y = a • e0 := by
    rw [hyd, map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr he0,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hem, smul_zero, add_zero]
  refine ⟨y, fun h => by rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm, ?_⟩
  have hd : direction y = y := by unfold direction; rw [hnorm, inv_one, one_smul]
  unfold tH
  rw [hd, C1_reflForm_eq, hP, hnorm, norm_smul, he0n, mul_one, Real.norm_eq_abs, sq_abs, ha]
  ring

lemma C1_continuousOn_tH (n : ℕ) (H : Submodule ℝ (Vec n)) :
    ContinuousOn (tH n H) {y | y ≠ 0} := by
  have hdir : ContinuousOn (fun y : Vec n => direction y) {y | y ≠ 0} := by
    unfold direction
    exact (continuousOn_id.norm.inv₀ (fun y hy => norm_ne_zero_iff.mpr hy)).smul continuousOn_id
  have heq : tH n H =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun y : Vec n => (H.starProjection, direction y)) := by
    funext p; rfl
  rw [heq]
  exact (C1_continuous_reflForm2 n).comp_continuousOn (continuousOn_const.prodMk hdir)

lemma C1_poly_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) (hT1 : ∀ ω, T ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Ω → ℝ) (hg : Integrable g μ) (h : ∀ i : ℕ, ∫ ω, g ω * T ω ^ i ∂μ = 0)
    (p : Polynomial ℝ) : ∫ ω, g ω * p.eval (T ω) ∂μ = 0 := by
  have hi : ∀ i : ℕ, Integrable (fun ω => g ω * T ω ^ i) μ := fun i =>
    hg.mul_bdd (hT.pow_const i).aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hT1 ω)))
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => by
    simpa only [mul_left_comm] using (hi i).const_mul (p.coeff i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp_rw [mul_left_comm (g _)]
  rw [integral_const_mul, h i, mul_zero]

lemma C1_cont_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) (hT1 : ∀ ω, T ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Ω → ℝ) (hg : Integrable g μ) (h : ∀ i : ℕ, ∫ ω, g ω * T ω ^ i ∂μ = 0)
    (f : ℝ → ℝ) (hf : Continuous f) : ∫ ω, g ω * f (T ω) ∂μ = 0 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hint : Integrable (fun ω => g ω * f (T ω)) μ :=
    hg.mul_bdd (hf.measurable.comp hT).aestronglyMeasurable (ae_of_all _ fun ω => hB _ (hT1 ω))
  set K := ∫ ω, ‖g ω‖ ∂μ with hK
  have hK0 : 0 ≤ K := integral_nonneg fun ω => norm_nonneg _
  have key : ∀ ε > 0, |∫ ω, g ω * f (T ω) ∂μ| ≤ ε * K := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hε
    have hpi : Integrable (fun ω => g ω * p.eval (T ω)) μ := by
      obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (p.continuous (R := ℝ)).continuousOn
      exact hg.mul_bdd ((p.continuous (R := ℝ)).measurable.comp hT).aestronglyMeasurable
        (ae_of_all _ fun ω => hB' _ (hT1 ω))
    have : ∫ ω, g ω * f (T ω) ∂μ = ∫ ω, g ω * (f (T ω) - p.eval (T ω)) ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub hint hpi, C1_poly_moment μ T hT hT1 g hg h p, sub_zero]
    rw [this, ← Real.norm_eq_abs, hK, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hg.norm).const_mul ε) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp _ (hT1 ω)).le
  have h0 : |∫ ω, g ω * f (T ω) ∂μ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / (K + 1)) (div_pos hε (by linarith))
    have h2 : ε / (K + 1) * K ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  exact abs_nonpos_iff.mp h0

lemma C1_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) (g : Ω → ℝ) (hgm : Measurable g) (hg : Integrable g μ)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (B : ℝ) (hB : ∀ s, ‖φ s‖ ≤ B) :
    ∫ s, φ s ∂((μ.withDensity (fun ω => ((g ω).toNNReal : ENNReal))).map T) -
      ∫ s, φ s ∂((μ.withDensity (fun ω => ((-g ω).toNNReal : ENNReal))).map T) =
      ∫ ω, g ω * φ (T ω) ∂μ := by
  rw [integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hgm.real_toNNReal,
    integral_withDensity_eq_integral_smul (f := fun ω => (-g ω).toNNReal) hgm.neg.real_toNNReal]
  have hφT : Measurable (fun ω => φ (T ω)) := hφ.comp hT
  have i1 : Integrable (fun ω => ((g ω).toNNReal : ℝ) * φ (T ω)) μ :=
    (hg.pos_part).mul_bdd hφT.aestronglyMeasurable (ae_of_all _ fun ω => hB _)
  have i2 : Integrable (fun ω => ((-g ω).toNNReal : ℝ) * φ (T ω)) μ :=
    (hg.neg.pos_part).mul_bdd hφT.aestronglyMeasurable (ae_of_all _ fun ω => hB _)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [← integral_sub i1 i2]
  congr 1; funext ω
  rw [← sub_mul, Real.coe_toNNReal', Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]

lemma C1_ext_moments_meas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) (hT1 : ∀ ω, T ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Ω → ℝ) (hgm : Measurable g) (hg : Integrable g μ)
    (h : ∀ i : ℕ, ∫ ω, g ω * T ω ^ i ∂μ = 0)
    (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ) (hwC : ∀ s, |w s| ≤ C) :
    ∫ ω, g ω * w (T ω) ∂μ = 0 := by
  have h1 : IsFiniteMeasure (μ.withDensity (fun ω => ((g ω).toNNReal : ENNReal))) :=
    isFiniteMeasure_withDensity_ofReal hg.2
  have h2 : IsFiniteMeasure (μ.withDensity (fun ω => ((-g ω).toNNReal : ENNReal))) :=
    isFiniteMeasure_withDensity_ofReal hg.neg.2
  have heq : (μ.withDensity (fun ω => ((g ω).toNNReal : ENNReal))).map T =
      (μ.withDensity (fun ω => ((-g ω).toNNReal : ENNReal))).map T := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have := C1_split μ T hT g hgm hg f f.continuous.measurable ‖f‖ (fun s => f.norm_coe_le_norm s)
    rw [C1_cont_moment μ T hT hT1 g hg h f f.continuous] at this
    linarith
  rw [← C1_split μ T hT g hgm hg w hw C (fun s => by rw [Real.norm_eq_abs]; exact hwC s), heq,
    sub_self]

end C1

theorem tH_mem (n : ℕ) (H : Submodule ℝ (Vec n)) (y : Vec n) : tH n H y ∈ Set.Icc (-1 : ℝ) 1 := by
  exact C1_tH_mem n H y

theorem measurable_tH_pair (n : ℕ) :
    Measurable (fun p : Vec n × Mat n => tH n (topHalf n p.2) p.1) := by
  have hm : Measurable (fun p : Vec n × Mat n =>
      ((topHalf n p.2).starProjection, direction p.1)) :=
    ((C1_measurable_starProj n).comp ((measurable_topHalf n).comp measurable_snd)).prodMk
      ((C1_measurable_direction n).comp measurable_fst)
  have heq : (fun p : Vec n × Mat n => tH n (topHalf n p.2) p.1) =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun p : Vec n × Mat n => ((topHalf n p.2).starProjection, direction p.1)) := by
    funext p; rfl
  rw [heq]
  exact (C1_continuous_reflForm2 n).measurable.comp hm

theorem measurable_tH (n : ℕ) (H : Submodule ℝ (Vec n)) : Measurable (tH n H) := by
  exact C1_measurable_tH n H

theorem kap_poly (n j : ℕ) (hn4 : 4 ≤ n) :
    ∃ q : Polynomial ℝ, q.natDegree = j ∧ q.coeff j = lead n j ∧ ∀ s, kap n j s = q.eval s := by
  have hl := C1_lamN_pos n hn4
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨Polynomial.C 1, by simp, ?_, fun s => by simp [kap]⟩
    simp [lead]
    field_simp
  · set c : ℕ → ℝ := fun i => (lamN n + j) / lamN n * ((-1 : ℝ) ^ i *
      (ascPochhammer ℝ (j - i)).eval (lamN n) /
      ((i.factorial : ℝ) * ((j - 2 * i).factorial : ℝ)) * 2 ^ (j - 2 * i)) with hc
    set q : Polynomial ℝ := ∑ i ∈ Finset.range (j / 2 + 1),
      Polynomial.C (c i) * Polynomial.X ^ (j - 2 * i) with hq
    have hcoeff : q.coeff j = c 0 := by
      simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; rw [if_neg]; omega
      · intro h; simp at h
    have hc0 : c 0 = lead n j := by simp [hc, lead]; ring
    have hdeg : q.natDegree ≤ j := Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _))
    refine ⟨q, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg
      (by rw [hcoeff, hc0]; exact (C1_lead_pos n j hn4).ne'), by rw [hcoeff, hc0], fun s => ?_⟩
    simp only [kap, if_neg hj.ne', gegenbauer, hq, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum, hc, mul_pow]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem lead_pos (n j : ℕ) (hn4 : 4 ≤ n) : 0 < lead n j := by
  exact C1_lead_pos n j hn4

theorem law_tH (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) :
    (gaussVec n).map (tH n H) = (gaussVec n).map (tH n (H0 n)) := by
  obtain ⟨U, hU⟩ := C1_exists_U n H hH
  have hg : (gaussVec n).map U = gaussVec n := by unfold gaussVec; exact stdGaussian_map U
  conv_lhs => rw [← hg]
  rw [Measure.map_map (C1_measurable_tH n H) U.continuous.measurable]
  congr 1
  funext y
  simp only [Function.comp_apply, ← hU, C1_tH_U]

theorem Nk_pos (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (j : ℕ) : 0 < Nk n j := by
  obtain ⟨q, hqd, hqc, hq⟩ := kap_poly n j hn4
  have hq0 : q ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hqc; exact (C1_lead_pos n j hn4).ne' hqc.symm
  have hkc : Continuous (kap n j) := by
    have : kap n j = fun s => q.eval s := funext hq
    rw [this]; exact q.continuous
  obtain ⟨s0, hs0, hs0q⟩ : ∃ s0 ∈ Set.Icc (-1:ℝ) 1, kap n j s0 ≠ 0 := by
    obtain ⟨s0, hs0, hnot⟩ :=
      (Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).exists_notMem_finset q.roots.toFinset
    refine ⟨s0, hs0, ?_⟩
    rw [hq]; intro h; apply hnot
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]; exact h
  obtain ⟨y0, hy0, hty0⟩ := C1_tH_val n hn4 s0 hs0
  have hO : IsOpen ({y : Vec n | y ≠ 0} ∩ tH n (H0 n) ⁻¹' {s | kap n j s ≠ 0}) :=
    (C1_continuousOn_tH n (H0 n)).isOpen_inter_preimage isOpen_ne
      (isOpen_ne_fun hkc continuous_const)
  have hmem : y0 ∈ {y : Vec n | y ≠ 0} ∩ tH n (H0 n) ⁻¹' {s | kap n j s ≠ 0} :=
    ⟨hy0, by simp only [Set.mem_preimage, Set.mem_ofPred_eq, hty0]; exact hs0q⟩
  have := C1_gauss_openPos n
  have hpos := hO.measure_pos (gaussVec n) ⟨y0, hmem⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hkc.pow 2).continuousOn
  have hfm : Measurable (fun y : Vec n => kap n j (tH n (H0 n) y) ^ 2) :=
    (hkc.pow 2).measurable.comp (C1_measurable_tH n _)
  have hfi : Integrable (fun y : Vec n => kap n j (tH n (H0 n) y) ^ 2) (gaussVec n) :=
    Integrable.of_bound hfm.aestronglyMeasurable B
      (ae_of_all _ fun y => hB _ (C1_tH_mem n (H0 n) y))
  show 0 < ∫ y, kap n j (tH n (H0 n) y) ^ 2 ∂(gaussVec n)
  refine (integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _) hfi).mpr
    (hpos.trans_le (measure_mono ?_))
  rintro y ⟨_, hy⟩
  exact pow_ne_zero 2 hy

theorem ext_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → ℝ) (hT : Measurable T) (hT1 : ∀ ω, T ω ∈ Set.Icc (-1 : ℝ) 1)
    (g : Ω → ℝ) (hg : Integrable g μ) (h : ∀ i : ℕ, ∫ ω, g ω * T ω ^ i ∂μ = 0)
    (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ) (hwC : ∀ s, |w s| ≤ C) :
    ∫ ω, g ω * w (T ω) ∂μ = 0 := by
  have hgg : g =ᵐ[μ] hg.1.mk g := hg.1.ae_eq_mk
  have hg'm : Measurable (hg.1.mk g) := hg.1.stronglyMeasurable_mk.measurable
  have hg' : Integrable (hg.1.mk g) μ := hg.congr hgg
  have hcongr : ∀ F : Ω → ℝ, ∫ ω, g ω * F ω ∂μ = ∫ ω, hg.1.mk g ω * F ω ∂μ := fun F =>
    integral_congr_ae (hgg.mono fun ω hω => by simp only [hω])
  rw [hcongr (fun ω => w (T ω))]
  exact C1_ext_moments_meas μ T hT hT1 _ hg'm hg'
    (fun i => by rw [← hcongr (fun ω => T ω ^ i)]; exact h i) w hw C hwC


-- ===== module B =====

section B

open Complex

instance B_borelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

variable {n : ℕ}

/-- Frobenius pairing. -/
def B_fr (X Y : Mat n) : ℝ := ∑ a, ∑ b, X a b * Y a b

lemma B_sum_tri (f : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, f a b =
      ∑ a, ∑ b, (if a < b then f a b + f b a else if a = b then f a b else 0) := by
  have h1 : ∀ a b, f a b = (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ a, ∑ b, (if b < a then f a b else 0) = ∑ a, ∑ b, (if a < b then f b a else 0) :=
    Finset.sum_comm
  have h3 : ∀ a b, (if a < b then f a b + f b a else if a = b then f a b else 0) =
      (if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if a < b then f b a else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
  simp_rw [h3]
  calc ∑ a, ∑ b, f a b = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if a = b then f a b else 0) +
      (if b < a then f a b else 0)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
    _ = _ := by simp only [Finset.sum_add_distrib, h2]

noncomputable def B_cc (T : Mat n) (a b : Fin n) : ℝ :=
  if a < b then T a b + T b a else if a = b then Real.sqrt 2 * T a b else 0

lemma B_fr_symOfRaw (T : Mat n) (g : Fin n → Fin n → ℝ) :
    B_fr (symOfRaw n g) T = ∑ a, ∑ b, B_cc T a b * g a b := by
  unfold B_fr
  rw [B_sum_tri]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [B_cc, symOfRaw, h, h.ne, h.ne', not_lt.2 h.le]; ring
  · subst h; simp [B_cc, symOfRaw]; ring
  · simp [B_cc, h.ne', not_lt.2 h.le]

lemma B_sum_cc_sq (T : Mat n) :
    ∑ a, ∑ b, B_cc T a b ^ 2 = B_fr (T + T.transpose) (T + T.transpose) / 2 := by
  unfold B_fr
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [B_sum_tri (fun a b => (T + T.transpose) a b * (T + T.transpose) a b / 2)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [B_cc, h]; ring
  · subst h; simp [B_cc]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [B_cc, h.ne', not_lt.2 h.le]

lemma B_charFun_gauss01 (c : ℝ) :
    ∫ x, cexp ((c * x : ℝ) * I) ∂(gaussianReal 0 1) = cexp (-(c ^ 2 : ℝ) / 2) := by
  have := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at this
  push_cast at this ⊢
  rw [this]; congr 1; ring

lemma B_measurable_frexp (T : Mat n) :
    Measurable (fun M : Mat n => cexp ((B_fr M T : ℂ) * I)) := by
  apply Continuous.measurable; unfold B_fr; fun_prop

lemma B_goe_char (T : Mat n) :
    ∫ M, cexp ((B_fr M T : ℂ) * I) ∂(goe n) =
      cexp (-(B_fr (T + T.transpose) (T + T.transpose) : ℂ) / 4) := by
  unfold goe
  rw [integral_map (measurable_symOfRaw n).aemeasurable (B_measurable_frexp T).aestronglyMeasurable]
  simp_rw [B_fr_symOfRaw, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun a (ga : Fin n → ℝ) => ∏ b, cexp ((B_cc T a b * ga b : ℝ) * I))]
  have hin : ∀ a, ∫ ga : Fin n → ℝ, ∏ b, cexp ((B_cc T a b * ga b : ℝ) * I)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = ∏ b, cexp (-(B_cc T a b ^ 2 : ℝ) / 2) := by
    intro a
    rw [integral_fintype_prod_eq_prod (fun b (x : ℝ) => cexp ((B_cc T a b * x : ℝ) * I))]
    simp_rw [B_charFun_gauss01]
  simp_rw [hin, ← Complex.exp_sum]
  congr 1
  have hfr : (B_fr (T + T.transpose) (T + T.transpose) : ℂ) =
      2 * ∑ a, ∑ b, ((B_cc T a b : ℂ)) ^ 2 := by
    have := B_sum_cc_sq T
    have h' : B_fr (T + T.transpose) (T + T.transpose) = 2 * ∑ a, ∑ b, B_cc T a b ^ 2 := by
      rw [this]; ring
    rw [h']; push_cast; ring
  rw [hfr, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; ring

noncomputable def B_flat (M : Mat n) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

def B_unflat (t : EuclideanSpace ℝ (Fin n × Fin n)) : Mat n := fun a b => t (a, b)

lemma B_inner_flat (M : Mat n) (t : EuclideanSpace ℝ (Fin n × Fin n)) :
    inner ℝ (B_flat M) t = B_fr M (B_unflat t) := by
  simp [B_flat, B_unflat, B_fr, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

lemma B_mat_ext (μ ν : Measure (Mat n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ T : Mat n, ∫ M, cexp ((B_fr M T : ℂ) * I) ∂μ = ∫ M, cexp ((B_fr M T : ℂ) * I) ∂ν) :
    μ = ν := by
  have hf : Measurable (B_flat (n := n)) := by unfold B_flat; fun_prop
  have hu : Measurable (B_unflat (n := n)) := by unfold B_unflat; fun_prop
  have key : μ.map B_flat = ν.map B_flat := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, charFun_apply, integral_map hf.aemeasurable (by fun_prop),
      integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [B_inner_flat]
    exact h _
  have hid : B_unflat ∘ B_flat = (id : Mat n → Mat n) := funext fun M => rfl
  calc μ = (μ.map B_flat).map B_unflat := by rw [Measure.map_map hu hf, hid, Measure.map_id]
    _ = (ν.map B_flat).map B_unflat := by rw [key]
    _ = ν := by rw [Measure.map_map hu hf, hid, Measure.map_id]

/-- matrix of an isometry -/
noncomputable def B_O (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Mat n :=
  Matrix.of fun i a => U (EuclideanSpace.single a 1) i

lemma B_coord (v : Vec n) (i : Fin n) : v i = inner ℝ (EuclideanSpace.single i (1:ℝ)) v := by
  simp [EuclideanSpace.inner_single_left]

lemma B_inner_eq (x y : Vec n) : inner ℝ x y = ∑ a, x a * y a := by
  simp [PiLp.inner_apply, mul_comm]

lemma B_Usymm_single (U : Vec n ≃ₗᵢ[ℝ] Vec n) (i a : Fin n) :
    U.symm (EuclideanSpace.single i 1) a = B_O U i a := by
  rw [B_coord, ← U.inner_map_eq_flip, real_inner_comm, ← B_coord]; rfl

lemma B_U_apply (U : Vec n ≃ₗᵢ[ℝ] Vec n) (v : Vec n) (i : Fin n) :
    U v i = ∑ a, B_O U i a * v a := by
  rw [B_coord, show inner ℝ (EuclideanSpace.single i (1:ℝ)) (U v) =
      inner ℝ (U.symm (EuclideanSpace.single i 1)) v by
    rw [U.symm.inner_map_eq_flip, U.symm_symm], B_inner_eq]
  simp_rw [B_Usymm_single]

lemma B_Usymm_apply (U : Vec n ≃ₗᵢ[ℝ] Vec n) (v : Vec n) (i : Fin n) :
    U.symm v i = ∑ a, B_O U a i * v a := by
  rw [B_coord, ← U.inner_map_eq_flip, B_inner_eq]
  rfl

lemma B_conjU_eq (U : Vec n ≃ₗᵢ[ℝ] Vec n) (G : Mat n) :
    conjU U G = B_O U * G * (B_O U).transpose := by
  ext i j
  have hw : ∀ c, (U.symm (EuclideanSpace.single j (1:ℝ))) c = B_O U j c := B_Usymm_single U j
  have hG : ∀ (v : Vec n) (a : Fin n), (Matrix.toEuclideanLin G v) a = ∑ c, G a c * v c := by
    intro v a; rfl
  rw [conjU, Matrix.of_apply, B_U_apply]
  simp only [hG, hw, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

lemma B_OtO (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (B_O U).transpose * B_O U = 1 := by
  ext i j
  have h := U.inner_map_map (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j 1)
  rw [B_inner_eq, EuclideanSpace.inner_single_left] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, B_O, Matrix.of_apply, h]
  simp [Matrix.one_apply]

lemma B_OOt (U : Vec n ≃ₗᵢ[ℝ] Vec n) : B_O U * (B_O U).transpose = 1 :=
  mul_eq_one_comm.mp (B_OtO U)

lemma B_fr_trace (X Y : Mat n) : B_fr X Y = (X.transpose * Y).trace := by
  simp only [B_fr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm



/-- action of an isometry on pairs `(x, H)` -/
noncomputable def B_act (V : Vec n ≃ₗᵢ[ℝ] Vec n) (z : Vec n × Submodule ℝ (Vec n)) :
    Vec n × Submodule ℝ (Vec n) :=
  (V z.1, z.2.map (V.toLinearEquiv : Vec n →ₗ[ℝ] Vec n))

noncomputable def B_e (n i : ℕ) : Vec n :=
  if h : i < n then EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ) else 0

/-- reference unit vector with `reflForm (H0) = s` -/
noncomputable def B_xs (n : ℕ) (s : ℝ) : Vec n :=
  Real.sqrt ((1 + s) / 2) • B_e n 0 + Real.sqrt ((1 - s) / 2) • B_e n (n / 2)

/-- an orthonormal basis of `K` whose first vector is along `u ∈ K` -/
lemma B_onb (K : Submodule ℝ (Vec n)) (m : ℕ) (hK : Module.finrank ℝ K = m) (hm : 0 < m)
    (u : Vec n) (hu : u ∈ K) :
    ∃ b : OrthonormalBasis (Fin m) ℝ K, ‖u‖ • ((b ⟨0, hm⟩ : K) : Vec n) = u := by
  by_cases h0 : u = 0
  · have hv : Orthonormal ℝ ((∅ : Set (Fin m)).domRestrict (fun _ => (0 : K))) :=
      ⟨fun i => i.2.elim, fun i => i.2.elim⟩
    obtain ⟨b, -⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hK)
    exact ⟨b, by simp [h0]⟩
  · have hn0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hmem : ‖u‖⁻¹ • u ∈ K := K.smul_mem _ hu
    let v : Fin m → K := fun _ => ⟨‖u‖⁻¹ • u, hmem⟩
    have hv : Orthonormal ℝ (({⟨0, hm⟩} : Set (Fin m)).domRestrict v) := by
      constructor
      · intro i
        simp only [Set.domRestrict, v, Submodule.coe_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hn0
      · intro i j hij
        exfalso; apply hij
        exact Subtype.ext ((Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm)
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hK)
    refine ⟨b, ?_⟩
    rw [hb _ rfl]
    simp only [v, smul_smul, mul_inv_cancel₀ hn0, one_smul]

lemma B_trans (hn : Even n) (hn4 : 4 ≤ n) (x : Vec n) (hx : ‖x‖ = 1)
    (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) :
    ∃ V : Vec n ≃ₗᵢ[ℝ] Vec n, B_act V (B_xs n (reflForm n H x), H0 n) = (x, H) := by
  set m := n / 2 with hm_def
  have hnm : n = m + m := by obtain ⟨k, hk⟩ := hn; omega
  have hm : 0 < m := by omega
  have hH' : Module.finrank ℝ Hᗮ = m := by
    have := Submodule.finrank_add_finrank_orthogonal H
    rw [finrank_euclideanSpace_fin, hH] at this; omega
  set h := H.starProjection x with hh
  set h' := x - h with hh'
  have hhm : h ∈ H := H.starProjection_apply_mem x
  have hh'm : h' ∈ Hᗮ := H.sub_starProjection_mem_orthogonal x
  obtain ⟨bH, hbH⟩ := B_onb H m hH hm h hhm
  obtain ⟨bK, hbK⟩ := B_onb Hᗮ m hH' hm h' hh'm
  let v : Fin n → Vec n := fun i =>
    if hi : i.1 < m then (bH ⟨i.1, hi⟩ : Vec n) else (bK ⟨i.1 - m, by omega⟩ : Vec n)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have oH := orthonormal_iff_ite.mp bH.orthonormal
    have oK := orthonormal_iff_ite.mp bK.orthonormal
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [v, dif_pos hi, dif_pos hj, ← Submodule.coe_inner, oH]
      congr 1; simp [Fin.ext_iff]
    · simp only [v, dif_pos hi, dif_neg hj]
      rw [Submodule.inner_right_of_mem_orthogonal (bH _).2 (bK _).2]
      rw [if_neg]; intro e; rw [e] at hi; exact hj hi
    · simp only [v, dif_neg hi, dif_pos hj]
      rw [Submodule.inner_left_of_mem_orthogonal (bH _).2 (bK _).2]
      rw [if_neg]; intro e; rw [e] at hi; exact hi hj
    · simp only [v, dif_neg hi, dif_neg hj, ← Submodule.coe_inner, oK]
      congr 1; simp only [Fin.ext_iff, eq_iff_iff]; omega
  obtain ⟨b, hb⟩ := (hv.comp _ Subtype.val_injective :
      Orthonormal ℝ ((Set.univ : Set (Fin n)).domRestrict v)).exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  let V := (EuclideanSpace.basisFun (Fin n) ℝ).equiv b (Equiv.refl _)
  have hVe : ∀ i : Fin n, V (EuclideanSpace.single i 1) = v i := by
    intro i
    rw [← EuclideanSpace.basisFun_apply, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply,
      hb i (Set.mem_univ _)]
  refine ⟨V, Prod.ext ?_ ?_⟩
  · -- the vector
    have e0 : V (B_e n 0) = (bH ⟨0, hm⟩ : Vec n) := by
      rw [B_e, dif_pos (by omega), hVe]; simp only [v, dif_pos hm]
    have em : V (B_e n m) = (bK ⟨0, hm⟩ : Vec n) := by
      rw [B_e, dif_pos (by omega), hVe]
      simp only [v, lt_irrefl, dif_neg, not_false_eq_true]
      congr 3; simp
    have hx2 : ‖h‖ ^ 2 + ‖h'‖ ^ 2 = 1 := by
      have := norm_add_sq_real h h'
      rw [Submodule.inner_right_of_mem_orthogonal hhm hh'm, show h + h' = x by simp [hh'], hx]
        at this
      linarith
    have hs : reflForm n H x = ‖h‖ ^ 2 - ‖h'‖ ^ 2 := by
      have hx' : x = h + h' := by simp [hh']
      have hi : inner ℝ h h' = 0 := Submodule.inner_right_of_mem_orthogonal hhm hh'm
      have hxh : inner ℝ x h = ‖h‖ ^ 2 := by
        have : inner ℝ x h = inner ℝ (h + h') h := by rw [← hx']
        rw [this, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, hi, add_zero]
      unfold reflForm
      rw [← hh, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, hxh]
      linarith
    have h1 : Real.sqrt ((1 + reflForm n H x) / 2) = ‖h‖ := by
      rw [hs, show (1 + (‖h‖ ^ 2 - ‖h'‖ ^ 2)) / 2 = ‖h‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]
    have h2 : Real.sqrt ((1 - reflForm n H x) / 2) = ‖h'‖ := by
      rw [hs, show (1 - (‖h‖ ^ 2 - ‖h'‖ ^ 2)) / 2 = ‖h'‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]
    show V (B_xs n (reflForm n H x)) = x
    rw [B_xs, map_add, map_smul, map_smul, e0, em, h1, h2, hbH, hbK, hh']
    abel
  · -- the subspace
    show (H0 n).map (V.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) = H
    rw [H0, Submodule.map_span, ← Set.range_comp]
    have hfun : ((V.toLinearEquiv : Vec n →ₗ[ℝ] Vec n) ∘ fun i : Fin (n / 2) =>
        EuclideanSpace.single (⟨i.1, by have := i.2; omega⟩ : Fin n) (1 : ℝ)) =
        (H.subtype : H →ₗ[ℝ] Vec n) ∘ (fun i => bH i) := by
      funext i
      simp only [Function.comp_apply]
      rw [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hVe]
      simp only [v]
      split_ifs with hc
      · rfl
      · exact absurd i.2 hc
    have hsp : Submodule.span ℝ (Set.range fun i => bH i) = ⊤ := by
      have := bH.toBasis.span_eq
      rwa [OrthonormalBasis.coe_toBasis] at this
    rw [hfun, Set.range_comp, ← Submodule.map_span, hsp, Submodule.map_subtype_top]



end B

theorem measurable_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable (conjU U) := by
  have : conjU U = fun G => B_O U * G * (B_O U).transpose := funext (B_conjU_eq U)
  rw [this]
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun c _ => Measurable.mul ?_ measurable_const
  refine Finset.measurable_sum _ fun a _ => Measurable.mul measurable_const ?_
  exact (measurable_pi_apply c).comp (measurable_pi_apply a)

theorem goe_map_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) : (goe n).map (conjU U) = goe n := by
  apply B_mat_ext
  intro T
  rw [integral_map (measurable_conjU U).aemeasurable (B_measurable_frexp T).aestronglyMeasurable]
  set O := B_O U
  have h1 : ∀ M, B_fr (conjU U M) T = B_fr M (O.transpose * T * O) := by
    intro M
    rw [B_conjU_eq, B_fr_trace, B_fr_trace]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (B_O U)]
    simp only [Matrix.mul_assoc]
    rfl
  simp_rw [h1]
  rw [B_goe_char, B_goe_char]
  congr 3
  have h2 : O.transpose * T * O + (O.transpose * T * O).transpose =
      O.transpose * (T + T.transpose) * O := by
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have key : ∀ X : Mat n, (O.transpose * X * O).trace = X.trace := by
    intro X; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, B_OOt, Matrix.one_mul]
  have h3 : ∀ S : Mat n, (O.transpose * S * O).transpose * (O.transpose * S * O) =
      O.transpose * (S.transpose * S) * O := by
    intro S
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc O O.transpose, B_OOt, Matrix.one_mul]
  rw [h2, B_fr_trace, B_fr_trace, h3, key]


section B2
variable {n : ℕ}

instance B_cstar (n : ℕ) : ContinuousStar (Vec n →L[ℝ] Vec n) :=
  ⟨by
    have h : (star : (Vec n →L[ℝ] Vec n) → (Vec n →L[ℝ] Vec n)) =
        fun f => ContinuousLinearMap.adjoint f := by
      funext f; exact ContinuousLinearMap.star_eq_adjoint f
    rw [h]; exact LinearIsometryEquiv.continuous _⟩

instance B_compact (n : ℕ) : CompactSpace (unitary (Vec n →L[ℝ] Vec n)) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun u hu => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [u.norm_map_of_mem_unitary hu x, one_mul])

/-- Haar probability measure on the orthogonal group. -/
noncomputable def B_nu (n : ℕ) : Measure (unitary (Vec n →L[ℝ] Vec n)) := Measure.haarMeasure ⊤

instance B_nu_prob (n : ℕ) : IsProbabilityMeasure (B_nu n) := by
  constructor
  show Measure.haarMeasure _ Set.univ = 1
  have := Measure.haarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (unitary (Vec n →L[ℝ] Vec n))))
  simpa using this

instance B_nu_inv (n : ℕ) : (B_nu n).IsMulLeftInvariant := by unfold B_nu; infer_instance

/-- isometry attached to a unitary -/
noncomputable abbrev B_rho (g : unitary (Vec n →L[ℝ] Vec n)) : Vec n ≃ₗᵢ[ℝ] Vec n :=
  Unitary.linearIsometryEquiv g

lemma B_rho_apply (g : unitary (Vec n →L[ℝ] Vec n)) (x : Vec n) :
    B_rho g x = (g : Vec n →L[ℝ] Vec n) x := rfl

lemma B_rho_inv_symm (g : unitary (Vec n →L[ℝ] Vec n)) : (B_rho g⁻¹).symm = B_rho g := by
  rw [← LinearIsometryEquiv.inv_def, B_rho, map_inv, inv_inv]

lemma B_measurable_sub {α : Type*} [MeasurableSpace α] (f : α → Submodule ℝ (Vec n))
    (hf : Measurable (fun a => (f a).starProjection)) : Measurable f := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hf ht

lemma B_measurable_starProj : Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma B_act_mul (V W : Vec n ≃ₗᵢ[ℝ] Vec n) (z : Vec n × Submodule ℝ (Vec n)) :
    B_act (V * W) z = B_act V (B_act W z) := by
  refine Prod.ext rfl ?_
  simp only [B_act]
  rw [← Submodule.map_comp]
  rfl

lemma B_act_fst (V : Vec n ≃ₗᵢ[ℝ] Vec n) (z : Vec n × Submodule ℝ (Vec n)) :
    (B_act V z).1 = V z.1 := rfl

lemma B_measurable_act :
    Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Submodule ℝ (Vec n)) =>
      B_act (B_rho q.1⁻¹) q.2) := by
  apply Measurable.prod
  · simp only [B_act_fst, B_rho_apply]
    have hc : Continuous (fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n =>
        ((q.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n) q.2) :=
      (continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).clm_apply continuous_snd
    have hm : Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n =>
        ((q.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n) q.2) := hc.measurable
    exact hm.comp (f := fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Submodule ℝ (Vec n)) =>
      (q.1, q.2.1)) (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · apply B_measurable_sub
    have heq : (fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Submodule ℝ (Vec n)) =>
        ((B_act (B_rho q.1⁻¹) q.2).2).starProjection) =
        (fun r : unitary (Vec n →L[ℝ] Vec n) × (Vec n →L[ℝ] Vec n) =>
          ((r.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n).comp
            (r.2.comp (r.1 : Vec n →L[ℝ] Vec n))) ∘
        (fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Submodule ℝ (Vec n)) =>
          (q.1, q.2.2.starProjection)) := by
      funext q
      ext1 x
      simp only [B_act, Function.comp_apply]
      rw [Submodule.starProjection_map_apply, B_rho_inv_symm]
      rfl
    rw [heq]
    have hc : Continuous (fun r : unitary (Vec n →L[ℝ] Vec n) × (Vec n →L[ℝ] Vec n) =>
          ((r.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n).comp
            (r.2.comp (r.1 : Vec n →L[ℝ] Vec n))) :=
      (continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).clm_comp
        (continuous_snd.clm_comp (continuous_subtype_val.comp continuous_fst))
    exact hc.measurable.comp (measurable_fst.prodMk
      (B_measurable_starProj.comp (measurable_snd.comp measurable_snd)))

/-- the Haar average `a(z) = ∫ 1_A(g⁻¹ z) dν(g)` -/
noncomputable def B_avg (A : Set (Vec n × Submodule ℝ (Vec n))) (z : Vec n × Submodule ℝ (Vec n)) :
    ℝ :=
  ∫ g, A.indicator (fun _ => (1 : ℝ)) (B_act (B_rho g⁻¹) z) ∂(B_nu n)

lemma B_measurable_avg (A : Set (Vec n × Submodule ℝ (Vec n))) (hA : MeasurableSet A) :
    Measurable (B_avg A) := by
  have hf : Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Submodule ℝ (Vec n)) =>
      A.indicator (fun _ => (1 : ℝ)) (B_act (B_rho q.1⁻¹) q.2)) :=
    (measurable_const.indicator hA).comp B_measurable_act
  exact (StronglyMeasurable.integral_prod_left (f := fun g z =>
    A.indicator (fun _ => (1 : ℝ)) (B_act (B_rho g⁻¹) z)) hf.stronglyMeasurable).measurable

lemma B_abs_avg (A : Set (Vec n × Submodule ℝ (Vec n))) (z : Vec n × Submodule ℝ (Vec n)) :
    |B_avg A z| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := B_nu n) (C := 1)
    (f := fun g => A.indicator (fun _ => (1 : ℝ)) (B_act (B_rho g⁻¹) z))
    (Filter.Eventually.of_forall fun g => by
      simp only [Set.indicator]; split_ifs <;> simp)
  simpa [B_avg] using this

lemma B_avg_inv (A : Set (Vec n × Submodule ℝ (Vec n))) (V : Vec n ≃ₗᵢ[ℝ] Vec n)
    (z : Vec n × Submodule ℝ (Vec n)) : B_avg A (B_act V z) = B_avg A z := by
  set u := (Unitary.linearIsometryEquiv (H := Vec n) (𝕜 := ℝ)).symm V
  have hu : B_rho u = V := MulEquiv.apply_symm_apply _ V
  have key : ∀ g : unitary (Vec n →L[ℝ] Vec n),
      B_act (B_rho g⁻¹) (B_act V z) = B_act (B_rho (u⁻¹ * g)⁻¹) z := by
    intro g
    rw [← hu, ← B_act_mul, mul_inv_rev, inv_inv, B_rho, B_rho, B_rho, map_mul]
  unfold B_avg
  simp_rw [key]
  exact integral_mul_left_eq_self
    (fun g => A.indicator (fun _ => (1 : ℝ)) (B_act (B_rho g⁻¹) z)) u⁻¹

lemma B_gauss_zero (hn : 1 ≤ n) : gaussVec n {0} = 0 := by
  set v : Vec n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) with hv
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (fun w : Vec n => w (⟨0, by omega⟩ : Fin n)) h
    simp [v] at this
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : ({0} : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    simp [hg, L]
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L =
      gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0

lemma B_ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ y ∂(gaussVec n), y ≠ 0 := by
  rw [ae_iff]
  simpa using B_gauss_zero hn

lemma B_measurable_direction : Measurable (fun y : Vec n => direction y) := by
  unfold direction; fun_prop

lemma B_direction_map (V : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) :
    direction (V y) = V (direction y) := by
  simp [direction, map_smul]

lemma B_norm_direction (y : Vec n) (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma B_gaussPair_map (V : Vec n ≃ₗᵢ[ℝ] Vec n) :
    (gaussPair n).map (fun p => (V p.1, conjU V p.2)) = gaussPair n := by
  have hg : (gaussVec n).map V = gaussVec n := by unfold gaussVec; exact stdGaussian_map V
  have := Measure.map_prod_map (gaussVec n) (goe n) V.continuous.measurable (measurable_conjU V)
  rw [hg, goe_map_conjU] at this
  exact this.symm

/-- Haar average of a function on vectors -/
noncomputable def B_bavg (g : Vec n → ℝ) (x : Vec n) : ℝ :=
  ∫ u, g (B_rho u⁻¹ x) ∂(B_nu n)

lemma B_bavg_inv (g : Vec n → ℝ) (V : Vec n ≃ₗᵢ[ℝ] Vec n) (x : Vec n) :
    B_bavg g (V x) = B_bavg g x := by
  set u := (Unitary.linearIsometryEquiv (H := Vec n) (𝕜 := ℝ)).symm V
  have hu : B_rho u = V := MulEquiv.apply_symm_apply _ V
  have key : ∀ g' : unitary (Vec n →L[ℝ] Vec n), B_rho g'⁻¹ (V x) = B_rho (u⁻¹ * g')⁻¹ x := by
    intro g'
    rw [← hu, mul_inv_rev, inv_inv, B_rho, B_rho, B_rho, map_mul]
    rfl
  unfold B_bavg
  simp_rw [key]
  exact integral_mul_left_eq_self (fun g' => g (B_rho g'⁻¹ x)) u⁻¹

lemma B_bavg_sphere (hn : 1 ≤ n) (g : Vec n → ℝ) (x : Vec n) (hx : ‖x‖ = 1) :
    B_bavg g x = B_bavg g (B_e n 0) := by
  have he : ‖B_e n 0‖ = ‖x‖ := by
    rw [hx, B_e, dif_pos (by omega)]; simp
  rw [← Submodule.reflection_sub he, B_bavg_inv]

lemma B_radial_core (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hφi : Integrable (fun y : Vec n => φ ‖y‖) (gaussVec n))
    (g : Vec n → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    ∫ y, φ ‖y‖ * g (direction y) ∂(gaussVec n) =
      (∫ y, φ ‖y‖ ∂(gaussVec n)) * B_bavg g (B_e n 0) := by
  have hstep : ∀ u : unitary (Vec n →L[ℝ] Vec n),
      ∫ y, φ ‖y‖ * g (direction y) ∂(gaussVec n) =
        ∫ y, φ ‖y‖ * g (B_rho u⁻¹ (direction y)) ∂(gaussVec n) := by
    intro u
    set V := B_rho u⁻¹
    have hg' : (gaussVec n).map V = gaussVec n := by unfold gaussVec; exact stdGaussian_map V
    have hFm : Measurable (fun y : Vec n => φ ‖y‖ * g (direction y)) :=
      (hφ.comp measurable_norm).mul (hg.comp B_measurable_direction)
    conv_lhs => rw [← hg']
    rw [integral_map V.continuous.measurable.aemeasurable hFm.aestronglyMeasurable]
    congr 1; funext y
    rw [LinearIsometryEquiv.norm_map, B_direction_map]
  have hjm : Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n =>
      B_rho q.1⁻¹ (direction q.2)) := by
    simp only [B_rho_apply]
    have hc : Continuous (fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n =>
        ((q.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n) q.2) :=
      (continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).clm_apply continuous_snd
    have hm : Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n =>
        ((q.1⁻¹ : unitary (Vec n →L[ℝ] Vec n)) : Vec n →L[ℝ] Vec n) q.2) := hc.measurable
    exact hm.comp (f := fun q : unitary (Vec n →L[ℝ] Vec n) × Vec n => (q.1, direction q.2))
      (measurable_fst.prodMk (B_measurable_direction.comp measurable_snd))
  have hint : Integrable (Function.uncurry fun (u : unitary (Vec n →L[ℝ] Vec n)) (y : Vec n) =>
      φ ‖y‖ * g (B_rho u⁻¹ (direction y))) ((B_nu n).prod (gaussVec n)) := by
    refine ((hφi.comp_snd (B_nu n)).norm.const_mul C).mono' ?_
      (Filter.Eventually.of_forall fun q => ?_)
    · exact ((hφ.comp (measurable_norm.comp measurable_snd)).mul
        (hg.comp hjm)).aestronglyMeasurable
    · dsimp only [Function.uncurry]
      rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hC _) (norm_nonneg _)
  calc ∫ y, φ ‖y‖ * g (direction y) ∂(gaussVec n)
      = ∫ u, (∫ y, φ ‖y‖ * g (direction y) ∂(gaussVec n)) ∂(B_nu n) := by simp
    _ = ∫ u, ∫ y, φ ‖y‖ * g (B_rho u⁻¹ (direction y)) ∂(gaussVec n) ∂(B_nu n) := by
        congr 1; funext u; exact hstep u
    _ = ∫ y, ∫ u, φ ‖y‖ * g (B_rho u⁻¹ (direction y)) ∂(B_nu n) ∂(gaussVec n) :=
        integral_integral_swap hint
    _ = ∫ y, φ ‖y‖ * B_bavg g (direction y) ∂(gaussVec n) := by
        congr 1; funext y; rw [integral_const_mul]; rfl
    _ = ∫ y, φ ‖y‖ * B_bavg g (B_e n 0) ∂(gaussVec n) := by
        refine integral_congr_ae ?_
        filter_upwards [B_ae_ne_zero hn] with y hy
        rw [B_bavg_sphere hn g _ (B_norm_direction y hy)]
    _ = _ := integral_mul_const _ _

end B2



theorem otrick (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (A : Set (Vec n × Submodule ℝ (Vec n))) (hA : MeasurableSet A) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ s, |w s| ≤ 1) ∧
      ∀ Ψ : Vec n × Mat n → ℝ, Measurable Ψ → Integrable Ψ (gaussPair n) →
        (∀ (U : Vec n ≃ₗᵢ[ℝ] Vec n) (p : Vec n × Mat n), Ψ (U p.1, conjU U p.2) = Ψ p) →
        ∫ p, Ψ p * A.indicator (fun _ => (1 : ℝ)) (direction p.1, topHalf n p.2) ∂(gaussPair n) =
          ∫ p, Ψ p * w (tH n (topHalf n p.2) p.1) ∂(gaussPair n) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun s => B_avg A (B_xs n s, H0 n), ?_, fun s => B_abs_avg A _, ?_⟩
  · have hc : Continuous (B_xs n) := by unfold B_xs; fun_prop
    exact (B_measurable_avg A hA).comp (hc.measurable.prodMk measurable_const)
  intro Ψ hΨm hΨi hΨ
  set ind := A.indicator (fun _ => (1 : ℝ)) with hind_def
  have hind : Measurable ind := measurable_const.indicator hA
  have hind01 : ∀ z, ‖ind z‖ ≤ 1 := by
    intro z; simp only [hind_def, Set.indicator]; split_ifs <;> simp
  set Φ : Vec n × Mat n → Vec n × Submodule ℝ (Vec n) :=
    fun p => (direction p.1, topHalf n p.2) with hΦ
  have hΦm : Measurable Φ :=
    (B_measurable_direction.comp measurable_fst).prodMk ((measurable_topHalf n).comp measurable_snd)
  have hΦT : ∀ (V : Vec n ≃ₗᵢ[ℝ] Vec n) (p : Vec n × Mat n),
      Φ (V p.1, conjU V p.2) = B_act V (Φ p) := by
    intro V p
    simp only [hΦ, B_act, B_direction_map, topHalf_conjU]
  have hstep : ∀ g : unitary (Vec n →L[ℝ] Vec n),
      ∫ p, Ψ p * ind (Φ p) ∂(gaussPair n) =
        ∫ p, Ψ p * ind (B_act (B_rho g⁻¹) (Φ p)) ∂(gaussPair n) := by
    intro g
    set V := B_rho g⁻¹
    have hTm : Measurable (fun p : Vec n × Mat n => (V p.1, conjU V p.2)) :=
      (V.continuous.measurable.comp measurable_fst).prodMk
        ((measurable_conjU V).comp measurable_snd)
    conv_lhs => rw [← B_gaussPair_map V]
    have hFm : Measurable (fun p => Ψ p * ind (Φ p)) := hΨm.mul (hind.comp hΦm)
    rw [integral_map hTm.aemeasurable hFm.aestronglyMeasurable]
    congr 1; funext p
    rw [hΨ V p, hΦT V p]
  have hjm : Measurable (fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Mat n) =>
      B_act (B_rho q.1⁻¹) (Φ q.2)) :=
    B_measurable_act.comp (f := fun q : unitary (Vec n →L[ℝ] Vec n) × (Vec n × Mat n) =>
      (q.1, Φ q.2)) (measurable_fst.prodMk (hΦm.comp measurable_snd))
  have hint : Integrable (Function.uncurry fun (g : unitary (Vec n →L[ℝ] Vec n))
      (p : Vec n × Mat n) => Ψ p * ind (B_act (B_rho g⁻¹) (Φ p))) ((B_nu n).prod (gaussPair n)) := by
    refine (hΨi.comp_snd (B_nu n)).norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((hΨm.comp measurable_snd).mul (hind.comp hjm)).aestronglyMeasurable
    · dsimp only [Function.uncurry]
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hind01 _)
  have hae1 : ∀ᵐ p ∂(gaussPair n), p.1 ≠ 0 := by
    unfold gaussPair; exact Measure.quasiMeasurePreserving_fst.ae (B_ae_ne_zero hn1)
  have hae2 : ∀ᵐ p ∂(gaussPair n), Module.finrank ℝ (topHalf n p.2) = n / 2 := by
    unfold gaussPair; exact Measure.quasiMeasurePreserving_snd.ae (ae_finrank_topHalf n hn (by omega))
  calc ∫ p, Ψ p * ind (Φ p) ∂(gaussPair n)
      = ∫ g, (∫ p, Ψ p * ind (Φ p) ∂(gaussPair n)) ∂(B_nu n) := by simp
    _ = ∫ g, ∫ p, Ψ p * ind (B_act (B_rho g⁻¹) (Φ p)) ∂(gaussPair n) ∂(B_nu n) := by
        congr 1; funext g; exact hstep g
    _ = ∫ p, ∫ g, Ψ p * ind (B_act (B_rho g⁻¹) (Φ p)) ∂(B_nu n) ∂(gaussPair n) :=
        integral_integral_swap hint
    _ = ∫ p, Ψ p * B_avg A (Φ p) ∂(gaussPair n) := by
        congr 1; funext p; rw [integral_const_mul]; rfl
    _ = ∫ p, Ψ p * B_avg A (B_xs n (tH n (topHalf n p.2) p.1), H0 n) ∂(gaussPair n) := by
        refine integral_congr_ae ?_
        filter_upwards [hae1, hae2] with p hp1 hp2
        obtain ⟨V, hV⟩ := B_trans hn hn4 (direction p.1) (B_norm_direction p.1 hp1) _ hp2
        show Ψ p * B_avg A (direction p.1, topHalf n p.2) = _
        rw [← hV, B_avg_inv]
        rfl

theorem radial_indep (d : ℕ) (hd : 1 ≤ d) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hφi : Integrable (fun y : Vec d => φ ‖y‖) (gaussVec d))
    (g : Vec d → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    ∫ y, φ ‖y‖ * g (direction y) ∂(gaussVec d) =
      (∫ y, φ ‖y‖ ∂(gaussVec d)) * ∫ y, g (direction y) ∂(gaussVec d) := by
  rw [B_radial_core hd φ hφ hφi g hg C hC]
  congr 1
  have h1 := B_radial_core hd (fun _ => (1 : ℝ)) measurable_const (integrable_const _) g hg C hC
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [h1]


-- ===== module C2 =====

section C2Helpers
variable {n : ℕ}

lemma C2_measurable_starProj :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma C2_measurable_starProj_perp :
    Measurable (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) := by
  have : (fun H : Submodule ℝ (Vec n) => Hᗮ.starProjection) =
      fun H => 1 - H.starProjection := by
    funext H; exact Submodule.starProjection_orthogonal' H
  rw [this]
  exact measurable_const.sub C2_measurable_starProj

/-- normalized projection -/
noncomputable def C2_phi (L : Vec n →L[ℝ] Vec n) (g : Vec n) : Vec n := ‖L g‖⁻¹ • L g

lemma C2_measurable_phi : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => C2_phi p.1 p.2) := by
  have h : Measurable (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    (isBoundedBilinearMap_apply.continuous).measurable
  unfold C2_phi
  exact (h.norm.inv).smul h


lemma C2_measurableSet_sphere : MeasurableSet (Sphere n : Set (Vec n)) :=
  Metric.isClosed_sphere.measurableSet


lemma C2_gaussVec_submodule_eq_zero (W : Submodule ℝ (Vec n)) (hW : W ≠ ⊤) :
    gaussVec n (W : Set (Vec n)) = 0 := by
  have hperp : Wᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hperp
  set L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hsub : (W : Set (Vec n)) ⊆ L ⁻¹' {0} := by
    intro g hg
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply]
    exact (Submodule.mem_orthogonal' W v).mp hv g hg
  refine measure_mono_null hsub ?_
  have hmap : (gaussVec n).map L = gaussianReal ((gaussVec n)[L]) (Var[L; gaussVec n]).toNNReal := by
    unfold gaussVec; exact IsGaussian.map_eq_gaussianReal L
  have hvar : Var[L; gaussVec n] = ‖v‖ ^ 2 := by
    unfold gaussVec; rw [variance_dual_stdGaussian]; simp [L]
  rw [← Measure.map_apply L.measurable (measurableSet_singleton 0), hmap, hvar]
  have : (‖v‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    positivity
  have := nullSingletonClass_gaussianReal (μ := (gaussVec n)[L]) this
  exact measure_singleton 0


lemma C2_sphereLaw_finite (V : Submodule ℝ (Vec n)) : IsFiniteMeasure (sphereLaw n V) := by
  unfold sphereLaw
  constructor
  rw [(MeasurableEmbedding.subtype_coe C2_measurableSet_sphere).comap_apply]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)

lemma C2_phi_mem_sphere (V : Submodule ℝ (Vec n)) (g : Vec n) (hg : g ∉ Vᗮ) :
    C2_phi V.starProjection g ∈ (Sphere n : Set (Vec n)) := by
  have h0 : V.starProjection g ≠ 0 := fun h => hg ((Submodule.starProjection_apply_eq_zero_iff V).mp h)
  rw [mem_sphere_zero_iff_norm, C2_phi, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]


lemma C2_integral_sphereLaw' (V : Submodule ℝ (Vec n)) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F x ∂(sphereLaw n V) =
      ∫ g, (Sphere n : Set (Vec n)).indicator F (C2_phi V.starProjection g) ∂(gaussVec n) := by
  unfold sphereLaw
  have h2 := integral_subtype_comap (μ := (gaussVec n).map
      (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g)) C2_measurableSet_sphere F
  rw [h2, ← integral_indicator C2_measurableSet_sphere]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := C2_measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [integral_map hφ.aemeasurable]
  · rfl
  · exact (hF.indicator C2_measurableSet_sphere).aestronglyMeasurable

lemma C2_sphereLaw_univ (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) :
    sphereLaw n V Set.univ = 1 := by
  unfold sphereLaw
  rw [(MeasurableEmbedding.subtype_coe C2_measurableSet_sphere).comap_apply, Set.image_univ,
    Subtype.range_coe]
  have hφ : Measurable (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) := by
    have := C2_measurable_phi.comp (measurable_const.prodMk measurable_id :
      Measurable fun g : Vec n => (V.starProjection, g))
    exact this
  rw [Measure.map_apply hφ C2_measurableSet_sphere]
  have hnull : gaussVec n (Vᗮ : Set (Vec n)) = 0 :=
    C2_gaussVec_submodule_eq_zero _ (by rwa [Ne, Submodule.orthogonal_eq_top_iff])
  apply le_antisymm (prob_le_one)
  have : ((Vᗮ : Set (Vec n)))ᶜ ⊆ (fun g => ‖V.starProjection g‖⁻¹ • V.starProjection g) ⁻¹'
      (Sphere n : Set (Vec n)) := fun g hg => C2_phi_mem_sphere V g hg
  calc (1 : ENNReal) = gaussVec n ((Vᗮ : Set (Vec n)))ᶜ := by
        rw [prob_compl_eq_one_sub (Submodule.closed_of_finiteDimensional _).measurableSet,
          hnull, tsub_zero]
    _ ≤ _ := measure_mono this

lemma C2_sphereLaw_prob (V : Submodule ℝ (Vec n)) (hV : V ≠ ⊥) :
    IsProbabilityMeasure (sphereLaw n V) := ⟨C2_sphereLaw_univ V hV⟩

lemma C2_sigmaU_prob (hn : 1 ≤ n) : IsProbabilityMeasure (sigmaU n) := by
  apply C2_sphereLaw_prob
  intro h
  have : (Set.univ : Set (Vec n)) = (⊥ : Submodule ℝ (Vec n)) := by
    rw [← Submodule.top_coe (R := ℝ), h]
  have h1 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ∈ ((⊥ : Submodule ℝ (Vec n)) : Set (Vec n)) := by
    rw [← this]; trivial
  simp at h1

lemma C2_integral_sigmaU (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F x ∂(sigmaU n) =
      ∫ g, (Sphere n : Set (Vec n)).indicator F (‖g‖⁻¹ • g) ∂(gaussVec n) := by
  unfold sigmaU
  rw [C2_integral_sphereLaw' ⊤ F hF]

  simp [C2_phi, Submodule.starProjection_top]

lemma C2_sigmaU_invariant (U : Vec n ≃ₗᵢ[ℝ] Vec n) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ x : Sphere n, F (U x) ∂(sigmaU n) = ∫ x : Sphere n, F x ∂(sigmaU n) := by
  rw [C2_integral_sigmaU (fun x => F (U x)) (hF.comp U.continuous.measurable), C2_integral_sigmaU F hF]
  have hmap : (gaussVec n).map U = gaussVec n := by
    unfold gaussVec; exact stdGaussian_map U
  have hG : Measurable (fun g : Vec n => (Sphere n : Set (Vec n)).indicator F (‖g‖⁻¹ • g)) :=
    (hF.indicator C2_measurableSet_sphere).comp (measurable_id.norm.inv.smul measurable_id)
  conv_rhs => rw [← hmap]
  rw [integral_map U.continuous.measurable.aemeasurable hG.aestronglyMeasurable]
  congr 1; funext g
  have h1 : ‖U g‖⁻¹ • U g = U (‖g‖⁻¹ • g) := by simp
  rw [h1]
  by_cases hs : ‖g‖⁻¹ • g ∈ (Sphere n : Set (Vec n))
  · have hs' : U (‖g‖⁻¹ • g) ∈ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
  · have hs' : U (‖g‖⁻¹ • g) ∉ (Sphere n : Set (Vec n)) := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; rwa [mem_sphere_zero_iff_norm] at hs
    rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']


section Alg
open MvPolynomial

/-- Angular-momentum operator `L_ab = x_a ∂_b - x_b ∂_a`. -/
noncomputable def C2_Lop {m : ℕ} (a b : Fin m) (F : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  X a * pderiv b F - X b * pderiv a F

theorem C2_Lop_mul {m : ℕ} (a b : Fin m) (F G : MvPolynomial (Fin m) ℝ) :
    C2_Lop a b (F * G) = C2_Lop a b F * G + F * C2_Lop a b G := by
  simp only [C2_Lop, pderiv_mul]; ring

lemma C2_alg_pderiv_X {m : ℕ} (a b : Fin m) :
    pderiv b (X a : MvPolynomial (Fin m) ℝ) = if a = b then 1 else 0 := by
  classical
  rw [pderiv_X, Pi.single_apply]

lemma C2_alg_LL {m : ℕ} (a b : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    C2_Lop a b (C2_Lop a b p) =
      (if a = b then X a * pderiv b p else 0) + X a * X a * pderiv b (pderiv b p)
        - X a * pderiv a p - X a * X b * pderiv b (pderiv a p)
        - X b * pderiv b p - X b * X a * pderiv a (pderiv b p)
        + (if b = a then X b * pderiv a p else 0) + X b * X b * pderiv a (pderiv a p) := by
  simp only [C2_Lop, map_sub, pderiv_mul, C2_alg_pderiv_X]
  split_ifs with h1 h2 h2
  · subst h1; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- The general Casimir identity. -/
lemma C2_alg_casimir_general {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ∑ a, ∑ b, C2_Lop a b (C2_Lop a b p) =
      2 * ((∑ a, X a * X a) * laplacianPoly p)
        - 2 * (∑ b, X b * pderiv b (∑ a, X a * pderiv a p))
        - 2 * ((m : MvPolynomial (Fin m) ℝ) - 2) * (∑ a, X a * pderiv a p) := by
  simp_rw [C2_alg_LL]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin m, ∑ b : Fin m, (if a = b then X a * pderiv b p else 0) =
      ∑ a, X a * pderiv a p := by
    simp
  have h2 : ∑ a : Fin m, ∑ b : Fin m, (if b = a then X b * pderiv a p else 0) =
      ∑ a, X a * pderiv a p := by
    simp
  have h3 : ∑ a : Fin m, ∑ b : Fin m, X a * X a * pderiv b (pderiv b p) =
      (∑ a, X a * X a) * laplacianPoly p := by
    rw [laplacianPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have h4 : ∑ a : Fin m, ∑ b : Fin m, X b * X b * pderiv a (pderiv a p) =
      (∑ a, X a * X a) * laplacianPoly p := by
    rw [Finset.sum_comm]; exact h3
  have h5 : ∑ a : Fin m, ∑ _b : Fin m, X a * pderiv a p =
      (m : MvPolynomial (Fin m) ℝ) * ∑ a, X a * pderiv a p := by
    simp [Finset.mul_sum]
  have h6 : ∑ _a : Fin m, ∑ b : Fin m, X b * pderiv b p =
      (m : MvPolynomial (Fin m) ℝ) * ∑ a, X a * pderiv a p := by
    simp
  have h7 : ∑ a : Fin m, ∑ b : Fin m, X b * X a * pderiv a (pderiv b p) =
      ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
    rw [Finset.sum_comm]
  have hd : ∀ b : Fin m, pderiv b (∑ a, X a * pderiv a p) =
      pderiv b p + ∑ a, X a * pderiv b (pderiv a p) := by
    intro b
    rw [map_sum]
    simp only [pderiv_mul, C2_alg_pderiv_X, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h8 : ∑ b, X b * pderiv b (∑ a, X a * pderiv a p) =
      ∑ a, X a * pderiv a p + ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
    have e : ∑ b : Fin m, ∑ a : Fin m, X b * (X a * pderiv b (pderiv a p)) =
        ∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [hd, mul_add, Finset.sum_add_distrib, Finset.mul_sum, e]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  generalize (∑ a : Fin m, X a * pderiv a p) = E
  generalize (∑ a : Fin m, ∑ b : Fin m, X a * X b * pderiv b (pderiv a p)) = S
  generalize ((∑ a : Fin m, X a * X a) * laplacianPoly p) = Q
  ring

theorem C2_casimir_harmonic {m j : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous j)
    (hΔ : laplacianPoly p = 0) :
    ∑ a, ∑ b, C2_Lop a b (C2_Lop a b p) =
      MvPolynomial.C (-2 * ((j : ℝ) * ((j : ℝ) + (m : ℝ) - 2))) * p := by
  rw [C2_alg_casimir_general, hΔ]
  have hE0 : ∑ a, X a * pderiv a p = (j : MvPolynomial (Fin m) ℝ) * p := by
    rw [hp.sum_X_mul_pderiv, nsmul_eq_mul]
  have hE := hE0
  have hE2 : ∑ b, X b * pderiv b (∑ a, X a * pderiv a p) =
      (j : MvPolynomial (Fin m) ℝ) * ((j : MvPolynomial (Fin m) ℝ) * p) := by
    rw [hE]
    have : ∀ b, pderiv b ((j : MvPolynomial (Fin m) ℝ) * p) =
        (j : MvPolynomial (Fin m) ℝ) * pderiv b p := by
      intro b
      rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin m) ℝ), pderiv_C_mul]
    simp_rw [this]
    rw [← hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hE2, hE0]
  simp only [map_mul, map_neg, map_sub, map_add, map_natCast, map_ofNat]
  ring

/-- `r = ∑ X_i²`. -/
noncomputable def C2_alg_r (m : ℕ) : MvPolynomial (Fin m) ℝ := ∑ i, X i * X i

lemma C2_alg_r_hom (m : ℕ) : (C2_alg_r m).IsHomogeneous 2 := by
  unfold C2_alg_r
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

lemma C2_alg_lap_add {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (p + q) = laplacianPoly p + laplacianPoly q := by
  simp [laplacianPoly, Finset.sum_add_distrib]

lemma C2_alg_lap_sub {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (p - q) = laplacianPoly p - laplacianPoly q := by
  simp [laplacianPoly, Finset.sum_sub_distrib]

lemma C2_alg_lap_smul {m : ℕ} (c : ℝ) (p : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (c • p) = c • laplacianPoly p := by
  simp [laplacianPoly, Finset.smul_sum]

lemma C2_alg_lap_sum {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin m) ℝ) :
    laplacianPoly (∑ i ∈ s, f i) = ∑ i ∈ s, laplacianPoly (f i) := by
  simp only [laplacianPoly, map_sum]
  rw [Finset.sum_comm]

lemma C2_alg_lap_zero {m : ℕ} : laplacianPoly (0 : MvPolynomial (Fin m) ℝ) = 0 := by
  simp [laplacianPoly]

lemma C2_alg_lap_mul {m : ℕ} (f g : MvPolynomial (Fin m) ℝ) :
    laplacianPoly (f * g) = laplacianPoly f * g + 2 * ∑ i, pderiv i f * pderiv i g +
      f * laplacianPoly g := by
  unfold laplacianPoly
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pderiv_mul, map_add]
  ring

lemma C2_alg_pderiv_two {m : ℕ} (i : Fin m) : pderiv i (2 : MvPolynomial (Fin m) ℝ) = 0 := by
  rw [show (2 : MvPolynomial (Fin m) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

lemma C2_alg_pderiv_r {m : ℕ} (i : Fin m) : pderiv i (C2_alg_r m) = 2 * X i := by
  simp only [C2_alg_r, map_sum, pderiv_mul, C2_alg_pderiv_X, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

lemma C2_alg_lap_r {m : ℕ} : laplacianPoly (C2_alg_r m) = ((2 * m : ℕ) : MvPolynomial (Fin m) ℝ) := by
  unfold laplacianPoly
  simp only [C2_alg_pderiv_r, pderiv_mul, C2_alg_pderiv_two, pderiv_X_self, zero_mul, zero_add,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `Δ(r g) = (2m + 4e) g + r Δ g` for `g` homogeneous of degree `e`. -/
lemma C2_alg_lap_r_mul {m e : ℕ} (g : MvPolynomial (Fin m) ℝ) (hg : g.IsHomogeneous e) :
    laplacianPoly (C2_alg_r m * g) =
      ((2 * m + 4 * e : ℕ) : MvPolynomial (Fin m) ℝ) * g + C2_alg_r m * laplacianPoly g := by
  have hE : ∑ i, X i * pderiv i g = (e : MvPolynomial (Fin m) ℝ) * g := by
    rw [hg.sum_X_mul_pderiv, nsmul_eq_mul]
  rw [C2_alg_lap_mul, C2_alg_lap_r]
  simp only [C2_alg_pderiv_r]
  have : ∑ i, 2 * X i * pderiv i g = 2 * ∑ i, X i * pderiv i g := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, hE]
  push_cast; ring

lemma C2_alg_r_pow_hom (m k : ℕ) : (C2_alg_r m ^ k).IsHomogeneous (2 * k) := by
  have := (C2_alg_r_hom m).pow k
  simpa [mul_comm] using this

/-- `Δ(r^{k+1} h) = 2(k+1)(2k+m+2d) r^k h` for `h` harmonic homogeneous of degree `d`. -/
lemma C2_alg_lap_r_pow {m d : ℕ} (h : MvPolynomial (Fin m) ℝ) (hh : h.IsHomogeneous d)
    (hΔ : laplacianPoly h = 0) (k : ℕ) :
    laplacianPoly (C2_alg_r m ^ (k + 1) * h) =
      ((2 * (k + 1) * (2 * k + m + 2 * d) : ℕ) : MvPolynomial (Fin m) ℝ) * (C2_alg_r m ^ k * h) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [C2_alg_lap_r_mul h hh, hΔ, mul_zero, add_zero]
    congr 2; ring
  | succ k ih =>
    have hg : (C2_alg_r m ^ (k + 1) * h).IsHomogeneous (2 * (k + 1) + d) :=
      (C2_alg_r_pow_hom m (k + 1)).mul hh
    rw [show C2_alg_r m ^ (k + 1 + 1) * h = C2_alg_r m * (C2_alg_r m ^ (k + 1) * h) by ring,
      C2_alg_lap_r_mul _ hg, ih]
    push_cast
    ring

lemma C2_alg_pderiv_deg0 {m : ℕ} (φ : MvPolynomial (Fin m) ℝ) (h : φ.IsHomogeneous 0) (i : Fin m) :
    pderiv i φ = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

lemma C2_alg_lap_hom {m d : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous d) :
    (laplacianPoly p).IsHomogeneous (d - 2) := by
  unfold laplacianPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (hp.pderiv (i := i)).pderiv (i := i)
  simpa [Nat.sub_sub] using this

lemma C2_alg_lap_lt_two {m d : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous d)
    (hd : d < 2) : laplacianPoly p = 0 := by
  unfold laplacianPoly
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := hp.pderiv (i := i)
  have : d - 1 = 0 := by omega
  rw [this] at h1
  exact C2_alg_pderiv_deg0 _ h1 i

/-- Gauss decomposition of a homogeneous polynomial. -/
lemma C2_alg_decomp_hom {m : ℕ} (hm : 1 ≤ m) : ∀ (d : ℕ) (p : MvPolynomial (Fin m) ℝ),
    p.IsHomogeneous d →
    ∃ h : ℕ → MvPolynomial (Fin m) ℝ,
      (∀ i, (h i).IsHomogeneous (d - 2 * i) ∧ laplacianPoly (h i) = 0) ∧
      p = ∑ i ∈ Finset.range (d / 2 + 1), C2_alg_r m ^ i * h i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hp
  by_cases hd : d < 2
  · refine ⟨fun i => if i = 0 then p else 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte, Nat.mul_zero, Nat.sub_zero]
        exact ⟨hp, C2_alg_lap_lt_two p hp hd⟩
      · simp only [if_neg hi]; exact ⟨isHomogeneous_zero _ _ _, C2_alg_lap_zero⟩
    · have : d / 2 = 0 := by omega
      rw [this]; simp
  · push Not at hd
    obtain ⟨h', hh', hsum⟩ := ih (d - 2) (by omega) (laplacianPoly p) (C2_alg_lap_hom p hp)
    set c : ℕ → ℝ := fun i => ((2 * (i + 1) * (2 * i + m + 2 * (d - 2 - 2 * i)) : ℕ) : ℝ)
    have hc : ∀ i, c i ≠ 0 := by
      intro i; simp only [c]; positivity
    set q := ∑ i ∈ Finset.range ((d - 2) / 2 + 1), (c i)⁻¹ • (C2_alg_r m ^ (i + 1) * h' i)
    have hq : laplacianPoly q = laplacianPoly p := by
      rw [hsum]
      simp only [q, C2_alg_lap_sum, C2_alg_lap_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [C2_alg_lap_r_pow (h' i) (hh' i).1 (hh' i).2 i]
      rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin m) ℝ), smul_eq_C_mul, ← mul_assoc, ← map_mul]
      simp only [c] at hc ⊢
      rw [inv_mul_cancel₀ (hc i), map_one, one_mul]
    have hqhom : q.IsHomogeneous d := by
      refine IsHomogeneous.sum _ _ _ fun i hi => ?_
      have hi' : i ≤ (d - 2) / 2 := by simpa [Nat.lt_succ_iff] using hi
      have := ((C2_alg_r_pow_hom m (i + 1)).mul (hh' i).1)
      have hdeg : 2 * (i + 1) + (d - 2 - 2 * i) = d := by omega
      rw [hdeg] at this
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin m) (c i)⁻¹).mul this
    refine ⟨fun i => if i = 0 then p - q else (c (i - 1))⁻¹ • h' (i - 1), fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Nat.mul_zero, Nat.sub_zero]
        refine ⟨hp.sub hqhom, ?_⟩
        rw [C2_alg_lap_sub, hq, sub_self]
      · simp only [if_neg hi]
        refine ⟨?_, ?_⟩
        · have h1 := (hh' (i - 1)).1
          have hdeg : d - 2 - 2 * (i - 1) = d - 2 * i := by omega
          rw [hdeg] at h1
          rw [smul_eq_C_mul]
          simpa using (isHomogeneous_C (Fin m) (c (i - 1))⁻¹).mul h1
        · rw [C2_alg_lap_smul, (hh' (i - 1)).2, smul_zero]
    · have hd2 : d / 2 = (d - 2) / 2 + 1 := by omega
      rw [hd2, Finset.sum_range_succ']
      simp only [↓reduceIte, pow_zero, one_mul]
      have : ∀ i ∈ Finset.range ((d - 2) / 2 + 1),
          C2_alg_r m ^ (i + 1) * (if i + 1 = 0 then p - q else (c (i + 1 - 1))⁻¹ • h' (i + 1 - 1)) =
            (c i)⁻¹ • (C2_alg_r m ^ (i + 1) * h' i) := by
        intro i _
        simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, mul_smul_comm]
      rw [Finset.sum_congr rfl this]
      simp only [q]
      ring

lemma C2_alg_eval_r {m : ℕ} (x : Vec m) (hx : ‖x‖ = 1) :
    MvPolynomial.eval (fun i => x i) (C2_alg_r m) = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow] at h
  simp only [C2_alg_r, map_sum, map_mul, eval_X]
  rw [h]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem C2_harmonic_decomp {m : ℕ} (hm : 1 ≤ m) (p : MvPolynomial (Fin m) ℝ) :
    ∃ (h : ℕ → MvPolynomial (Fin m) ℝ),
      (∀ j, (h j).IsHomogeneous j ∧ laplacianPoly (h j) = 0) ∧
      ∀ x : Vec m, ‖x‖ = 1 →
        MvPolynomial.eval (fun i => x i) p =
          ∑ j ∈ Finset.range (p.totalDegree + 1), MvPolynomial.eval (fun i => x i) (h j) := by
  classical
  choose hh hprop hsum using fun d =>
    C2_alg_decomp_hom hm d (homogeneousComponent d p) (homogeneousComponent_isHomogeneous d p)
  set D := p.totalDegree
  refine ⟨fun j => ∑ d ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (d / 2 + 1),
    if d - 2 * i = j then hh d i else 0, fun j => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d _ => IsHomogeneous.sum _ _ _ fun i _ => ?_
    split_ifs with h
    · rw [← h]; exact (hprop d i).1
    · exact isHomogeneous_zero _ _ _
  · rw [C2_alg_lap_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [C2_alg_lap_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · exact (hprop d i).2
    · exact C2_alg_lap_zero
  · conv_lhs => rw [← sum_homogeneousComponent p]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hsum d]
    simp only [map_sum, map_mul, map_pow, C2_alg_eval_r x hx, one_pow, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [apply_ite (MvPolynomial.eval (fun i => x i)), map_zero]
    rw [Finset.sum_ite_eq]
    have : d - 2 * i ∈ Finset.range (D + 1) := by
      simp only [Finset.mem_range] at hd ⊢; omega
    rw [if_pos this]

end Alg

section OrthSec
open MvPolynomial

theorem C2_orth_hasDerivAt_eval {m : ℕ} (v : ℝ → Fin m → ℝ) (v' : Fin m → ℝ) (t : ℝ)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (v' i) t) (F : MvPolynomial (Fin m) ℝ) :
    HasDerivAt (fun s => eval (v s) F) (∑ i, eval (v t) (pderiv i F) * v' i) t := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have := hp.mul (hv j)
    have hf : (fun s => eval (v s) (p * X j)) = fun s => eval (v s) p * v s j := by
      funext s; simp
    rw [hf]
    refine this.congr_deriv ?_
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [mul_comm, mul_left_comm]
    rw [Finset.mul_sum]
    ring

/-- The rotation by `θ` in the `(a,b)`-coordinate plane, on coordinate vectors. -/
noncomputable def C2_orth_rotv {m : ℕ} (a b : Fin m) (θ : ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i = a then Real.cos θ * x a - Real.sin θ * x b
    else if i = b then Real.sin θ * x a + Real.cos θ * x b else x i

/-- The rotation as a linear map of `Vec m`. -/
noncomputable def C2_orth_rotL {m : ℕ} (a b : Fin m) (θ : ℝ) : Vec m →ₗ[ℝ] Vec m where
  toFun x := WithLp.toLp 2 (C2_orth_rotv a b θ (WithLp.ofLp x))
  map_add' x y := by
    ext i; simp only [C2_orth_rotv, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [C2_orth_rotv, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

lemma C2_orth_rotL_apply {m : ℕ} (a b : Fin m) (θ : ℝ) (x : Vec m) (i : Fin m) :
    C2_orth_rotL a b θ x i = C2_orth_rotv a b θ (fun j => x j) i := rfl

lemma C2_orth_rotL_norm {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) (x : Vec m) :
    ‖C2_orth_rotL a b θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have key : ∑ i, (‖(C2_orth_rotL a b θ x).ofLp i‖ ^ 2 - ‖x.ofLp i‖ ^ 2) = 0 := by
    rw [Fintype.sum_eq_add a b hab]
    · have h1 := Real.sin_sq_add_cos_sq θ
      simp only [Real.norm_eq_abs, sq_abs]
      change (C2_orth_rotv a b θ (fun j => x j) a) ^ 2 - (x a) ^ 2 +
        ((C2_orth_rotv a b θ (fun j => x j) b) ^ 2 - (x b) ^ 2) = 0
      simp only [C2_orth_rotv, if_neg (Ne.symm hab), if_pos]
      linear_combination (x a ^ 2 + x b ^ 2) * h1
    · intro i hi
      simp only [Real.norm_eq_abs, sq_abs]
      change (C2_orth_rotv a b θ (fun j => x j) i) ^ 2 - (x i) ^ 2 = 0
      simp [C2_orth_rotv, hi.1, hi.2]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at key
  exact key

/-- The rotation as a linear isometry equivalence. -/
noncomputable def C2_orth_rot {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) : Vec m ≃ₗᵢ[ℝ] Vec m :=
  LinearIsometry.toLinearIsometryEquiv
    { toLinearMap := C2_orth_rotL a b θ, norm_map' := C2_orth_rotL_norm a b hab θ } rfl

lemma C2_orth_rot_apply {m : ℕ} (a b : Fin m) (hab : a ≠ b) (θ : ℝ) (x : Vec m) (i : Fin m) :
    C2_orth_rot a b hab θ x i = C2_orth_rotv a b θ (fun j => x j) i := rfl

lemma C2_orth_continuous_evalVec {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    Continuous (fun y : Vec m => eval (fun i => y i) P) :=
  (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)

lemma C2_orth_bound {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    ∃ M : ℝ, ∀ y : Vec m, ‖y‖ = 1 → |eval (fun i => y i) P| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Vec m) 1).exists_bound_of_continuousOn
    (C2_orth_continuous_evalVec P).continuousOn
  exact ⟨M, fun y hy => by
    have := hM y (by simpa [mem_sphere_zero_iff_norm] using hy)
    simpa [Real.norm_eq_abs] using this⟩

lemma C2_orth_coord_le {m : ℕ} (y : Vec m) (hy : ‖y‖ = 1) (i : Fin m) : |y i| ≤ 1 := by
  have := PiLp.norm_apply_le (p := 2) y i
  rw [hy] at this
  simpa [Real.norm_eq_abs] using this

end OrthSec

theorem C2_integral_Lop_eq_zero (a b : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    ∫ x : Sphere n, MvPolynomial.eval (fun i => (x : Vec n) i) (C2_Lop a b F) ∂(sigmaU n) = 0 := by
  classical
  by_cases hab : a = b
  · subst hab; simp [C2_Lop]
  have : IsProbabilityMeasure (sigmaU n) := C2_sigmaU_prob (by have := a.2; omega)
  -- derivative of the rotated coordinates
  set v' : Sphere n → Fin n → ℝ := fun x i =>
    if i = a then -(x : Vec n) b else if i = b then (x : Vec n) a else 0 with hv'
  set dv : ℝ → Sphere n → Fin n → ℝ := fun θ x i =>
    if i = a then -Real.sin θ * (x : Vec n) a - Real.cos θ * (x : Vec n) b
    else if i = b then Real.cos θ * (x : Vec n) a - Real.sin θ * (x : Vec n) b else 0 with hdv
  set G : ℝ → Sphere n → ℝ := fun θ x =>
    MvPolynomial.eval (fun i => C2_orth_rotv a b θ (fun j => (x : Vec n) j) i) F with hG
  set G' : ℝ → Sphere n → ℝ := fun θ x =>
    ∑ i, MvPolynomial.eval (fun i => C2_orth_rotv a b θ (fun j => (x : Vec n) j) i)
      (MvPolynomial.pderiv i F) * dv θ x i with hG'
  have hGeq : ∀ θ (x : Sphere n), G θ x =
      MvPolynomial.eval (fun i => (C2_orth_rot a b hab θ (x : Vec n)) i) F := fun _ _ => rfl
  have hderiv : ∀ x : Sphere n, ∀ θ : ℝ, HasDerivAt (fun θ => G θ x) (G' θ x) θ := by
    intro x θ
    apply C2_orth_hasDerivAt_eval
    intro i
    simp only [C2_orth_rotv, hdv]
    split_ifs
    · have h1 := ((Real.hasDerivAt_cos θ).mul_const ((x : Vec n) a)).sub
        ((Real.hasDerivAt_sin θ).mul_const ((x : Vec n) b))
      exact h1.congr_deriv (by ring)
    · have h1 := ((Real.hasDerivAt_sin θ).mul_const ((x : Vec n) a)).add
        ((Real.hasDerivAt_cos θ).mul_const ((x : Vec n) b))
      exact h1.congr_deriv (by ring)
    · exact hasDerivAt_const θ _
  -- measurability
  have hGc : ∀ θ, Continuous (G θ) := by
    intro θ
    have : G θ = fun x : Sphere n =>
        MvPolynomial.eval (fun i => (C2_orth_rot a b hab θ (x : Vec n)) i) F := by
      funext x; rfl
    rw [this]
    exact (C2_orth_continuous_evalVec F).comp ((C2_orth_rot a b hab θ).continuous.comp
      continuous_subtype_val)
  have hdvc : ∀ θ i, Continuous (fun x : Sphere n => dv θ x i) := by
    intro θ i
    simp only [hdv]
    split_ifs <;> fun_prop
  have hG'c : ∀ θ, Continuous (G' θ) := by
    intro θ
    simp only [hG']
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ (hdvc θ i)
    have : (fun x : Sphere n => MvPolynomial.eval
        (fun i => C2_orth_rotv a b θ (fun j => (x : Vec n) j) i) (MvPolynomial.pderiv i F)) =
        fun x : Sphere n => MvPolynomial.eval (fun i => (C2_orth_rot a b hab θ (x : Vec n)) i)
          (MvPolynomial.pderiv i F) := by funext x; rfl
    rw [this]
    exact (C2_orth_continuous_evalVec _).comp ((C2_orth_rot a b hab θ).continuous.comp
      continuous_subtype_val)
  -- bounds
  choose M hM using fun i : Fin n => C2_orth_bound (MvPolynomial.pderiv i F)
  obtain ⟨M0, hM0⟩ := C2_orth_bound F
  have hbound : ∀ θ (x : Sphere n), ‖G' θ x‖ ≤ ∑ i, M i * 2 := by
    intro θ x
    have hx : ‖(x : Vec n)‖ = 1 := by simpa using x.2
    have hrx : ‖C2_orth_rot a b hab θ (x : Vec n)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hx
    simp only [hG', Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 := hM i _ hrx
    have h2 : |dv θ x i| ≤ 2 := by
      have ha := C2_orth_coord_le _ hx a
      have hb := C2_orth_coord_le _ hx b
      have hs := Real.abs_sin_le_one θ
      have hc := Real.abs_cos_le_one θ
      simp only [hdv]
      split_ifs
      · calc |-Real.sin θ * (x : Vec n) a - Real.cos θ * (x : Vec n) b|
            ≤ |Real.sin θ| * |(x : Vec n) a| + |Real.cos θ| * |(x : Vec n) b| := by
              rw [abs_le]; constructor <;>
              nlinarith [abs_mul_abs_self (Real.sin θ), le_abs_self (Real.sin θ * (x : Vec n) a),
                neg_abs_le (Real.sin θ * (x : Vec n) a), le_abs_self (Real.cos θ * (x : Vec n) b),
                neg_abs_le (Real.cos θ * (x : Vec n) b), abs_mul (Real.sin θ) ((x : Vec n) a),
                abs_mul (Real.cos θ) ((x : Vec n) b)]
          _ ≤ 1 * 1 + 1 * 1 := by gcongr
          _ = 2 := by norm_num
      · calc |Real.cos θ * (x : Vec n) a - Real.sin θ * (x : Vec n) b|
            ≤ |Real.cos θ| * |(x : Vec n) a| + |Real.sin θ| * |(x : Vec n) b| := by
              rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
          _ ≤ 1 * 1 + 1 * 1 := by gcongr
          _ = 2 := by norm_num
      · simp
    have hMi : 0 ≤ M i := (abs_nonneg _).trans h1
    calc _ ≤ M i * 2 := by
          refine mul_le_mul h1 h2 (abs_nonneg _) hMi
      _ = _ := rfl
  have hint0 : Integrable (G 0) (sigmaU n) := by
    refine Integrable.of_bound (hGc 0).aestronglyMeasurable M0
      (Filter.Eventually.of_forall fun x => ?_)
    have hx : ‖(x : Vec n)‖ = 1 := by simpa using x.2
    have hrx : ‖C2_orth_rot a b hab 0 (x : Vec n)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hx
    rw [Real.norm_eq_abs, hGeq]; exact hM0 _ hrx
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sigmaU n)
    (F := G) (F' := G') (x₀ := (0 : ℝ)) (bound := fun _ => ∑ i, M i * 2)
    Filter.univ_mem (Filter.Eventually.of_forall fun θ => (hGc θ).aestronglyMeasurable)
    hint0 (hG'c 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x θ _ => hbound θ x) (integrable_const _)
    (Filter.Eventually.of_forall fun x θ _ => hderiv x θ)
  -- the integral is constant in θ
  have hconst : (fun θ => ∫ x, G θ x ∂(sigmaU n)) = fun _ =>
      ∫ x : Sphere n, MvPolynomial.eval (fun i => (x : Vec n) i) F ∂(sigmaU n) := by
    funext θ
    have := C2_sigmaU_invariant (C2_orth_rot a b hab θ) (fun y => MvPolynomial.eval (fun i => y i) F)
      (C2_orth_continuous_evalVec F).measurable
    exact this
  rw [hconst] at hmain
  have h0 := hmain.2.unique (hasDerivAt_const (0 : ℝ) _)
  rw [← h0]
  congr 1
  funext x
  have hr0 : (fun i => C2_orth_rotv a b 0 (fun j => (x : Vec n) j) i) = fun i => (x : Vec n) i := by
    funext i
    simp only [C2_orth_rotv, Real.cos_zero, Real.sin_zero]
    split_ifs with h1 h2
    · rw [h1]; ring
    · rw [h2]; ring
    · rfl
  simp only [hG', hr0]
  rw [Fintype.sum_eq_add a b hab]
  · simp only [hdv, C2_Lop, map_sub, map_mul, MvPolynomial.eval_X, if_neg (Ne.symm hab),
      Real.sin_zero, Real.cos_zero, if_pos]
    ring
  · intro i hi
    simp [hdv, hi.1, hi.2]

instance C2_sigmaU_finite : IsFiniteMeasure (sigmaU n) := C2_sphereLaw_finite ⊤

/-- evaluation of a polynomial on the sphere -/
noncomputable def C2_ev (F : MvPolynomial (Fin n) ℝ) (x : Sphere n) : ℝ :=
  MvPolynomial.eval (fun i => (x : Vec n) i) F

lemma C2_continuous_ev (F : MvPolynomial (Fin n) ℝ) : Continuous (C2_ev F) := by
  unfold C2_ev
  exact (MvPolynomial.continuous_eval F).comp (continuous_pi fun i =>
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))

lemma C2_integrable_ev (F : MvPolynomial (Fin n) ℝ) : Integrable (C2_ev F) (sigmaU n) := by
  exact (C2_continuous_ev F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma C2_integrable_ev_mul (F G : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x => C2_ev F x * C2_ev G x) (sigmaU n) := by
  exact ((C2_continuous_ev F).mul (C2_continuous_ev G)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma C2_ev_mul (F G : MvPolynomial (Fin n) ℝ) (x : Sphere n) : C2_ev (F * G) x = C2_ev F x * C2_ev G x := by
  simp [C2_ev]

lemma C2_ev_sub (F G : MvPolynomial (Fin n) ℝ) (x : Sphere n) : C2_ev (F - G) x = C2_ev F x - C2_ev G x := by
  simp [C2_ev]

lemma C2_Lop_swap (a b : Fin n) (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, C2_ev (C2_Lop a b F) x * C2_ev G x ∂(sigmaU n) = - ∫ x, C2_ev F x * C2_ev (C2_Lop a b G) x ∂(sigmaU n) := by
  have h0 := C2_integral_Lop_eq_zero a b (F * G)
  have : (fun x : Sphere n => MvPolynomial.eval (fun i => (x : Vec n) i) (C2_Lop a b (F * G))) =
      fun x => C2_ev (C2_Lop a b F) x * C2_ev G x + C2_ev F x * C2_ev (C2_Lop a b G) x := by
    funext x; rw [C2_Lop_mul]; simp [C2_ev]
  rw [this, integral_add (C2_integrable_ev_mul _ _) (C2_integrable_ev_mul _ _)] at h0
  linarith

lemma C2_Lop_swap2 (a b : Fin n) (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, C2_ev (C2_Lop a b (C2_Lop a b F)) x * C2_ev G x ∂(sigmaU n) =
      ∫ x, C2_ev F x * C2_ev (C2_Lop a b (C2_Lop a b G)) x ∂(sigmaU n) := by
  rw [C2_Lop_swap, C2_Lop_swap]; ring

lemma C2_cas_swap (F G : MvPolynomial (Fin n) ℝ) :
    ∫ x, C2_ev (∑ a, ∑ b, C2_Lop a b (C2_Lop a b F)) x * C2_ev G x ∂(sigmaU n) =
      ∫ x, C2_ev F x * C2_ev (∑ a, ∑ b, C2_Lop a b (C2_Lop a b G)) x ∂(sigmaU n) := by
  have e1 : ∀ (P : MvPolynomial (Fin n) ℝ) x, C2_ev (∑ a, ∑ b, C2_Lop a b (C2_Lop a b P)) x =
      ∑ a, ∑ b, C2_ev (C2_Lop a b (C2_Lop a b P)) x := by
    intro P x; simp [C2_ev, map_sum]
  simp_rw [e1, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => C2_integrable_ev_mul _ _))]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => C2_integrable_ev_mul _ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => C2_integrable_ev_mul _ _)]
  rw [integral_finsetSum _ (fun b _ => C2_integrable_ev_mul _ _)]
  exact Finset.sum_congr rfl fun b _ => C2_Lop_swap2 a b F G

lemma C2_orth_poly (hn : 2 ≤ n) {j j' : ℕ} (p q : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous j)
    (hp' : laplacianPoly p = 0) (hq : q.IsHomogeneous j') (hq' : laplacianPoly q = 0)
    (hjj : j ≠ j') : ∫ x, C2_ev p x * C2_ev q x ∂(sigmaU n) = 0 := by
  have h := C2_cas_swap p q
  rw [C2_casimir_harmonic p hp hp', C2_casimir_harmonic q hq hq'] at h
  simp only [C2_ev_mul] at h
  have hc : ∀ (c : ℝ) (x : Sphere n), C2_ev (MvPolynomial.C c) x = c := by intro c x; simp [C2_ev]
  simp only [hc] at h
  rw [show (fun x => -2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2)) * C2_ev p x * C2_ev q x) =
      fun x => (-2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2))) * (C2_ev p x * C2_ev q x) by funext x; ring,
    show (fun x => C2_ev p x * (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2)) * C2_ev q x)) =
      fun x => (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2))) * (C2_ev p x * C2_ev q x) by funext x; ring,
    integral_const_mul, integral_const_mul] at h
  have hne : (-2 * ((j:ℝ) * ((j:ℝ) + (n:ℝ) - 2))) ≠ (-2 * ((j':ℝ) * ((j':ℝ) + (n:ℝ) - 2))) := by
    intro he
    have : ((j:ℝ) - j') * ((j:ℝ) + j' + n - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hjj (by exact_mod_cast (sub_eq_zero.mp h1))
    · have : (1:ℝ) ≤ j + j' := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; have : 1 ≤ j' := Nat.pos_of_ne_zero (Ne.symm hjj); simp; exact_mod_cast this
        · have : (1:ℝ) ≤ j := by exact_mod_cast h0
          have : (0:ℝ) ≤ j' := by positivity
          linarith
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have := sub_eq_zero.mpr h
  rw [← sub_mul] at this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)


lemma C2_ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ y ∂(gaussVec n), y ≠ 0 := by
  have hbot : (⊥ : Submodule ℝ (Vec n)) ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ)) ∈ (⊥ : Submodule ℝ (Vec n)) := by
      rw [h]; trivial
    simp at this
  have h := C2_gaussVec_submodule_eq_zero (n := n) ⊥ hbot
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h
  have hy' : y = 0 := by simpa using hy
  simp [hy']

lemma C2_dir_mem {y : Vec n} (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ (Sphere n : Set (Vec n)) := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma C2_norm_dir {y : Vec n} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  have := C2_dir_mem hy
  rwa [mem_sphere_zero_iff_norm] at this

lemma C2_norm_dir_le (y : Vec n) : ‖direction y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [direction, hy]
  · rw [C2_norm_dir hy]

lemma C2_smul_dir (y : Vec n) : ‖y‖ • direction y = y := by
  unfold direction
  by_cases hy : y = 0
  · simp [hy]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

lemma C2_eval_smul_hom {e : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.IsHomogeneous e) (c : ℝ)
    (x : Vec n) :
    MvPolynomial.eval (fun i => (c • x) i) p = c ^ e * MvPolynomial.eval (fun i => x i) p := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ d.support, d i = e := by
    rw [← hdeg]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [this]; ring

lemma C2_integral_dir (hn : 1 ≤ n) (F : Vec n → ℝ) (hF : Measurable F) :
    ∫ y, F (direction y) ∂(gaussVec n) = ∫ x : Sphere n, F x ∂(sigmaU n) := by
  rw [C2_integral_sigmaU F hF]
  refine integral_congr_ae ?_
  filter_upwards [C2_ae_ne_zero hn] with y hy
  rw [Set.indicator_of_mem (C2_dir_mem hy)]
  rfl

lemma C2_ball_fun (f : Vec n → ℝ) (hf : Continuous f) :
    ∃ g : Vec n → ℝ, Measurable g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧
      ∀ y : Vec n, g (direction y) = f (direction y) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec n) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨(Metric.closedBall (0 : Vec n) 1).indicator f,
    hf.measurable.indicator measurableSet_closedBall, ⟨max C 0, fun x => ?_⟩, fun y => ?_⟩
  · by_cases hx : x ∈ Metric.closedBall (0 : Vec n) 1
    · rw [Set.indicator_of_mem hx]
      have := hC x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]; simp
  · rw [Set.indicator_of_mem (by simpa using C2_norm_dir_le y)]

lemma C2_continuous_kap (n j : ℕ) : Continuous (kap n j) := by
  unfold kap
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (by unfold gegenbauer; fun_prop)

lemma C2_continuous_reflForm (H : Submodule ℝ (Vec n)) : Continuous (reflForm n H) := by
  unfold reflForm
  have h1 : Continuous (fun x : Vec n => (2 : ℝ) • H.starProjection x - x) :=
    (H.starProjection.continuous.const_smul (2 : ℝ)).sub continuous_id
  exact continuous_inner.comp (continuous_id.prodMk h1)

lemma C2_int_bdd_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => f x * g x) μ :=
  hf.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma C2_int_pow (n e : ℕ) : Integrable (fun y : Vec n => ‖y‖ ^ e) (gaussVec n) := by
  have : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance
  exact (IsGaussian.memLp_id (gaussVec n) (e : ENNReal) (by simp)).integrable_norm_pow'

lemma C2_hdec (P : MvPolynomial (Fin n) ℝ) (y : Vec n) :
    MvPolynomial.eval (fun i => y i) P =
      ∑ e ∈ Finset.range (P.totalDegree + 1), ‖y‖ ^ e *
        MvPolynomial.eval (fun i => direction y i) (MvPolynomial.homogeneousComponent e P) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← C2_smul_dir y]
  exact C2_eval_smul_hom _ (MvPolynomial.homogeneousComponent_isHomogeneous e P) _ _

/-- Integrability of `|y|^e g(dir y)` for bounded measurable `g`. -/
lemma C2_int_pow_mul (e : ℕ) (g : Vec n → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun y : Vec n => ‖y‖ ^ e * g (direction y)) (gaussVec n) :=
  C2_int_bdd_mul (C2_int_pow n e) (hg.comp (measurable_id.norm.inv.smul measurable_id)) C
    (fun y => hC _)

lemma C2_int_poly (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y : Vec n => MvPolynomial.eval (fun i => y i) P) (gaussVec n) := by
  simp_rw [C2_hdec P]
  refine integrable_finsetSum _ fun e _ => ?_
  obtain ⟨g, hg, ⟨C, hC⟩, hgd⟩ := C2_ball_fun _
    (C2_orth_continuous_evalVec (MvPolynomial.homogeneousComponent e P))
  have := C2_int_pow_mul e g hg C hC
  simp_rw [hgd] at this
  exact this

/-- The quadratic polynomial representing `reflForm n H`. -/
noncomputable def C2_reflPoly (H : Submodule ℝ (Vec n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.X i * (∑ k, MvPolynomial.C (2 * (H.starProjection
    (EuclideanSpace.single k (1 : ℝ))) i) * MvPolynomial.X k - MvPolynomial.X i)

lemma C2_reflPoly_hom (H : Submodule ℝ (Vec n)) : (C2_reflPoly H).IsHomogeneous 2 := by
  unfold C2_reflPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  refine (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.IsHomogeneous.sub ?_
    (MvPolynomial.isHomogeneous_X ℝ i))
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => MvPolynomial.isHomogeneous_C_mul_X _ _

lemma C2_eval_reflPoly (H : Submodule ℝ (Vec n)) (x : Vec n) :
    MvPolynomial.eval (fun i => x i) (C2_reflPoly H) = reflForm n H x := by
  have hx : x = ∑ k, x k • EuclideanSpace.single k (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hP : ∀ i, (H.starProjection x) i =
      ∑ k, x k * (H.starProjection (EuclideanSpace.single k (1 : ℝ))) i := by
    intro i
    conv_lhs => rw [hx]
    simp [map_sum, map_smul]
  unfold C2_reflPoly reflForm
  simp only [map_sum, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hP, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  rw [mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

end C2Helpers

/-- Harmonic orthogonality, direction form. -/
theorem HOx (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (j : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree < 2 * j) :
    ∫ y, kap n j (tH n H y) * MvPolynomial.eval (fun i => direction y i) P ∂(gaussVec n) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; omega
  obtain ⟨p, hp, hpl, hpe⟩ := (lemma_3_2 n hn hn4).1 j H hH
  obtain ⟨h, hh, hsum⟩ := C2_harmonic_decomp hn1 P
  set Q := ∑ e ∈ Finset.range (P.totalDegree + 1), h e with hQ
  have key : ∀ y : Vec n, y ≠ 0 → kap n j (tH n H y) *
      MvPolynomial.eval (fun i => direction y i) P =
        MvPolynomial.eval (fun i => direction y i) (p * Q) := by
    intro y hy
    have hx : ‖direction y‖ = 1 := C2_norm_dir hy
    rw [map_mul, ← hpe _ hx, hsum _ hx, hQ, map_sum]
    rfl
  have hmeas : Measurable (fun x : Vec n => MvPolynomial.eval (fun i => x i) (p * Q)) :=
    (C2_orth_continuous_evalVec _).measurable
  calc _ = ∫ y, (fun x : Vec n => MvPolynomial.eval (fun i => x i) (p * Q)) (direction y)
          ∂(gaussVec n) := by
        refine integral_congr_ae ?_
        filter_upwards [C2_ae_ne_zero hn1] with y hy
        exact key y hy
    _ = ∫ x : Sphere n, C2_ev (p * Q) x ∂(sigmaU n) := C2_integral_dir hn1 _ hmeas
    _ = ∑ e ∈ Finset.range (P.totalDegree + 1), ∫ x, C2_ev p x * C2_ev (h e) x ∂(sigmaU n) := by
        rw [← integral_finsetSum _ (fun e _ => C2_integrable_ev_mul _ _)]
        congr 1; funext x
        simp [C2_ev, hQ, map_sum, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun e he => C2_orth_poly hn2 p (h e) hp hpl (hh e).1 (hh e).2
          (by simp only [Finset.mem_range] at he; omega)

/-- Harmonic orthogonality, Gaussian form. -/
theorem HOy (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (j : ℕ) (P : MvPolynomial (Fin n) ℝ)
    (hP : P.totalDegree < 2 * j) :
    ∫ y, kap n j (tH n H y) * MvPolynomial.eval (fun i => y i) P ∂(gaussVec n) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hterm : ∀ e ∈ Finset.range (P.totalDegree + 1), ∃ g : Vec n → ℝ, Measurable g ∧
      (∃ C, ∀ x, |g x| ≤ C) ∧ ∀ y : Vec n, kap n j (tH n H y) * (‖y‖ ^ e *
        MvPolynomial.eval (fun i => direction y i) (MvPolynomial.homogeneousComponent e P)) =
          ‖y‖ ^ e * g (direction y) ∧
        g (direction y) = kap n j (tH n H y) *
          MvPolynomial.eval (fun i => direction y i) (MvPolynomial.homogeneousComponent e P) := by
    intro e _
    obtain ⟨g, hg, hC, hgd⟩ := C2_ball_fun (fun x : Vec n => kap n j (reflForm n H x) *
      MvPolynomial.eval (fun i => x i) (MvPolynomial.homogeneousComponent e P))
      (((C2_continuous_kap n j).comp (C2_continuous_reflForm H)).mul
        (C2_orth_continuous_evalVec _))
    refine ⟨g, hg, hC, fun y => ⟨?_, hgd y⟩⟩
    rw [hgd y]; simp only [tH]; ring
  simp_rw [C2_hdec P, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨g, hg, ⟨C, hC⟩, hgy⟩ := hterm e he
    simp_rw [fun y => (hgy y).1]
    rw [radial_indep n hn1 (fun r => r ^ e) (measurable_id.pow_const e) (C2_int_pow n e) g hg C hC]
    simp_rw [fun y => (hgy y).2]
    rw [HOx n hn hn4 H hH j _ ?_, mul_zero]
    have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous e P).totalDegree_le
    simp only [Finset.mem_range] at he
    omega
  · intro e he
    obtain ⟨g, hg, ⟨C, hC⟩, hgy⟩ := hterm e he
    simp_rw [fun y => (hgy y).1]
    exact C2_int_pow_mul e g hg C hC

/-- Orthogonality to lower-degree polynomials in `t`. -/
theorem HOt (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (j : ℕ) (q : Polynomial ℝ) (hq : q.natDegree < j) :
    ∫ y, kap n j (tH n H y) * q.eval (tH n H y) ∂(gaussVec n) = 0 := by
  set Q : MvPolynomial (Fin n) ℝ := Polynomial.aeval (C2_reflPoly H) q with hQdef
  have hQ : ∀ x : Vec n, q.eval (reflForm n H x) = MvPolynomial.eval (fun i => x i) Q := by
    intro x
    have h1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℝ) (fun i => x i))
      (C2_reflPoly H) q
    have e : ∀ p : MvPolynomial (Fin n) ℝ, MvPolynomial.aeval (R := ℝ) (fun i => x i) p =
        MvPolynomial.eval (fun i => x i) p := fun p => rfl
    rw [e, e] at h1
    rw [hQdef, ← C2_eval_reflPoly H x, ← h1, Polynomial.coe_aeval_eq_eval]
  have hdeg : Q.totalDegree ≤ 2 * q.natDegree := by
    rw [hQdef, Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    have h2 := (C2_reflPoly_hom H).totalDegree_le
    simp only [Finset.mem_range] at hi
    calc i * (C2_reflPoly H).totalDegree ≤ i * 2 := Nat.mul_le_mul_left _ h2
      _ ≤ 2 * q.natDegree := by omega
  have := HOx n hn hn4 H hH j Q (by omega)
  rw [← this]
  congr 1; funext y
  rw [tH, hQ]

section C2Expand

lemma C2_law (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (h : ℝ → ℝ) (hh : Measurable h) :
    ∫ y, h (tH n H y) ∂(gaussVec n) = tau n h := by
  unfold tau
  rw [← integral_map (measurable_tH n H).aemeasurable hh.aestronglyMeasurable,
    law_tH n hn hn4 H hH,
    integral_map (measurable_tH n (H0 n)).aemeasurable hh.aestronglyMeasurable]

lemma C2_K_bdd (n j : ℕ) (H : Submodule ℝ (Vec n)) :
    ∃ C, ∀ y : Vec n, |kap n j (tH n H y)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (C2_continuous_kap n j).continuousOn (s := Set.Icc (-1 : ℝ) 1)
  exact ⟨C, fun y => by
    have := hC _ (tH_mem n H y)
    rwa [Real.norm_eq_abs] at this⟩

lemma C2_K_meas (n j : ℕ) (H : Submodule ℝ (Vec n)) :
    Measurable (fun y : Vec n => kap n j (tH n H y)) :=
  (C2_continuous_kap n j).measurable.comp (measurable_tH n H)

lemma C2_span (n : ℕ) (hn4 : 4 ≤ n) : ∀ d : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ d →
    ∃ a : ℕ → ℝ, ∀ s, q.eval s = ∑ l ∈ Finset.range (d + 1), a l * kap n l s := by
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨fun _ => q.coeff 0, fun s => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    simp [kap]
  | succ d ih =>
    intro q hq
    obtain ⟨r, hr, hrl, hre⟩ := kap_poly n (d + 1) hn4
    have hl := lead_pos n (d + 1) hn4
    set c := q.coeff (d + 1) / lead n (d + 1) with hc
    have hdeg : (q - Polynomial.C c * r).natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge (d + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := r) (by omega)]
        ring
      · have : N = d + 1 := by omega
        subst this
        rw [hrl, hc, div_mul_cancel₀ _ hl.ne', sub_self]
    obtain ⟨a, ha⟩ := ih _ hdeg
    refine ⟨fun l => if l = d + 1 then c else a l, fun s => ?_⟩
    rw [Finset.sum_range_succ]
    beta_reduce
    rw [if_pos rfl]
    have : ∑ l ∈ Finset.range (d + 1), (if l = d + 1 then c else a l) * kap n l s =
        ∑ l ∈ Finset.range (d + 1), a l * kap n l s :=
      Finset.sum_congr rfl fun l hl => by
        simp only [Finset.mem_range] at hl; rw [if_neg (by omega)]
    rw [this, ← ha, hre, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    ring

end C2Expand

theorem perG_expand (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ 2 * k)
    (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ) (hwC : ∀ s, |w s| ≤ C) :
    ∫ y, MvPolynomial.eval (fun i => y i) P * w (tH n H y) ∂(gaussVec n) =
      ∑ j ∈ Finset.range (k + 1),
        (∫ y, MvPolynomial.eval (fun i => y i) P * kap n j (tH n H y) ∂(gaussVec n)) / Nk n j *
          tau n (fun s => kap n j s * w s) := by
  set K : ℕ → Vec n → ℝ := fun j y => kap n j (tH n H y) with hK
  set f : Vec n → ℝ := fun y => MvPolynomial.eval (fun i => y i) P with hf
  have hfi : Integrable f (gaussVec n) := C2_int_poly P
  have hKm : ∀ j, Measurable (K j) := fun j => C2_K_meas n j H
  have hKb : ∀ j, ∃ C, ∀ y, |K j y| ≤ C := fun j => C2_K_bdd n j H
  have hKint : ∀ j, Integrable (K j) (gaussVec n) := by
    intro j; obtain ⟨C, hC⟩ := hKb j
    exact Integrable.of_bound (hKm j).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC y)
  have hfK : ∀ j, Integrable (fun y => f y * K j y) (gaussVec n) := fun j => by
    obtain ⟨C, hC⟩ := hKb j; exact C2_int_bdd_mul hfi (hKm j) C hC
  have hKK : ∀ j l, Integrable (fun y => K j y * K l y) (gaussVec n) := fun j l => by
    obtain ⟨C, hC⟩ := hKb l; exact C2_int_bdd_mul (hKint j) (hKm l) C hC
  -- orthogonality of the `K_j(t)`
  have horth : ∀ j l, ∫ y, K j y * K l y ∂(gaussVec n) = if j = l then Nk n l else 0 := by
    have hlt : ∀ j l, j < l → ∫ y, K j y * K l y ∂(gaussVec n) = 0 := by
      intro j l hjl
      obtain ⟨q, hq, -, hqe⟩ := kap_poly n j hn4
      rw [← HOt n hn hn4 H hH l q (by omega)]
      congr 1; funext y; simp only [hK, hqe]; ring
    intro j l
    split_ifs with h
    · subst h
      unfold Nk
      rw [← C2_law n hn hn4 H hH (fun s => kap n j s ^ 2)
        ((C2_continuous_kap n j).measurable.pow_const 2)]
      congr 1; funext y; simp only [hK]; ring
    · rcases Nat.lt_or_gt_of_ne h with h' | h'
      · exact hlt j l h'
      · rw [← hlt l j h']; congr 1; funext y; ring
  -- the remainder `g`
  set c : ℕ → ℝ := fun j => (∫ y, f y * K j y ∂(gaussVec n)) / Nk n j with hc
  set g : Vec n → ℝ := fun y => f y - ∑ j ∈ Finset.range (k + 1), c j * K j y with hg
  have hgi : Integrable g (gaussVec n) :=
    hfi.sub (integrable_finsetSum _ fun j _ => (hKint j).const_mul (c j))
  have hgK : ∀ l, ∫ y, g y * K l y ∂(gaussVec n) = 0 := by
    intro l
    have e1 : (fun y => g y * K l y) = fun y => f y * K l y -
        ∑ j ∈ Finset.range (k + 1), c j * (K j y * K l y) := by
      funext y; simp only [hg, sub_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_sub (hfK l) (integrable_finsetSum _ fun j _ => (hKK j l).const_mul (c j)),
      integral_finsetSum _ fun j _ => (hKK j l).const_mul (c j)]
    simp_rw [integral_const_mul, horth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hl
    · show _ - (∫ y, f y * K l y ∂(gaussVec n)) / Nk n l * Nk n l = 0
      rw [div_mul_cancel₀ _ (Nk_pos n hn hn4 l).ne', sub_self]
    · have : ∫ y, f y * K l y ∂(gaussVec n) = 0 := by
        rw [← HOy n hn hn4 H hH l P (by simp only [Finset.mem_range] at hl; omega)]
        congr 1; funext y; simp only [hf, hK]; ring
      rw [this, sub_zero]
  have hmom : ∀ i : ℕ, ∫ y, g y * tH n H y ^ i ∂(gaussVec n) = 0 := by
    intro i
    obtain ⟨a, ha⟩ := C2_span n hn4 i (Polynomial.X ^ i) (by simp)
    have e1 : (fun y => g y * tH n H y ^ i) =
        fun y => ∑ l ∈ Finset.range (i + 1), a l * (g y * K l y) := by
      funext y
      have := ha (tH n H y)
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [hK]; ring
    rw [e1, integral_finsetSum _ fun l _ => ?_]
    · exact Finset.sum_eq_zero fun l _ => by rw [integral_const_mul, hgK, mul_zero]
    · obtain ⟨C', hC'⟩ := hKb l
      exact (C2_int_bdd_mul hgi (hKm l) C' hC').const_mul _
  have hgw := ext_moments (gaussVec n) (tH n H) (measurable_tH n H) (tH_mem n H) g hgi hmom
    w hw C hwC
  have hKw : ∀ j, ∫ y, K j y * w (tH n H y) ∂(gaussVec n) = tau n (fun s => kap n j s * w s) :=
    fun j => C2_law n hn hn4 H hH _ ((C2_continuous_kap n j).measurable.mul hw)
  have hwm : Measurable (fun y => w (tH n H y)) := hw.comp (measurable_tH n H)
  have hKwi : ∀ j, Integrable (fun y => K j y * w (tH n H y)) (gaussVec n) := fun j =>
    C2_int_bdd_mul (hKint j) hwm C (fun y => hwC _)
  have e2 : (fun y => f y * w (tH n H y)) = fun y => g y * w (tH n H y) +
      ∑ j ∈ Finset.range (k + 1), c j * (K j y * w (tH n H y)) := by
    funext y
    simp only [hg]
    rw [sub_mul, Finset.sum_mul]
    have : ∑ j ∈ Finset.range (k + 1), c j * K j y * w (tH n H y) =
        ∑ j ∈ Finset.range (k + 1), c j * (K j y * w (tH n H y)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  show ∫ y, f y * w (tH n H y) ∂(gaussVec n) = _
  rw [e2, integral_add (C2_int_bdd_mul hgi hwm C (fun y => hwC _))
      (integrable_finsetSum _ fun j _ => (hKwi j).const_mul _), hgw, zero_add,
    integral_finsetSum _ fun j _ => (hKwi j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hKw]


-- ===== module D =====

section D_gen

open scoped ENNReal

/-- `f` has all (natural) moments. -/
def D_AM {X : Type*} [MeasurableSpace X] (ρ : Measure X) {E : Type*} [NormedAddCommGroup E]
    (f : X → E) : Prop :=
  ∀ p : ℕ, MemLp f p ρ

instance D_holder2 (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h2 : ((2 * p : ℕ) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by push_cast; ring
    rw [h2, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]

section D_AMsec
variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

lemma D_AM.integrable {E : Type*} [NormedAddCommGroup E] {f : X → E} (h : D_AM ρ f) :
    Integrable f ρ := by
  have := h 1
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

lemma D_AM.mul {𝕜 : Type*} [NormedRing 𝕜] {f g : X → 𝕜} (hf : D_AM ρ f) (hg : D_AM ρ g) :
    D_AM ρ (fun x => f x * g x) := by
  intro p
  exact (hg (2 * p)).mul' (hf (2 * p))

lemma D_AM.add {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : D_AM ρ f) (hg : D_AM ρ g) :
    D_AM ρ (fun x => f x + g x) := fun p => (hf p).add (hg p)

lemma D_AM.sub {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : D_AM ρ f) (hg : D_AM ρ g) :
    D_AM ρ (fun x => f x - g x) := fun p => (hf p).sub (hg p)

lemma D_AM.const [IsFiniteMeasure ρ] {E : Type*} [NormedAddCommGroup E] (c : E) :
    D_AM ρ (fun _ : X => c) := fun _ => memLp_const c

lemma D_AM.const_mul [IsFiniteMeasure ρ] {𝕜 : Type*} [NormedRing 𝕜] {f : X → 𝕜} (c : 𝕜)
    (hf : D_AM ρ f) : D_AM ρ (fun x => c * f x) := (D_AM.const c).mul hf

lemma D_AM.sum {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι)
    {f : ι → X → E} (hf : ∀ i ∈ s, D_AM ρ (f i)) : D_AM ρ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_AM.const (ρ := ρ) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma D_AM.prod {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι)
    {f : ι → X → 𝕜} (hf : ∀ i ∈ s, D_AM ρ (f i)) : D_AM ρ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_AM.const (ρ := ρ) (1 : 𝕜)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma D_AM.pow {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {f : X → 𝕜} (hf : D_AM ρ f)
    (m : ℕ) : D_AM ρ (fun x => f x ^ m) := by
  have := D_AM.prod (Finset.range m) (f := fun _ => f) (fun _ _ => hf)
  simpa using this

lemma D_AM.ofReal {f : X → ℝ} (hf : D_AM ρ f) : D_AM ρ (fun x => (f x : ℂ)) :=
  fun p => (hf p).ofReal

lemma D_AM.re {f : X → ℂ} (hf : D_AM ρ f) : D_AM ρ (fun x => (f x).re) :=
  fun p => (hf p).re

lemma D_AM.comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {E : Type*}
    [NormedAddCommGroup E] {f : X → E} (hf : D_AM ρ f) {g : Y → X} (hg : MeasurePreserving g ν ρ) :
    D_AM ν (fun y => f (g y)) := fun p => (hf p).comp_measurePreserving hg

/-- Evaluations of polynomials at coordinates with all moments have all moments. -/
lemma D_AM.eval [IsFiniteMeasure ρ] {𝕜 : Type*} [NormedCommRing 𝕜] {ι : Type*} [Fintype ι]
    {x : ι → X → 𝕜} (hx : ∀ i, D_AM ρ (x i))
    (P : MvPolynomial ι 𝕜) : D_AM ρ (fun ω => MvPolynomial.eval (fun i => x i ω) P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact D_AM.sum _ fun s _ => D_AM.const_mul _ (D_AM.prod _ fun i _ => (hx i).pow _)

end D_AMsec

lemma D_measurable_entry (n : ℕ) (i j : Fin n) : Measurable (fun G : Mat n => G i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma D_measurable_coord (n : ℕ) (a : Fin n) : Measurable (fun y : Vec n => y a) :=
  (EuclideanSpace.proj a).continuous.measurable

lemma D_AM_coordV (n : ℕ) (a : Fin n) : D_AM (gaussVec n) (fun y : Vec n => y a) := by
  intro p
  have : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance
  exact IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj a) p (by simp)

lemma D_AM_coordM (n : ℕ) (i j : Fin n) : D_AM (goe n) (fun G : Mat n => G i j) := by
  intro p
  unfold goe
  rw [memLp_map_measure_iff (D_measurable_entry n i j).aestronglyMeasurable
    (measurable_symOfRaw n).aemeasurable]
  have hc : ∀ a b : Fin n, MemLp (fun g : Fin n → Fin n → ℝ => g a b) p
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro a b
    have h1 := measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n =>
      gaussianReal 0 1) a
    have h2 := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) b
    exact ((memLp_id_gaussianReal' p (by simp)).comp_measurePreserving h2).comp_measurePreserving h1
  change MemLp (fun g => symOfRaw n g i j) p _
  simp only [symOfRaw]
  split_ifs
  · exact (hc _ _).const_mul _
  · exact hc _ _
  · exact hc _ _

lemma D_poly_rep {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {ι J : Type*} [Fintype J] (xr : ι → X → ℝ) (hxr : ∀ i, D_AM ν (xr i)) (idx : J → ι) :
    ∃ P : MvPolynomial ι ℂ, P.totalDegree ≤ Fintype.card J ∧
      ∀ u : ι → ℝ, ∫ ω, ∏ j, ((u (idx j) : ℂ) + Complex.I * (xr (idx j) ω : ℂ)) ∂ν =
        MvPolynomial.eval (fun i => (u i : ℂ)) P := by
  classical
  refine ⟨∑ S ∈ (Finset.univ : Finset J).powerset,
      MvPolynomial.C (∫ ω, ∏ j ∈ Finset.univ \ S, (Complex.I * (xr (idx j) ω : ℂ)) ∂ν) *
        ∏ j ∈ S, MvPolynomial.X (idx j), ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ S, (MvPolynomial.X (idx j) : MvPolynomial ι ℂ).totalDegree
        = ∑ j ∈ S, 1 := Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.totalDegree_X]
      _ = S.card := by simp
      _ ≤ Fintype.card J := Finset.card_le_univ S
  · intro u
    simp_rw [Finset.prod_add]
    rw [integral_finsetSum]
    · simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [integral_const_mul]; ring
    · intro S _
      exact D_AM.integrable (D_AM.const_mul _
        (D_AM.prod _ fun j _ => (hxr (idx j)).ofReal.const_mul Complex.I))

/-- Real part of a complex polynomial evaluated at a real point. -/
lemma D_rePoly {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) :
    ∃ P' : MvPolynomial σ ℝ, P'.totalDegree ≤ P.totalDegree ∧
      ∀ y : σ → ℝ, (MvPolynomial.eval (fun i => (y i : ℂ)) P).re = MvPolynomial.eval y P' := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).re, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)
  · intro y
    rw [MvPolynomial.eval_eq', Complex.re_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have : (∏ i, ((y i : ℂ)) ^ s i) = ((∏ i, y i ^ s i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_mul_ofReal]

end D_gen

section D_fk

lemma D_Fk_rep (n k : ℕ) : ∃ (P : (Fin (2 * k) → Fin n) → MvPolynomial (Fin n) ℂ)
    (Q : (Fin k → Fin n × Fin n) → MvPolynomial (Fin n × Fin n) ℂ),
    ∀ (y : Vec n) (G : Mat n), Fk k n y G = ∑ i, MvPolynomial.eval (fun a => (y a : ℂ)) (P i) *
      ((((2 * k).factorial : ℕ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)),
        MvPolynomial.eval (fun ij => (G ij.1 ij.2 : ℂ)) (Q (pairIdx (i ∘ σ)))) := by
  have h1 := fun i : Fin (2 * k) → Fin n =>
    D_poly_rep (ν := gaussVec n) (fun a (z : Vec n) => z a) (D_AM_coordV n) i
  have h2 := fun idx : Fin k → Fin n × Fin n =>
    D_poly_rep (ν := goe n) (fun ij (G' : Mat n) => G' ij.1 ij.2)
      (fun ij => D_AM_coordM n ij.1 ij.2) idx
  choose P _ hP using h1
  choose Q _ hQ using h2
  refine ⟨P, Q, fun y G => ?_⟩
  simp only [Fk, Jsym]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 := hP i (fun a => y a)
  simp only at e1
  rw [hermiteTensor, e1]
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e2 := hQ (pairIdx (i ∘ σ)) (fun ij => G ij.1 ij.2)
  rw [goeHermiteTensor, e2]

end D_fk

section D_conj

/-- Real bilinear form `u^T A v`. -/
noncomputable def D_bil {n : ℕ} (A : Mat n) (u v : Vec n) : ℝ := ∑ i, ∑ j, u i * A i j * v j

lemma D_vec_eq_sum {n : ℕ} (w : Vec n) : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

lemma D_toEuc_apply {n : ℕ} (A : Mat n) (w : Vec n) (i : Fin n) :
    Matrix.toEuclideanLin A w i = ∑ j, A i j * w j := by
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

lemma D_toEuc_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (A : Mat n) (w : Vec n) :
    Matrix.toEuclideanLin (conjU U A) w = U (Matrix.toEuclideanLin A (U.symm w)) := by
  ext i
  rw [D_toEuc_apply]
  conv_rhs => rw [D_vec_eq_sum w]
  simp [conjU, map_sum, map_smul, mul_comm]

lemma D_bil_eq {n : ℕ} (A : Mat n) (u v : Vec n) :
    D_bil A u v = inner ℝ u (Matrix.toEuclideanLin A v) := by
  simp only [D_bil, PiLp.inner_apply, D_toEuc_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma D_bil_conjU {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (A : Mat n) (u v : Vec n) :
    D_bil (conjU U A) (U u) (U v) = D_bil A u v := by
  rw [D_bil_eq, D_bil_eq, D_toEuc_conjU, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.inner_map_map]

end D_conj

section D_conj2

lemma D_bilin_expand {n : ℕ} (A B : Mat n) (a b : Vec n) :
    bilin (cMat A B) (cplx a b) (cplx a b) =
      ((D_bil A a a - D_bil A b b - D_bil B a b - D_bil B b a : ℝ) : ℂ) +
        Complex.I * ((D_bil A a b + D_bil A b a + D_bil B a a - D_bil B b b : ℝ) : ℂ) := by
  simp only [bilin, cMat, cplx, D_bil, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;> simp <;> ring

lemma D_meas_bilin {n : ℕ} (A : Mat n) (a : Vec n) :
    Measurable (fun q : Vec n × Mat n => bilin (cMat A q.2) (cplx a q.1) (cplx a q.1)) := by
  have hc : ∀ i, Measurable fun q : Vec n × Mat n => ((q.1 i : ℝ) : ℂ) := fun i =>
    Complex.measurable_ofReal.comp ((D_measurable_coord n i).comp measurable_fst)
  have he : ∀ i j, Measurable fun q : Vec n × Mat n => ((q.2 i j : ℝ) : ℂ) := fun i j =>
    Complex.measurable_ofReal.comp ((D_measurable_entry n i j).comp measurable_snd)
  simp only [bilin, cMat, cplx]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_const.add (measurable_const.mul (hc i))).mul
    (measurable_const.add (measurable_const.mul (he i j)))).mul
    (measurable_const.add (measurable_const.mul (hc j)))

end D_conj2

theorem Fre_conjU {n k : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) (G : Mat n) :
    Fre k n (U y) (conjU U G) = Fre k n y G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Fre, Fk, hermiteTensor, Jsym, goeHermiteTensor]
  · have h1 := (VSPSqrt.lemma_2_2 n k hk).1
    simp only [Fre]
    congr 1
    rw [h1, h1]
    have hU : MeasurePreserving U (gaussVec n) (gaussVec n) :=
      ⟨U.continuous.measurable, by unfold gaussVec; exact stdGaussian_map U⟩
    have hT : MeasurePreserving (Prod.map U (conjU U)) ((gaussVec n).prod (goe n))
        ((gaussVec n).prod (goe n)) :=
      hU.prod ⟨measurable_conjU U, goe_map_conjU U⟩
    conv_lhs => rw [← hT.map_eq]
    rw [integral_map hT.measurable.aemeasurable
      ((D_meas_bilin _ _).pow_const k).aestronglyMeasurable]
    congr 1
    funext q
    simp only [Prod.map, D_bilin_expand, D_bil_conjU]

theorem Fre_poly (n k : ℕ) (hk : 1 ≤ k) (G : Mat n) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ 2 * k ∧
      ∀ y : Vec n, Fre k n y G = MvPolynomial.eval (fun i => y i) P := by
  obtain ⟨P, hPdeg, hP⟩ := (VSPSqrt.lemma_2_2 n k hk).2.2.1 G
  obtain ⟨P', hP'deg, hP'⟩ := D_rePoly P
  exact ⟨P', hP'deg.trans hPdeg, fun y => by rw [Fre, hP y, hP' (fun i => y i)]⟩

theorem measurable_Fre (n k : ℕ) : Measurable (fun p : Vec n × Mat n => Fre k n p.1 p.2) := by
  obtain ⟨P, Q, hPQ⟩ := D_Fk_rep n k
  have hPm : ∀ i, Measurable (fun p : Vec n × Mat n =>
      MvPolynomial.eval (fun a => (p.1 a : ℂ)) (P i)) := fun i =>
    (MvPolynomial.continuous_eval (P i)).measurable.comp (measurable_pi_lambda _ fun a =>
      Complex.measurable_ofReal.comp ((D_measurable_coord n a).comp measurable_fst))
  have hQm : ∀ idx, Measurable (fun p : Vec n × Mat n =>
      MvPolynomial.eval (fun ij => (p.2 ij.1 ij.2 : ℂ)) (Q idx)) := fun idx =>
    (MvPolynomial.continuous_eval (Q idx)).measurable.comp (measurable_pi_lambda _ fun ij =>
      Complex.measurable_ofReal.comp ((D_measurable_entry n ij.1 ij.2).comp measurable_snd))
  simp only [Fre, hPQ]
  refine Complex.measurable_re.comp ?_
  refine Finset.measurable_sum _ fun i _ => (hPm i).mul (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun σ _ => hQm _

theorem integrable_Fre (n k : ℕ) : Integrable (fun p : Vec n × Mat n => Fre k n p.1 p.2) (gaussPair n) := by
  obtain ⟨P, Q, hPQ⟩ := D_Fk_rep n k
  have hfst : MeasurePreserving (Prod.fst : Vec n × Mat n → Vec n) (gaussPair n) (gaussVec n) := by
    unfold gaussPair; exact measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Vec n × Mat n → Mat n) (gaussPair n) (goe n) := by
    unfold gaussPair; exact measurePreserving_snd
  have hc1 : ∀ a : Fin n, D_AM (gaussPair n) (fun p : Vec n × Mat n => (p.1 a : ℂ)) := fun a =>
    ((D_AM_coordV n a).comp hfst).ofReal
  have hc2 : ∀ ij : Fin n × Fin n, D_AM (gaussPair n)
      (fun p : Vec n × Mat n => (p.2 ij.1 ij.2 : ℂ)) := fun ij =>
    ((D_AM_coordM n ij.1 ij.2).comp hsnd).ofReal
  have hPm : ∀ i, D_AM (gaussPair n) (fun p : Vec n × Mat n =>
      MvPolynomial.eval (fun a => (p.1 a : ℂ)) (P i)) := fun i =>
    D_AM.eval hc1 (P i)
  have hQm : ∀ idx, D_AM (gaussPair n) (fun p : Vec n × Mat n =>
      MvPolynomial.eval (fun ij => (p.2 ij.1 ij.2 : ℂ)) (Q idx)) := fun idx =>
    D_AM.eval hc2 (Q idx)
  have hF : D_AM (gaussPair n) (fun p : Vec n × Mat n => Fk k n p.1 p.2) := by
    simp only [hPQ]
    refine D_AM.sum _ fun i _ => (hPm i).mul (D_AM.const_mul _ ?_)
    exact D_AM.sum _ fun σ _ => hQm _
  exact hF.re.integrable

section D_top

/-- Partial integration of a polynomial whose coefficients are polynomials in random
coordinates with all moments. -/
lemma D_partial {Ω σ J : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    [Fintype σ] [Fintype J] (c : J → Ω → ℂ) (hc : ∀ j, D_AM ν (c j))
    (P : MvPolynomial σ (MvPolynomial J ℂ)) :
    (∀ u : σ → ℂ, Integrable (fun ω => MvPolynomial.eval u
      (MvPolynomial.map (MvPolynomial.eval (fun j => c j ω)) P)) ν) ∧
    ∃ Q : MvPolynomial σ ℂ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ u : σ → ℂ, ∫ ω, MvPolynomial.eval u
        (MvPolynomial.map (MvPolynomial.eval (fun j => c j ω)) P) ∂ν = MvPolynomial.eval u Q := by
  classical
  have hrep : ∀ (u : σ → ℂ) ω, MvPolynomial.eval u
      (MvPolynomial.map (MvPolynomial.eval (fun j => c j ω)) P) =
      ∑ s ∈ P.support, MvPolynomial.eval (fun j => c j ω) (P.coeff s) * ∏ i, u i ^ s i := by
    intro u ω
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  have hint : ∀ (u : σ → ℂ) s, Integrable (fun ω =>
      MvPolynomial.eval (fun j => c j ω) (P.coeff s) * ∏ i, u i ^ s i) ν :=
    fun u s => (D_AM.eval hc (P.coeff s)).integrable.mul_const _
  refine ⟨fun u => ?_, ∑ s ∈ P.support, MvPolynomial.monomial s
    (∫ ω, MvPolynomial.eval (fun j => c j ω) (P.coeff s) ∂ν), ?_, fun u => ?_⟩
  · simp_rw [hrep u]
    exact integrable_finsetSum _ fun s _ => hint u s
  · refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)
  · simp_rw [hrep u]
    rw [integral_finsetSum _ fun s _ => hint u s, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_mul_const, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- Coordinates `(Z, G')` as a complex vector indexed by `Fin n ⊕ (Fin n × Fin n)`. -/
noncomputable def D_cw {n : ℕ} (q : Vec n × Mat n) : Fin n ⊕ (Fin n × Fin n) → ℂ :=
  Sum.elim (fun a => (q.1 a : ℂ)) (fun ij => (q.2 ij.1 ij.2 : ℂ))

/-- Coefficient ring: polynomials in the coordinates of `(Z, G')`. -/
abbrev D_R (n : ℕ) := MvPolynomial (Fin n ⊕ (Fin n × Fin n)) ℂ

/-- `G + i G'` entry. -/
noncomputable def D_MP {n : ℕ} (G : Mat n) (i j : Fin n) : MvPolynomial (Fin n) (D_R n) :=
  MvPolynomial.C (MvPolynomial.C (G i j : ℂ) +
    MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (i, j)))

/-- `i Z_a`. -/
noncomputable def D_ZP {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) (D_R n) :=
  MvPolynomial.C (MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inl i))

/-- `y^T (G + i G') y`. -/
noncomputable def D_AP {n : ℕ} (G : Mat n) : MvPolynomial (Fin n) (D_R n) :=
  ∑ i, ∑ j, MvPolynomial.X i * D_MP G i j * MvPolynomial.X j

/-- The remaining part of `(y + iZ)^T (G + i G') (y + iZ)` (degree `≤ 1` in `y`). -/
noncomputable def D_RP {n : ℕ} (G : Mat n) : MvPolynomial (Fin n) (D_R n) :=
  ∑ i, ∑ j, (MvPolynomial.X i * D_MP G i j * D_ZP j + D_ZP i * D_MP G i j * MvPolynomial.X j +
    D_ZP i * D_MP G i j * D_ZP j)

lemma D_deg3 {σ R : Type*} [CommSemiring R] (a b c : MvPolynomial σ R) :
    (a * b * c).totalDegree ≤ a.totalDegree + b.totalDegree + c.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)

lemma D_AP_deg {n : ℕ} (G : Mat n) : (D_AP G).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    MvPolynomial.totalDegree_finsetSum_le fun j _ => (D_deg3 _ _ _).trans ?_
  rw [D_MP, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

lemma D_RP_deg {n : ℕ} (G : Mat n) : (D_RP G).totalDegree ≤ 1 := by
  have hX : ∀ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (D_R n)).totalDegree = 1 :=
    fun i => MvPolynomial.totalDegree_X i
  have hM : ∀ i j, (D_MP G i j).totalDegree = 0 := fun i j => MvPolynomial.totalDegree_C _
  have hZ : ∀ i, (D_ZP (n := n) i).totalDegree = 0 := fun i => MvPolynomial.totalDegree_C _
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (D_deg3 _ _ _).trans (by rw [hM, hZ, hX])
  · exact (D_deg3 _ _ _).trans (by rw [hM, hZ, hX])
  · exact (D_deg3 _ _ _).trans (by rw [hM, hZ, hZ]; norm_num)

lemma D_diff_deg {n : ℕ} (G : Mat n) (k : ℕ) (hk : 1 ≤ k) :
    ((D_AP G + D_RP G) ^ k - (D_AP G) ^ k).totalDegree < 2 * k := by
  have he : (D_AP G + D_RP G) ^ k - (D_AP G) ^ k = ∑ m ∈ Finset.range k,
      (D_AP G) ^ m * (D_RP G) ^ (k - m) * MvPolynomial.C ((k.choose m : ℕ) : D_R n) := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_natCast]
  rw [he]
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le (d := 2 * k - 1) fun m hm => ?_)
    (by omega)
  have hm' := Finset.mem_range.1 hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := (MvPolynomial.totalDegree_pow (D_AP G) m).trans (Nat.mul_le_mul_left m (D_AP_deg G))
  have h2 := (MvPolynomial.totalDegree_pow (D_RP G) (k - m)).trans
    (Nat.mul_le_mul_left (k - m) (D_RP_deg G))
  omega

lemma D_eval_AP {n : ℕ} (G : Mat n) (y : Vec n) (q : Vec n × Mat n) :
    MvPolynomial.eval (fun i => (y i : ℂ))
      (MvPolynomial.map (MvPolynomial.eval (fun j => D_cw q j)) (D_AP G)) =
      (quadG G y : ℂ) + Complex.I * (quadG q.2 y : ℂ) := by
  simp only [D_AP, D_MP, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
    MvPolynomial.eval_X, MvPolynomial.eval_C, map_add, D_cw, Sum.elim_inr, quadG,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma D_eval_bil {n : ℕ} (G : Mat n) (y : Vec n) (q : Vec n × Mat n) :
    MvPolynomial.eval (fun i => (y i : ℂ))
      (MvPolynomial.map (MvPolynomial.eval (fun j => D_cw q j)) (D_AP G + D_RP G)) =
      bilin (cMat G q.2) (cplx y q.1) (cplx y q.1) := by
  simp only [D_AP, D_RP, D_MP, D_ZP, map_sum, map_mul, map_add, MvPolynomial.map_X,
    MvPolynomial.map_C, MvPolynomial.eval_X, MvPolynomial.eval_C, D_cw, Sum.elim_inr,
    Sum.elim_inl, bilin, cMat, cplx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma D_split (n k : ℕ) (hk : 1 ≤ k) (G : Mat n) : ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree < 2 * k ∧ ∀ y : Vec n, Fk k n y G =
      (∫ G', ((quadG G y : ℂ) + Complex.I * (quadG G' y : ℂ)) ^ k ∂(goe n)) +
        MvPolynomial.eval (fun i => (y i : ℂ)) Q := by
  have hc : ∀ j, D_AM ((gaussVec n).prod (goe n)) (fun q : Vec n × Mat n => D_cw q j) := by
    intro j
    cases j with
    | inl a => exact ((D_AM_coordV n a).comp measurePreserving_fst).ofReal
    | inr ij => exact ((D_AM_coordM n ij.1 ij.2).comp measurePreserving_snd).ofReal
  obtain ⟨hint1, -⟩ := D_partial (ν := (gaussVec n).prod (goe n)) (fun j q => D_cw q j) hc
    ((D_AP G) ^ k)
  obtain ⟨hint2, Q, hQdeg, hQ⟩ := D_partial (ν := (gaussVec n).prod (goe n))
    (fun j q => D_cw q j) hc ((D_AP G + D_RP G) ^ k - (D_AP G) ^ k)
  refine ⟨Q, lt_of_le_of_lt hQdeg (D_diff_deg G k hk), fun y => ?_⟩
  rw [(VSPSqrt.lemma_2_2 n k hk).1 y G, ← hQ]
  have h2 : ∀ q : Vec n × Mat n, bilin (cMat G q.2) (cplx y q.1) (cplx y q.1) ^ k =
      MvPolynomial.eval (fun i => (y i : ℂ))
        (MvPolynomial.map (MvPolynomial.eval (fun j => D_cw q j)) ((D_AP G) ^ k)) +
      MvPolynomial.eval (fun i => (y i : ℂ))
        (MvPolynomial.map (MvPolynomial.eval (fun j => D_cw q j))
          ((D_AP G + D_RP G) ^ k - (D_AP G) ^ k)) := by
    intro q
    rw [← map_add, ← map_add, add_sub_cancel, map_pow, map_pow, D_eval_bil]
  simp_rw [h2]
  rw [integral_add (hint1 _) (hint2 _)]
  congr 1
  simp_rw [map_pow, D_eval_AP]
  rw [integral_fun_snd (fun G' : Mat n => ((quadG G y : ℂ) + Complex.I * (quadG G' y : ℂ)) ^ k)]
  simp

end D_top

section D_top2

lemma D_quad_smul {n : ℕ} (A : Mat n) (c : ℝ) (v : Vec n) :
    quadG A (c • v) = c ^ 2 * quadG A v := by
  simp only [quadG, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma D_norm_dir {n : ℕ} (y : Vec n) (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

lemma D_norm_dir_le {n : ℕ} (y : Vec n) : ‖direction y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [direction, hy]
  · rw [D_norm_dir y hy]

lemma D_dir_dir {n : ℕ} (y : Vec n) : direction (direction y) = direction y := by
  by_cases hy : y = 0
  · simp [direction, hy]
  · show ‖direction y‖⁻¹ • direction y = direction y
    rw [D_norm_dir y hy, inv_one, one_smul]

lemma D_quad_dir {n : ℕ} (A : Mat n) (y : Vec n) :
    quadG A y = ‖y‖ ^ 2 * quadG A (direction y) := by
  by_cases hy : y = 0
  · subst hy; simp [quadG]
  · rw [direction, D_quad_smul, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_pow, one_mul]

lemma D_quad_conj {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (A : Mat n) (v : Vec n) :
    quadG (conjU U A) (U v) = quadG A v := D_bil_conjU U A v v

lemma D_quad_single {n : ℕ} (A : Mat n) (i0 : Fin n) :
    quadG A (EuclideanSpace.single i0 (1 : ℝ)) = A i0 i0 := by
  simp [quadG, Pi.single_apply]

lemma D_meas_quad {n : ℕ} (v : Vec n) : Measurable (fun G : Mat n => quadG G v) := by
  unfold quadG
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (D_measurable_entry n i j)).mul measurable_const

lemma D_rot (n k : ℕ) (i0 : Fin n) (a : ℝ) (y : Vec n) :
    ∫ G', ((a : ℂ) + Complex.I * (quadG G' y : ℂ)) ^ k ∂(goe n) =
      ∫ G', ((a : ℂ) + Complex.I * ((‖y‖ ^ 2 * G' i0 i0 : ℝ) : ℂ)) ^ k ∂(goe n) := by
  by_cases hy : y = 0
  · subst hy; simp [quadG]
  set x := direction y
  set e0 : Vec n := EuclideanSpace.single i0 (1 : ℝ)
  have hx : ‖x‖ = 1 := D_norm_dir y hy
  have he : ‖e0‖ = 1 := by simp [e0]
  set U : Vec n ≃ₗᵢ[ℝ] Vec n := (ℝ ∙ (e0 - x))ᗮ.reflection
  have hU : U e0 = x := Submodule.reflection_sub (by rw [he, hx])
  have h1 : ∀ G' : Mat n, quadG G' y = ‖y‖ ^ 2 * quadG G' (U e0) := fun G' => by
    rw [hU]; exact D_quad_dir G' y
  simp_rw [h1]
  have hmeas : Measurable (fun G' : Mat n =>
      ((a : ℂ) + Complex.I * ((‖y‖ ^ 2 * quadG G' (U e0) : ℝ) : ℂ)) ^ k) :=
    (measurable_const.add (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (D_meas_quad _))))).pow_const k
  conv_lhs => rw [← goe_map_conjU U]
  rw [integral_map (measurable_conjU U).aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [D_quad_conj, e0, D_quad_single]

lemma D_expand (n k : ℕ) (i0 : Fin n) (a c : ℝ) :
    (∫ G', ((a : ℂ) + Complex.I * ((c * G' i0 i0 : ℝ) : ℂ)) ^ k ∂(goe n)).re =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (Complex.I ^ (k - m)).re *
        (∫ G', (G' i0 i0) ^ (k - m) ∂(goe n)) * a ^ m * c ^ (k - m) := by
  have hpt : ∀ G' : Mat n, ((a : ℂ) + Complex.I * ((c * G' i0 i0 : ℝ) : ℂ)) ^ k =
      ∑ m ∈ Finset.range (k + 1), ((a ^ m * c ^ (k - m) * (k.choose m : ℝ) : ℝ) : ℂ) *
        Complex.I ^ (k - m) * (((G' i0 i0) ^ (k - m) : ℝ) : ℂ) := by
    intro G'
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m _ =>
    ((D_AM_coordM n i0 i0).pow (k - m)).ofReal.integrable.const_mul _]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_complex_ofReal, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
  ring

/-- `y^T G y` as a polynomial. -/
noncomputable def D_Qd {n : ℕ} (G : Mat n) : MvPolynomial (Fin n) ℝ :=
  ∑ i, ∑ j, MvPolynomial.X i * MvPolynomial.C (G i j) * MvPolynomial.X j

lemma D_Qd_eval {n : ℕ} (G : Mat n) (v : Vec n) :
    MvPolynomial.eval (fun i => v i) (D_Qd G) = quadG G v := by
  simp [D_Qd, quadG]

lemma D_Qd_deg {n : ℕ} (G : Mat n) : (D_Qd G).totalDegree ≤ 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    MvPolynomial.totalDegree_finsetSum_le fun j _ => (D_deg3 _ _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

lemma D_Fre_decomp (n k : ℕ) (hk : 1 ≤ k) (i0 : Fin n) (G : Mat n) :
    ∃ P2 Q' : MvPolynomial (Fin n) ℝ, P2.totalDegree < 2 * k ∧ Q'.totalDegree < 2 * k ∧
      ∀ y : Vec n, Fre k n y G = quadG G y ^ k +
        ‖y‖ ^ (2 * k) * MvPolynomial.eval (fun i => direction y i) P2 +
          MvPolynomial.eval (fun i => y i) Q' := by
  obtain ⟨Q, hQdeg, hQ⟩ := D_split n k hk G
  obtain ⟨Q', hQ'deg, hQ'⟩ := D_rePoly Q
  set d : ℕ → ℝ := fun m => (k.choose m : ℝ) * (Complex.I ^ (k - m)).re *
    ∫ G', (G' i0 i0) ^ (k - m) ∂(goe n) with hd
  refine ⟨∑ m ∈ Finset.range k, MvPolynomial.C (d m) * (D_Qd G) ^ m, Q', ?_,
    lt_of_le_of_lt hQ'deg hQdeg, fun y => ?_⟩
  · refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le (d := 2 * (k - 1))
      fun m hm => ?_) (by omega)
    have hm' := Finset.mem_range.1 hm
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := Nat.mul_le_mul_left m (D_Qd_deg G)
    have h2 : m * 2 ≤ 2 * (k - 1) := by omega
    omega
  · have e := hQ' (fun i => y i)
    simp only at e
    rw [Fre, hQ y, Complex.add_re, e, D_rot n k i0 (quadG G y) y, D_expand,
      Finset.sum_range_succ]
    have hlast : (k.choose k : ℝ) * (Complex.I ^ (k - k)).re *
        (∫ G', (G' i0 i0) ^ (k - k) ∂(goe n)) * quadG G y ^ k * (‖y‖ ^ 2) ^ (k - k) =
        quadG G y ^ k := by simp
    have hP2 : MvPolynomial.eval (fun i => direction y i)
        (∑ m ∈ Finset.range k, MvPolynomial.C (d m) * (D_Qd G) ^ m) =
        ∑ m ∈ Finset.range k, d m * quadG G (direction y) ^ m := by
      simp [map_sum, D_Qd_eval]
    have hS : ∑ m ∈ Finset.range k, (k.choose m : ℝ) * (Complex.I ^ (k - m)).re *
        (∫ G', (G' i0 i0) ^ (k - m) ∂(goe n)) * quadG G y ^ m * (‖y‖ ^ 2) ^ (k - m) =
        ‖y‖ ^ (2 * k) * ∑ m ∈ Finset.range k, d m * quadG G (direction y) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := (Finset.mem_range.1 hm).le
      have hpow : ‖y‖ ^ (2 * k) = (‖y‖ ^ 2) ^ m * (‖y‖ ^ 2) ^ (k - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hmk, ← pow_mul]
      rw [D_quad_dir G y, hpow, hd]
      ring
    rw [hlast, hP2, hS]
    ring

end D_top2

theorem top_reduce (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k)
    (H : Submodule ℝ (Vec n)) (hH : Module.finrank ℝ H = n / 2) (G : Mat n) :
    ∫ y, Fre k n y G * kap n k (tH n H y) ∂(gaussVec n) =
      ∫ y, quadG G y ^ k * kap n k (tH n H y) ∂(gaussVec n) := by
  have hn0 : 0 < n := by omega
  obtain ⟨P2, Q', hP2, hQ', hdec⟩ := D_Fre_decomp n k hk ⟨0, hn0⟩ G
  obtain ⟨q, -, -, hq⟩ := kap_poly n k hn4
  have hkapm : Measurable (fun y : Vec n => kap n k (tH n H y)) := by
    simp_rw [hq]; exact (Polynomial.continuous q).measurable.comp (measurable_tH n H)
  obtain ⟨Cκ, hCκ⟩ : ∃ C, ∀ y : Vec n, |kap n k (tH n H y)| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (Polynomial.continuous q).continuousOn
    exact ⟨C, fun y => by rw [hq]; simpa [Real.norm_eq_abs] using hC _ (tH_mem n H y)⟩
  have hcont : ∀ P : MvPolynomial (Fin n) ℝ,
      Continuous (fun v : Vec n => MvPolynomial.eval (fun i => v i) P) :=
    fun P => (MvPolynomial.continuous_eval P).comp (PiLp.continuous_ofLp 2 _)
  have hAMy : ∀ P : MvPolynomial (Fin n) ℝ,
      D_AM (gaussVec n) (fun y : Vec n => MvPolynomial.eval (fun i => y i) P) :=
    fun P => D_AM.eval (fun i => D_AM_coordV n i) P
  have hintκ : ∀ P : MvPolynomial (Fin n) ℝ, Integrable (fun y : Vec n =>
      MvPolynomial.eval (fun i => y i) P * kap n k (tH n H y)) (gaussVec n) := fun P =>
    (hAMy P).integrable.mul_bdd hkapm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hCκ y)
  have hdirm : Measurable (fun y : Vec n => direction y) := by unfold direction; fun_prop
  obtain ⟨CP, hCP⟩ : ∃ C, ∀ v : Vec n, ‖v‖ ≤ 1 →
      |MvPolynomial.eval (fun i => v i) P2| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec n) 1).exists_bound_of_continuousOn
      (hcont P2).continuousOn
    exact ⟨C, fun v hv => by simpa [Real.norm_eq_abs] using hC v (by simpa using hv)⟩
  set g : Vec n → ℝ := fun x => MvPolynomial.eval (fun i => direction x i) P2 *
    kap n k (tH n H x) with hg
  have hgm : Measurable g := ((hcont P2).measurable.comp hdirm).mul hkapm
  have hgC : ∀ x, |g x| ≤ CP * Cκ := fun x => by
    rw [hg, abs_mul]
    exact mul_le_mul (hCP _ (D_norm_dir_le x)) (hCκ x) (abs_nonneg _)
      ((abs_nonneg _).trans (hCP _ (D_norm_dir_le x)))
  have hgdir : ∀ y : Vec n, g (direction y) =
      MvPolynomial.eval (fun i => direction y i) P2 * kap n k (tH n H y) := by
    intro y
    simp only [hg, tH, D_dir_dir]
  have hφi : Integrable (fun y : Vec n => ‖y‖ ^ (2 * k)) (gaussVec n) := by
    have h := ((D_AM.sum Finset.univ fun i _ => (D_AM_coordV n i).pow 2).pow k).integrable
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
  have hrad := radial_indep n (by omega) (fun r => r ^ (2 * k)) (by fun_prop) hφi g hgm
    (CP * Cκ) hgC
  have hint2 : Integrable (fun y : Vec n => ‖y‖ ^ (2 * k) * g (direction y)) (gaussVec n) :=
    hφi.mul_bdd (hgm.comp hdirm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hgC (direction y))
  have hint1 : Integrable (fun y : Vec n => quadG G y ^ k * kap n k (tH n H y)) (gaussVec n) := by
    refine (hintκ ((D_Qd G) ^ k)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [map_pow, D_Qd_eval]
  have hpt : ∀ y : Vec n, Fre k n y G * kap n k (tH n H y) =
      quadG G y ^ k * kap n k (tH n H y) + ‖y‖ ^ (2 * k) * g (direction y) +
        MvPolynomial.eval (fun i => y i) Q' * kap n k (tH n H y) := by
    intro y; rw [hdec y, hgdir y]; ring
  have h12 : Integrable (fun y : Vec n => quadG G y ^ k * kap n k (tH n H y) +
      ‖y‖ ^ (2 * k) * g (direction y)) (gaussVec n) := hint1.add hint2
  simp_rw [hpt]
  rw [integral_add h12 (hintκ Q'), integral_add hint1 hint2, hrad]
  have e1 : ∫ y, g (direction y) ∂(gaussVec n) = 0 := by
    rw [← HOx n hn hn4 H hH k P2 hP2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only; rw [hgdir y, mul_comm])
  have e2 : ∫ y, MvPolynomial.eval (fun i => y i) Q' * kap n k (tH n H y) ∂(gaussVec n) = 0 := by
    rw [← HOy n hn hn4 H hH k Q' hQ']
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only; rw [mul_comm])
  rw [e1, e2]
  ring


-- ===== module E =====

section ModE

open Real in
lemma E_lint1 {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * t))⁻¹) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (t * x ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    congr 2; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq (by linarith)).const_mul _)
    (ae_of_all _ fun x => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h1 : 0 < 1 - 2 * t := by linarith
  have h4 : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
    field_simp
  rw [h4, Real.sqrt_div (by positivity)]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp

lemma E_int1 {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * t))⁻¹ := by
  have hI : Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_of_nonneg (Real.exp_pos _).le]
    rw [E_lint1 ht]; exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  have := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => by positivity)
  rw [E_lint1 ht] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity)
    (by positivity)).1 this

lemma E_intn (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun y : Vec n => Real.exp (t * ‖y‖ ^ 2)) (gaussVec n) ∧
      ∫ y, Real.exp (t * ‖y‖ ^ 2) ∂(gaussVec n) = (Real.sqrt (1 - 2 * t))⁻¹ ^ n := by
  have hmap : gaussVec n = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (WithLp.toLp 2) := by
    unfold gaussVec; rw [map_pi_eq_stdGaussian]
  have e : ∀ x : Fin n → ℝ, Real.exp (t * ‖(WithLp.toLp 2 x : Vec n)‖ ^ 2) =
      ∏ i, Real.exp (t * x i ^ 2) := by
    intro x
    rw [← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

  have hI : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (t * x i ^ 2))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (t * x ^ 2)) (fun _ => (E_int1 ht).1)
  rw [hmap]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine hI.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, e]
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [e]
    rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (t * x ^ 2))]
    simp [(E_int1 ht).2]


lemma E_mgf (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun y : Vec n => ‖y‖ ^ 2) (gaussVec n) t = (1 - 2 * t) ^ (-(n : ℝ) / 2) := by
  rw [mgf, (E_intn n ht).2]
  have h1 : 0 < 1 - 2 * t := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
  congr 1; ring

lemma E_mem_int (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    t ∈ interior (integrableExpSet (fun y : Vec n => ‖y‖ ^ 2) (gaussVec n)) := by
  have hsub : Set.Iio (1 / 2 : ℝ) ⊆ integrableExpSet (fun y : Vec n => ‖y‖ ^ 2) (gaussVec n) :=
    fun s hs => (E_intn n hs).1
  exact interior_mono hsub (by rw [isOpen_Iio.interior_eq]; exact ht)

lemma E_iter (n k : ℕ) : ∀ t : ℝ, t < 1 / 2 →
    iteratedDeriv k (mgf (fun y : Vec n => ‖y‖ ^ 2) (gaussVec n)) t =
      2 ^ k * (ascPochhammer ℝ k).eval ((n : ℝ) / 2) * (1 - 2 * t) ^ (-(n : ℝ) / 2 - k) := by
  induction k with
  | zero =>
    intro t ht
    simp [E_mgf n ht]
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (mgf (fun y : Vec n => ‖y‖ ^ 2) (gaussVec n)) =ᶠ[nhds t]
        fun s => 2 ^ k * (ascPochhammer ℝ k).eval ((n : ℝ) / 2) *
          (1 - 2 * s) ^ (-(n : ℝ) / 2 - k) := by
      filter_upwards [Iio_mem_nhds ht] with s hs using ih s hs
    rw [hev.deriv_eq]
    have h1 : 0 < 1 - 2 * t := by linarith
    have hd : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    have hd2 := (hd.rpow_const (p := -(n : ℝ) / 2 - k) (Or.inl h1.ne')).const_mul
      (2 ^ k * (ascPochhammer ℝ k).eval ((n : ℝ) / 2))
    rw [hd2.deriv, ascPochhammer_succ_eval]
    have : (-(n : ℝ) / 2 - k - 1) = (-(n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [this]
    ring

lemma E_Mk_eq (n k : ℕ) : Mk n k = 2 ^ k * (ascPochhammer ℝ k).eval ((n : ℝ) / 2) := by
  have h := iteratedDeriv_mgf_zero (E_mem_int n (t := 0) (by norm_num)) k
  rw [E_iter n k 0 (by norm_num)] at h
  simp only [mul_zero, sub_zero, Real.one_rpow, mul_one] at h
  rw [h, Mk]
  congr 1; funext y; simp [pow_mul]

lemma E_poch_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (ascPochhammer ℝ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; positivity

lemma E_poch_mono (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (ascPochhammer ℝ k).eval x ≤ (ascPochhammer ℝ k).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) (E_poch_nonneg k (by linarith))

theorem E_Mk_ge (n k : ℕ) (hn4 : 4 ≤ n) : (k.factorial : ℝ) * lead n k ≤ Mk n k := by
  rw [E_Mk_eq]
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hl : 0 < lamN n := by unfold lamN; linarith
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have e1 : (k.factorial : ℝ) * lead n k =
      2 ^ k * ((ascPochhammer ℝ k).eval (lamN n) * (lamN n + k) / lamN n) := by
    unfold lead; field_simp
  have e2 : (ascPochhammer ℝ k).eval (lamN n) * (lamN n + k) / lamN n =
      (ascPochhammer ℝ k).eval (lamN n + 1) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
    field_simp
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left (E_poch_mono k (by linarith) ?_) (by positivity)
  unfold lamN; linarith

end ModE

section ModE2

instance E_instGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma E_measurable_direction (d : ℕ) : Measurable (direction (n := d)) := by
  unfold direction
  exact (measurable_norm.inv).smul measurable_id

lemma E_norm_direction_le {d : ℕ} (y : Vec d) : ‖direction y‖ ≤ 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖y‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

lemma E_norm_direction {d : ℕ} {y : Vec d} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  unfold direction
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

lemma E_int_pow (d k : ℕ) : Integrable (fun y : Vec d => ‖y‖ ^ k) (gaussVec d) := by
  have := (IsGaussian.memLp_id (gaussVec d) (k : ℕ) (by simp)).integrable_norm_pow'
  simpa using this

/-- Bounded continuous functions of the direction. -/
lemma E_bound_dir {d : ℕ} (f : Vec d → ℝ) (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ y : Vec d, |f (direction y)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, le_trans (norm_nonneg _) (hC 0 (by simp)), fun y => ?_⟩
  have := hC (direction y) (by simpa using E_norm_direction_le y)
  simpa using this

lemma E_radial (d : ℕ) (hd : 1 ≤ d) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hφi : Integrable (fun y : Vec d => φ ‖y‖) (gaussVec d))
    (f : Vec d → ℝ) (hf : Continuous f) :
    ∫ y, φ ‖y‖ * f (direction y) ∂(gaussVec d) =
      (∫ y, φ ‖y‖ ∂(gaussVec d)) * ∫ y, f (direction y) ∂(gaussVec d) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    hf.continuousOn
  set g : Vec d → ℝ := fun x => max (-C) (min C (f x)) with hg
  have hgm : Measurable g := by
    have : Continuous g := by fun_prop
    exact this.measurable
  have hgb : ∀ x, |g x| ≤ C := by
    intro x
    have h0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by simp))
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hgd : ∀ y : Vec d, g (direction y) = f (direction y) := by
    intro y
    have := hC (direction y) (by simpa using E_norm_direction_le y)
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [hg]
    rw [min_eq_right this.2, max_eq_right this.1]
  have := radial_indep d hd φ hφ hφi g hgm C hgb
  simp_rw [hgd] at this
  exact this

lemma E_int_dir {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Vec d → ℝ) (hf : Continuous f) (v : Ω → Vec d) (hv : Measurable v) :
    Integrable (fun ω => f (direction (v ω))) μ := by
  obtain ⟨C, -, hC⟩ := E_bound_dir f hf
  exact Integrable.of_bound ((hf.measurable.comp ((E_measurable_direction d).comp hv)).aestronglyMeasurable)
    C (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC (v ω))

/-- Factorization over a product of two Gaussian blocks. -/
lemma E_fact (m : ℕ) (hm : 1 ≤ m) (Φ : ℝ × ℝ → ℝ) (hΦ : Measurable Φ)
    (hI : Integrable (fun p : Vec m × Vec m => Φ (‖p.1‖, ‖p.2‖)) ((gaussVec m).prod (gaussVec m)))
    (g h : Vec m → ℝ) (hg : Continuous g) (hh : Continuous h) :
    Integrable (fun p : Vec m × Vec m => Φ (‖p.1‖, ‖p.2‖) * (g (direction p.1) * h (direction p.2)))
        ((gaussVec m).prod (gaussVec m)) ∧
    ∫ p, Φ (‖p.1‖, ‖p.2‖) * (g (direction p.1) * h (direction p.2)) ∂((gaussVec m).prod (gaussVec m)) =
      (∫ p, Φ (‖p.1‖, ‖p.2‖) ∂((gaussVec m).prod (gaussVec m))) *
        (∫ y, g (direction y) ∂(gaussVec m)) * (∫ y, h (direction y) ∂(gaussVec m)) := by
  set μ := gaussVec m
  obtain ⟨Cg, hCg0, hCg⟩ := E_bound_dir g hg
  obtain ⟨Ch, hCh0, hCh⟩ := E_bound_dir h hh
  have hmeas : Measurable fun p : Vec m × Vec m => g (direction p.1) * h (direction p.2) :=
    (hg.measurable.comp ((E_measurable_direction m).comp measurable_fst)).mul
      (hh.measurable.comp ((E_measurable_direction m).comp measurable_snd))
  have hInt : Integrable (fun p : Vec m × Vec m =>
      Φ (‖p.1‖, ‖p.2‖) * (g (direction p.1) * h (direction p.2))) (μ.prod μ) := by
    refine hI.mul_bdd (c := Cg * Ch) hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCg _) (hCh _) (abs_nonneg _) hCg0
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  -- inner integral
  set ψ : ℝ → ℝ := fun r => ∫ β, Φ (r, ‖β‖) ∂μ with hψ
  have hinner : ∀ᵐ α ∂μ, ∫ β, Φ (‖α‖, ‖β‖) * (g (direction α) * h (direction β)) ∂μ =
      ψ ‖α‖ * g (direction α) * ∫ y, h (direction y) ∂μ := by
    filter_upwards [hI.prod_right_ae] with α hα
    have e : ∀ β : Vec m, Φ (‖α‖, ‖β‖) * (g (direction α) * h (direction β)) =
        g (direction α) * ((fun r => Φ (‖α‖, r)) ‖β‖ * h (direction β)) := fun β => by ring
    simp_rw [e]
    rw [integral_const_mul, E_radial m hm (fun r => Φ (‖α‖, r))
      (hΦ.comp (measurable_const.prodMk measurable_id)) hα h hh]
    ring
  rw [integral_congr_ae hinner]
  have hψm : Measurable ψ := by
    have : StronglyMeasurable (fun p : ℝ × Vec m => Φ (p.1, ‖p.2‖)) :=
      (hΦ.comp (measurable_fst.prodMk (measurable_norm.comp measurable_snd))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hψi : Integrable (fun α : Vec m => ψ ‖α‖) μ := hI.integral_prod_left
  have e2 : ∀ α : Vec m, ψ ‖α‖ * g (direction α) * ∫ y, h (direction y) ∂μ =
      (∫ y, h (direction y) ∂μ) * (ψ ‖α‖ * g (direction α)) := fun α => by ring
  simp_rw [e2]
  rw [integral_const_mul, E_radial m hm ψ hψm hψi g hg, integral_prod _ hI]
  ring

end ModE2

section ModE3

lemma E_cont_kap (n j : ℕ) (hn4 : 4 ≤ n) : Continuous (kap n j) := by
  obtain ⟨q, -, -, hq⟩ := kap_poly n j hn4
  have : kap n j = fun s => q.eval s := funext hq
  rw [this]; exact q.continuous

lemma E_int_tH (n : ℕ) (H : Submodule ℝ (Vec n)) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun y => f (tH n H y)) (gaussVec n) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp (measurable_tH n H)).aestronglyMeasurable C
    (ae_of_all _ fun y => hC _ (tH_mem n H y))

lemma E_natDeg (p : Polynomial ℝ) (k : ℕ) (hk : 1 ≤ k) (hp : p.natDegree ≤ k) :
    (p - Polynomial.C (p.coeff k) * Polynomial.X ^ k).natDegree < k := by
  set r := p - Polynomial.C (p.coeff k) * Polynomial.X ^ k with hr
  have h1 : r.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hp (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have h2 : r.coeff k = 0 := by simp [hr]
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have : r.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, h, h2]
    rw [Polynomial.leadingCoeff_eq_zero] at this
    rw [this, Polynomial.natDegree_zero] at h
    omega

lemma E_tk (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (k : ℕ) (hk : 1 ≤ k) :
    ∫ y, kap n k (tH n H y) * tH n H y ^ k ∂(gaussVec n) = Nk n k / lead n k := by
  obtain ⟨q, hqd, hqc, hq⟩ := kap_poly n k hn4
  have hcont := E_cont_kap n k hn4
  have h0 := HOt n hn hn4 H hH k _ (E_natDeg q k hk hqd.le)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← hq, hqc] at h0
  have e : ∀ y, kap n k (tH n H y) * (kap n k (tH n H y) - lead n k * tH n H y ^ k) =
      kap n k (tH n H y) ^ 2 - lead n k * (kap n k (tH n H y) * tH n H y ^ k) := fun y => by ring
  simp_rw [e] at h0
  rw [integral_sub (E_int_tH n H (fun s => kap n k s ^ 2) (by fun_prop))
    ((E_int_tH n H (fun s => kap n k s * s ^ k) (by fun_prop)).const_mul _),
    integral_const_mul] at h0
  have hN : ∫ y, kap n k (tH n H y) ^ 2 ∂(gaussVec n) = Nk n k := by
    have h1 : ∫ y, kap n k (tH n H y) ^ 2 ∂(gaussVec n) =
        ∫ s, kap n k s ^ 2 ∂((gaussVec n).map (tH n H)) :=
      (integral_map (measurable_tH n H).aemeasurable (hcont.pow 2).aestronglyMeasurable).symm
    rw [h1, law_tH n hn hn4 H hH, integral_map (measurable_tH n (H0 n)).aemeasurable
      ((hcont.pow 2).aestronglyMeasurable (f := fun s => kap n k s ^ 2))]
    rfl
  rw [hN] at h0
  have hl := lead_pos n k hn4
  field_simp
  linarith

lemma E_coeffInt (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (k : ℕ) (hk : 1 ≤ k) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) :
    ∫ y, kap n k (tH n H y) * p.eval (tH n H y) ∂(gaussVec n) = p.coeff k * (Nk n k / lead n k) := by
  have hcont := E_cont_kap n k hn4
  have h0 := HOt n hn hn4 H hH k _ (E_natDeg p k hk hp)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at h0
  have e : ∀ y, kap n k (tH n H y) * (p.eval (tH n H y) - p.coeff k * tH n H y ^ k) =
      kap n k (tH n H y) * p.eval (tH n H y) - p.coeff k * (kap n k (tH n H y) * tH n H y ^ k) :=
    fun y => by ring
  simp_rw [e] at h0
  rw [integral_sub (E_int_tH n H (fun s => kap n k s * p.eval s) (by fun_prop))
    ((E_int_tH n H (fun s => kap n k s * s ^ k) (by fun_prop)).const_mul _),
    integral_const_mul, E_tk n hn hn4 H hH k hk] at h0
  linarith

/-- The polynomial `((1+t)/2)^i ((1-t)/2)^(k-i)`. -/
noncomputable def E_pi (k i : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ)⁻¹ ^ k * (-1) ^ (k - i)) *
    ((Polynomial.X + Polynomial.C 1) ^ i * (Polynomial.X - Polynomial.C 1) ^ (k - i))

lemma E_pi_eval (k i : ℕ) (hi : i ≤ k) (t : ℝ) :
    (E_pi k i).eval t = ((1 + t) / 2) ^ i * ((1 - t) / 2) ^ (k - i) := by
  simp only [E_pi, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X]
  have h2 : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ i * (2 : ℝ)⁻¹ ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  have e1 : (1 + t) / 2 = 2⁻¹ * (t + 1) := by ring
  have e2 : (1 - t) / 2 = 2⁻¹ * ((-1) * (t - 1)) := by ring
  rw [e1, e2, mul_pow, mul_pow, mul_pow, h2]
  ring

lemma E_pi_monic (k i : ℕ) :
    ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ i * (Polynomial.X - Polynomial.C 1) ^ (k - i)).Monic :=
  ((Polynomial.monic_X_add_C 1).pow i).mul ((Polynomial.monic_X_sub_C 1).pow (k - i))

lemma E_pi_natDeg (k i : ℕ) (hi : i ≤ k) :
    ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ i *
      (Polynomial.X - Polynomial.C 1) ^ (k - i)).natDegree = k := by
  rw [Polynomial.Monic.natDegree_mul ((Polynomial.monic_X_add_C 1).pow i)
    ((Polynomial.monic_X_sub_C 1).pow (k - i)),
    Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C 1),
    Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C 1),
    Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_sub_C]
  omega

lemma E_pi_deg (k i : ℕ) (hi : i ≤ k) : (E_pi k i).natDegree ≤ k := by
  unfold E_pi
  exact (Polynomial.natDegree_C_mul_le _ _).trans (E_pi_natDeg k i hi).le

lemma E_pi_coeff (k i : ℕ) (hi : i ≤ k) :
    (E_pi k i).coeff k = (2 : ℝ)⁻¹ ^ k * (-1) ^ (k - i) := by
  unfold E_pi
  rw [Polynomial.coeff_C_mul]
  have := (E_pi_monic k i).coeff_natDegree
  rw [E_pi_natDeg k i hi] at this
  rw [this, mul_one]

end ModE3

section ModE4

open scoped RealInnerProductSpace

noncomputable def E_concat2 (P D : ℕ) (p : Vec P × Vec D) : Vec (P + D) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))

lemma E_concat2_left (P D : ℕ) (p : Vec P × Vec D) (j : Fin P) :
    E_concat2 P D p (Fin.castAdd D j) = p.1 j := Fin.append_left _ _ _

lemma E_concat2_right (P D : ℕ) (p : Vec P × Vec D) (j : Fin D) :
    E_concat2 P D p (Fin.natAdd P j) = p.2 j := Fin.append_right _ _ _

lemma E_measurable_concat2 (P D : ℕ) : Measurable (E_concat2 P D) := by
  have h1 : Measurable fun p : Vec P × Vec D => Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold E_concat2
  fun_prop

lemma E_charFun_gaussVec (n : ℕ) (t : Vec n) :
    charFun (gaussVec n) t = Complex.exp (-‖t‖ ^ 2 / 2) := charFun_stdGaussian t

lemma E_map_concat2 (P D : ℕ) :
    ((gaussVec P).prod (gaussVec D)).map (E_concat2 P D) = gaussVec (P + D) := by
  have : IsProbabilityMeasure (((gaussVec P).prod (gaussVec D)).map (E_concat2 P D)) :=
    Measure.isProbabilityMeasure_map (E_measurable_concat2 P D).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  set u1 : Vec P := WithLp.toLp 2 (fun j => u (Fin.castAdd D j))
  set u2 : Vec D := WithLp.toLp 2 (fun j => u (Fin.natAdd P j))
  rw [charFun_apply, integral_map (E_measurable_concat2 P D).aemeasurable (by fun_prop)]
  have h : ∀ p : Vec P × Vec D, Complex.exp (⟪E_concat2 P D p, u⟫ * Complex.I) =
      Complex.exp (⟪p.1, u1⟫ * Complex.I) * Complex.exp (⟪p.2, u2⟫ * Complex.I) := by
    intro p
    rw [← Complex.exp_add]; congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_add, E_concat2_left, E_concat2_right, u1, u2]
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : Vec P => Complex.exp (⟪x, u1⟫ * Complex.I))
    (fun x : Vec D => Complex.exp (⟪x, u2⟫ * Complex.I))]
  simp_rw [← charFun_apply, E_charFun_gaussVec]
  rw [← Complex.exp_add]
  congr 1
  have keyR : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have key : (‖u1‖ : ℂ) ^ 2 + (‖u2‖ : ℂ) ^ 2 = (‖u‖ : ℂ) ^ 2 := by exact_mod_cast keyR
  linear_combination (-1 / 2 : ℂ) * key

noncomputable def E_coords {n N : ℕ} (f : Fin N → Vec n) (z : Vec n) : Vec N :=
  WithLp.toLp 2 (fun a => ⟪f a, z⟫)

lemma E_measurable_coords {n N : ℕ} (f : Fin N → Vec n) : Measurable (E_coords f) := by
  unfold E_coords; fun_prop

lemma E_charFun_map_gauss {p m : ℕ} (A : Vec p → Vec m) (hA : Measurable A) (t : Vec m)
    (u : Vec p) (h : ∀ x, ⟪A x, t⟫ = ⟪x, u⟫) :
    charFun ((gaussVec p).map A) t = charFun (gaussVec p) u := by
  rw [charFun_apply, integral_map hA.aemeasurable (by fun_prop), charFun_apply]
  simp_rw [h]

lemma E_charFun_gauss_congr {p q : ℕ} (u : Vec p) (u' : Vec q) (h : ‖u‖ ^ 2 = ‖u'‖ ^ 2) :
    charFun (gaussVec p) u = charFun (gaussVec q) u' := by
  rw [E_charFun_gaussVec, E_charFun_gaussVec]
  have h' : ((‖u‖ : ℝ) : ℂ) ^ 2 = ((‖u'‖ : ℝ) : ℂ) ^ 2 := by exact_mod_cast h
  rw [h']

lemma E_map_coords {n N : ℕ} (f : Fin N → Vec n) (hf : Orthonormal ℝ f) :
    (gaussVec n).map (E_coords f) = gaussVec N := by
  have : IsProbabilityMeasure ((gaussVec n).map (E_coords f)) :=
    Measure.isProbabilityMeasure_map (E_measurable_coords f).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [E_charFun_map_gauss _ (E_measurable_coords f) t (∑ a, t a • f a)]
  · apply E_charFun_gauss_congr
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.1 hf]
    simp [sq]
  · intro z
    rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [E_coords, real_inner_smul_right, real_inner_comm]

variable {n : ℕ}

noncomputable def E_ob (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) :
    OrthonormalBasis (Fin m) ℝ V :=
  (stdOrthonormalBasis ℝ V).reindex (finCongr h)

/-- Coordinates of `P_V y` in the basis. -/
noncomputable def E_co (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m)
    (y : Vec n) : Vec m :=
  (E_ob V m h).repr (V.orthogonalProjectionOnto y)

/-- The vector of `V` with given coordinates. -/
noncomputable def E_emb (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m)
    (x : Vec m) : Vec n :=
  (((E_ob V m h).repr.symm x : V) : Vec n)

lemma E_emb_co (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (y : Vec n) :
    E_emb V m h (E_co V m h y) = V.starProjection y := by
  simp [E_emb, E_co]

lemma E_norm_co (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (y : Vec n) :
    ‖E_co V m h y‖ = ‖V.starProjection y‖ := by
  simp [E_co]

lemma E_norm_emb (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (x : Vec m) :
    ‖E_emb V m h x‖ = ‖x‖ := by
  unfold E_emb
  exact (E_ob V m h).repr.symm.norm_map x

lemma E_emb_mem (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (x : Vec m) :
    E_emb V m h x ∈ V := ((E_ob V m h).repr.symm x).2

lemma E_emb_smul (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (r : ℝ)
    (x : Vec m) : E_emb V m h (r • x) = r • E_emb V m h x := by
  simp [E_emb]

lemma E_continuous_emb (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) :
    Continuous (E_emb V m h) := by
  unfold E_emb
  exact continuous_subtype_val.comp (E_ob V m h).repr.symm.continuous

lemma E_continuous_co (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) :
    Continuous (E_co V m h) := by
  unfold E_co
  exact (E_ob V m h).repr.continuous.comp V.orthogonalProjectionOnto.continuous

lemma E_co_apply (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (y : Vec n)
    (i : Fin m) : E_co V m h y i = ⟪((E_ob V m h i : V) : Vec n), y⟫ := by
  simp [E_co, OrthonormalBasis.repr_apply_apply]

lemma E_orthonormal_ob (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) :
    Orthonormal ℝ (fun i => ((E_ob V m h i : V) : Vec n)) :=
  (E_ob V m h).orthonormal.comp_linearIsometry V.subtypeₗᵢ

lemma E_map_split (H : Submodule ℝ (Vec n)) (m : ℕ) (hH : Module.finrank ℝ H = m)
    (hK : Module.finrank ℝ Hᗮ = m) :
    (gaussVec n).map (fun y => (E_co H m hH y, E_co Hᗮ m hK y)) =
      (gaussVec m).prod (gaussVec m) := by
  set e : Fin m → Vec n := fun i => ((E_ob H m hH i : H) : Vec n)
  set f : Fin m → Vec n := fun i => ((E_ob Hᗮ m hK i : Hᗮ) : Vec n)
  set g : Fin (m + m) → Vec n := Fin.append e f
  have he := E_orthonormal_ob H m hH
  have hf := E_orthonormal_ob Hᗮ m hK
  have hg : Orthonormal ℝ g := by
    rw [orthonormal_iff_ite]
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b
    · simp only [g, Fin.append_left, (Fin.castAdd_injective m m).eq_iff]
      exact orthonormal_iff_ite.1 he i j
    · simp only [g, Fin.append_left, Fin.append_right]
      rw [Submodule.inner_right_of_mem_orthogonal (E_ob H m hH i).2 (E_ob Hᗮ m hK j).2]
      simp [Fin.ext_iff]; omega
    · simp only [g, Fin.append_left, Fin.append_right]
      rw [Submodule.inner_left_of_mem_orthogonal (E_ob H m hH j).2 (E_ob Hᗮ m hK i).2]
      simp [Fin.ext_iff]; omega
    · simp only [g, Fin.append_right, (Fin.natAdd_injective m m).eq_iff]
      exact orthonormal_iff_ite.1 hf i j
  set split : Vec (m + m) → Vec m × Vec m := fun z =>
    (WithLp.toLp 2 (fun j => z (Fin.castAdd m j)), WithLp.toLp 2 (fun j => z (Fin.natAdd m j)))
  have hsplit : Measurable split := by fun_prop
  have h1 : (fun y => (E_co H m hH y, E_co Hᗮ m hK y)) = split ∘ E_coords g := by
    funext y
    simp only [Function.comp_apply, split, E_coords, g, Fin.append_left, Fin.append_right]
    congr 1 <;> ext j <;> simp [E_co_apply, e, f]
  have h2 : split ∘ E_concat2 m m = id := by
    funext p
    simp only [Function.comp_apply, split, E_concat2_left, E_concat2_right, id]
  rw [h1, ← Measure.map_map hsplit (E_measurable_coords g), E_map_coords g hg, ← E_map_concat2,
    Measure.map_map hsplit (E_measurable_concat2 m m), h2, Measure.map_id]

end ModE4

section ModE5

open scoped RealInnerProductSpace

variable {n : ℕ}

lemma E_inner_eq_sum (u v : Vec n) : ⟪u, v⟫ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

lemma E_quadG_inner (G : Mat n) (y : Vec n) :
    quadG G y = ⟪y, Matrix.toEuclideanLin G y⟫ := by
  rw [E_inner_eq_sum, quadG]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma E_quadG_smul (G : Mat n) (r : ℝ) (y : Vec n) : quadG G (r • y) = r ^ 2 * quadG G y := by
  simp only [E_quadG_inner, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

lemma E_continuous_quadG (G : Mat n) : Continuous (quadG G) := by
  unfold quadG
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hi : Continuous fun y : Vec n => y i := (EuclideanSpace.proj i).continuous
  have hj : Continuous fun y : Vec n => y j := (EuclideanSpace.proj j).continuous
  exact (hi.mul continuous_const).mul hj

lemma E_quadG_split (G : Mat n) (hG : G.IsHermitian) (H : Submodule ℝ (Vec n))
    (hinv : ∀ v ∈ H, Matrix.toEuclideanLin G v ∈ H) (y : Vec n) :
    quadG G y = quadG G (H.starProjection y) + quadG G (Hᗮ.starProjection y) := by
  have hsym : (Matrix.toEuclideanLin G).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hG
  set a := H.starProjection y
  set b := Hᗮ.starProjection y
  have ha : a ∈ H := Submodule.starProjection_apply_mem _ _
  have hb : b ∈ Hᗮ := Submodule.starProjection_apply_mem _ _
  have hy : y = a + b := (Submodule.starProjection_add_starProjection_orthogonal y).symm
  have h1 : ⟪b, Matrix.toEuclideanLin G a⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hinv a ha) hb
  have h2 : ⟪a, Matrix.toEuclideanLin G b⟫ = 0 := by
    rw [← hsym a b]
    exact Submodule.inner_right_of_mem_orthogonal (hinv a ha) hb
  conv_lhs => rw [hy]
  rw [E_quadG_inner, E_quadG_inner, E_quadG_inner, map_add, inner_add_left, inner_add_right,
    inner_add_right, h1, h2]
  ring

lemma E_tH_eq (H : Submodule ℝ (Vec n)) (y : Vec n) :
    tH n H y = (‖H.starProjection y‖ ^ 2 - ‖Hᗮ.starProjection y‖ ^ 2) /
      (‖H.starProjection y‖ ^ 2 + ‖Hᗮ.starProjection y‖ ^ 2) := by
  rw [← Submodule.norm_sq_eq_add_norm_sq_starProjection y H]
  unfold tH reflForm direction
  have hP : ∀ x : Vec n, ⟪x, H.starProjection x⟫ = ‖H.starProjection x‖ ^ 2 := by
    intro x
    have := Submodule.re_inner_starProjection_eq_normSq (K := H) x
    rw [real_inner_comm]
    simpa using this
  rw [inner_sub_right, real_inner_smul_right, hP, real_inner_self_eq_norm_sq, map_smul,
    norm_smul, norm_smul, norm_inv, norm_norm]
  have hQ := Submodule.norm_sq_eq_add_norm_sq_starProjection y H
  rcases eq_or_ne ‖y‖ 0 with h0 | h0
  · have hPy : ‖H.starProjection y‖ = 0 := by
      have := norm_nonneg (Hᗮ.starProjection y)
      nlinarith [sq_nonneg ‖H.starProjection y‖, norm_nonneg (H.starProjection y)]
    simp [h0, hPy]
  · field_simp
    rw [hQ]; ring

lemma E_hom (G : Mat n) (V : Submodule ℝ (Vec n)) (m : ℕ) (h : Module.finrank ℝ V = m) (c : ℝ)
    (v : Vec m) :
    ‖v‖ ^ 2 * (quadG G (E_emb V m h (direction v)) + c * (1 - ‖direction v‖ ^ 2)) =
      quadG G (E_emb V m h v) := by
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    have : E_emb V m h 0 = 0 := by simpa using E_emb_smul V m h 0 0
    simp [this, quadG]
  · rw [E_norm_direction h0]
    unfold direction
    rw [E_emb_smul, E_quadG_smul]
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
    field_simp
    ring

lemma E_ab {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = (a + b) * ((1 + (a - b) / (a + b)) / 2) ∧ b = (a + b) * ((1 - (a - b) / (a + b)) / 2) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simp
  · constructor <;> field_simp <;> ring

lemma E_tangent (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ k + k * b ^ (k - 1) * (a - b) ≤ a ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · rw [zero_pow (by omega), zero_pow (by omega)]; simp; positivity
    · have : k = 1 := by omega
      subst this; simp
  · have hB := one_add_mul_le_pow (a := (a - b) / b) (by
      have : 0 ≤ a / b := by positivity
      have e : (a - b) / b = a / b - 1 := by field_simp
      linarith) k
    have e : 1 + (a - b) / b = a / b := by field_simp; ring
    rw [e, div_pow] at hB
    have hbk : 0 < b ^ k := by positivity
    have e2 : b ^ k = b ^ (k - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [le_div_iff₀ hbk] at hB
    have : (1 + k * ((a - b) / b)) * b ^ k = b ^ k + k * b ^ (k - 1) * (a - b) := by
      rw [e2]; field_simp
    linarith

section Proj

variable (E : Submodule ℝ (Vec n))

lemma E_vec_eq_sum (z : Vec n) : z = ∑ j, z j • EuclideanSpace.single j (1:ℝ) := by
  ext i; simp [Pi.single_apply]

lemma E_projMat_mulVec (z : Vec n) (i : Fin n) :
    ∑ j, projMat E i j * z j = E.starProjection z i := by
  conv_rhs => rw [E_vec_eq_sum z, map_sum]
  simp [projMat, mul_comm]

lemma E_projMat_eq_inner (i j : Fin n) :
    projMat E i j = inner ℝ (EuclideanSpace.single i (1:ℝ))
      (E.starProjection (EuclideanSpace.single j 1)) := by
  simp [projMat, EuclideanSpace.inner_single_left]

lemma E_projMat_symm (i j : Fin n) : projMat E i j = projMat E j i := by
  rw [E_projMat_eq_inner, E_projMat_eq_inner, ← Submodule.inner_starProjection_left_eq_right,
    real_inner_comm]

lemma E_projMat_transpose : (projMat E).transpose = projMat E := by
  ext i j; exact E_projMat_symm E j i

lemma E_projMat_mulVec' (z : Vec n) :
    (projMat E).mulVec (WithLp.ofLp z) = WithLp.ofLp (E.starProjection z) := by
  ext i; exact E_projMat_mulVec E z i

lemma E_starProjection_idem (z : Vec n) :
    E.starProjection (E.starProjection z) = E.starProjection z :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

lemma E_projMat_mul_self : projMat E * projMat E = projMat E := by
  ext i j
  rw [Matrix.mul_apply]
  have := E_projMat_mulVec E (E.starProjection (EuclideanSpace.single j 1)) i
  rw [E_starProjection_idem] at this
  exact this

lemma E_quad_eq (G : Mat n) (x : Vec n) :
    ∑ a, ∑ b, (projMat E * G * projMat E) a b * x a * x b =
      ∑ i, ∑ j, E.starProjection x i * G i j * E.starProjection x j := by
  have h1 : ∀ (M : Mat n) (u : Fin n → ℝ), ∑ a, ∑ b, M a b * u a * u b = u ⬝ᵥ M.mulVec u := by
    intro M u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ (M : Mat n) (u : Fin n → ℝ), ∑ a, ∑ b, u a * M a b * u b = u ⬝ᵥ M.mulVec u := by
    intro M u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← E_projMat_transpose E, Matrix.vecMul_transpose, E_projMat_transpose, E_projMat_mulVec']

lemma E_trace_eq (G : Mat n) :
    ∑ a, (projMat E * G * projMat E) a a = (G * projMat E).trace := by
  change (projMat E * G * projMat E).trace = _
  rw [Matrix.trace_mul_cycle, E_projMat_mul_self, Matrix.trace_mul_comm]

end Proj

lemma E_coord_memLp (a : Fin n) : MemLp (fun z : Vec n => z a) 2 (gaussVec n) :=
  IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj a : StrongDual ℝ (Vec n)) 2 (by simp)

lemma E_coord_mul_integrable (a b : Fin n) :
    Integrable (fun z : Vec n => z a * z b) (gaussVec n) :=
  (E_coord_memLp a).integrable_mul (E_coord_memLp b)

lemma E_coord_cov (a b : Fin n) :
    ∫ z : Vec n, z a * z b ∂(gaussVec n) = if a = b then 1 else 0 := by
  have h := covarianceBilin_apply (μ := gaussVec n) IsGaussian.memLp_two_id
    (EuclideanSpace.single a (1:ℝ)) (EuclideanSpace.single b (1:ℝ))
  unfold gaussVec at h ⊢
  simp only [id] at h
  rw [covarianceBilin_stdGaussian, integral_id_stdGaussian] at h
  simp only [sub_zero, EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [← h]
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

lemma E_quad_trace (V : Submodule ℝ (Vec n)) (G : Mat n) :
    ∫ y, quadG G (V.starProjection y) ∂(gaussVec n) = (G * projMat V).trace := by
  have e : ∀ y : Vec n, quadG G (V.starProjection y) =
      ∑ a, ∑ b, (projMat V * G * projMat V) a b * (y a * y b) := by
    intro y
    rw [quadG, ← E_quad_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  set M := projMat V * G * projMat V
  have hi : ∀ a b, Integrable (fun y : Vec n => M a b * (y a * y b)) (gaussVec n) :=
    fun a b => (E_coord_mul_integrable a b).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  have h2 : ∀ a, ∫ y : Vec n, ∑ b, M a b * (y a * y b) ∂(gaussVec n) = M a a := by
    intro a
    rw [integral_finsetSum _ fun b _ => hi a b]
    simp_rw [integral_const_mul, E_coord_cov]
    simp
  simp_rw [h2]
  exact E_trace_eq V G

lemma E_trS_eq (G : Mat n) :
    trS G = (G * projMat (topHalf n G)).trace - (G * projMat (topHalf n G)ᗮ).trace := by
  have hQ : projMat (topHalf n G)ᗮ = 1 - projMat (topHalf n G) := by
    ext i j
    simp only [projMat, Submodule.starProjection_orthogonal_val, PiLp.sub_apply,
      Matrix.sub_apply, Matrix.one_apply, EuclideanSpace.single_apply]
  rw [trS, hQ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

end ModE5

section ModE6

open scoped RealInnerProductSpace

lemma E_continuous_reflForm (n : ℕ) (H : Submodule ℝ (Vec n)) : Continuous (reflForm n H) := by
  unfold reflForm
  have h1 : Continuous fun x : Vec n => H.starProjection x := H.starProjection.continuous
  exact continuous_id.inner (((continuous_const (y := (2 : ℝ))).smul h1).sub continuous_id)

lemma E_dir_zero (d : ℕ) : direction (0 : Vec d) = 0 := by simp [direction]

theorem E_perG (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) (G : Mat n)
    (hG : G.IsHermitian) (hH : Module.finrank ℝ (topHalf n G) = n / 2) :
    0 ≤ trS G ∧
      Mk n k * (trS G / n) ^ k * Nk n k / lead n k ≤
        ∫ y, quadG G y ^ k * kap n k (tH n (topHalf n G) y) ∂(gaussVec n) := by
  obtain ⟨m, hm⟩ := id hn
  have hn2 : n / 2 = m := by omega
  have hm1 : 1 ≤ m := by omega
  set H := topHalf n G with hHdef
  have hHm : Module.finrank ℝ H = m := by rw [hH, hn2]
  have hKm : Module.finrank ℝ Hᗮ = m := by
    have := Submodule.finrank_add_finrank_orthogonal H
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨hinv, c, hc1, hc2⟩ := topHalf_spec (n := n) (by omega) G hG
  set μ := (gaussVec m).prod (gaussVec m) with hμ
  set Cm : Vec n → Vec m × Vec m := fun y => (E_co H m hHm y, E_co Hᗮ m hKm y) with hCm
  have hCmeas : Measurable Cm :=
    ((E_continuous_co H m hHm).prodMk (E_continuous_co Hᗮ m hKm)).measurable
  have hmap : (gaussVec n).map Cm = μ := E_map_split H m hHm hKm
  have htrans : ∀ F : Vec m × Vec m → ℝ, Measurable F →
      ∫ y, F (Cm y) ∂(gaussVec n) = ∫ p, F p ∂μ := by
    intro F hF
    rw [← hmap, integral_map hCmeas.aemeasurable hF.aestronglyMeasurable]
  set A : Vec m → ℝ := fun x => quadG G (E_emb H m hHm x) + c * (1 - ‖x‖ ^ 2) with hAdef
  set B : Vec m → ℝ := fun x => quadG G (E_emb Hᗮ m hKm x) + c * (1 - ‖x‖ ^ 2) with hBdef
  have hAc : Continuous A :=
    ((E_continuous_quadG G).comp (E_continuous_emb H m hHm)).add (by fun_prop)
  have hBc : Continuous B :=
    ((E_continuous_quadG G).comp (E_continuous_emb Hᗮ m hKm)).add (by fun_prop)
  have hA_ge : ∀ x : Vec m, c ≤ A (direction x) := by
    intro x
    rcases eq_or_ne x 0 with h0 | h0
    · subst h0
      have : E_emb H m hHm 0 = 0 := by simpa using E_emb_smul H m hHm 0 0
      simp [hAdef, E_dir_zero, this, quadG]
    · have h1 := E_norm_direction h0
      have hw := hc1 _ (E_emb_mem H m hHm (direction x))
      rw [E_norm_emb, h1, ← E_quadG_inner] at hw
      simp only [hAdef, h1]
      linarith
  have hB_le : ∀ x : Vec m, B (direction x) ≤ c := by
    intro x
    rcases eq_or_ne x 0 with h0 | h0
    · subst h0
      have : E_emb Hᗮ m hKm 0 = 0 := by simpa using E_emb_smul Hᗮ m hKm 0 0
      simp [hBdef, E_dir_zero, this, quadG]
    · have h1 := E_norm_direction h0
      have hw := hc2 _ (E_emb_mem Hᗮ m hKm (direction x))
      rw [E_norm_emb, h1, ← E_quadG_inner] at hw
      simp only [hBdef, h1]
      linarith
  -- pointwise decomposition
  have hq : ∀ y : Vec n, quadG G y = ‖(Cm y).1‖ ^ 2 * A (direction (Cm y).1) +
      ‖(Cm y).2‖ ^ 2 * B (direction (Cm y).2) := by
    intro y
    simp only [hAdef, hBdef]
    rw [E_hom, E_hom, hCm, E_emb_co, E_emb_co]
    exact E_quadG_split G hG H hinv y
  set T : ℝ × ℝ → ℝ := fun r => (r.1 ^ 2 - r.2 ^ 2) / (r.1 ^ 2 + r.2 ^ 2) with hTdef
  have hTm : Measurable T := by fun_prop
  have ht : ∀ y : Vec n, tH n H y = T (‖(Cm y).1‖, ‖(Cm y).2‖) := by
    intro y
    simp only [hTdef, hCm, E_norm_co]
    exact E_tH_eq H y
  have hkap := E_cont_kap n k hn4
  set Φ : ℕ → ℝ × ℝ → ℝ := fun i r =>
    (r.1 ^ 2) ^ i * (r.2 ^ 2) ^ (k - i) * kap n k (T r) * (k.choose i : ℝ) with hΦdef
  have hΦm : ∀ i, Measurable (Φ i) := fun i => by
    have := hkap.measurable.comp hTm
    simp only [hΦdef]
    exact (((measurable_fst.pow_const 2).pow_const i).mul
      ((measurable_snd.pow_const 2).pow_const (k - i))).mul this |>.mul measurable_const
  have hNm : Measurable fun p : Vec m × Vec m => (‖p.1‖, ‖p.2‖) :=
    (measurable_norm.comp measurable_fst).prodMk (measurable_norm.comp measurable_snd)
  set f : ℕ → Vec n → ℝ := fun i x => (k.choose i : ℝ) *
    (kap n k (reflForm n H x) * (E_pi k i).eval (reflForm n H x)) with hfdef
  have hfc : ∀ i, Continuous (f i) := fun i =>
    continuous_const.mul ((hkap.comp (E_continuous_reflForm n H)).mul
      ((E_pi k i).continuous.comp (E_continuous_reflForm n H)))
  have hΦpt : ∀ i ∈ Finset.range (k + 1), ∀ y : Vec n,
      Φ i (‖(Cm y).1‖, ‖(Cm y).2‖) = ‖y‖ ^ (2 * k) * f i (direction y) := by
    intro i hi y
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hT := ht y
    simp only [hΦdef, hfdef]
    change _ = ‖y‖ ^ (2 * k) * ((k.choose i : ℝ) *
      (kap n k (tH n H y) * (E_pi k i).eval (tH n H y)))
    rw [hT, E_pi_eval k i hik]
    simp only [hCm, E_norm_co, hTdef]
    set a := ‖H.starProjection y‖ ^ 2 with ha
    set b := ‖Hᗮ.starProjection y‖ ^ 2 with hb
    have hy : ‖y‖ ^ (2 * k) = (a + b) ^ k := by
      rw [pow_mul, Submodule.norm_sq_eq_add_norm_sq_starProjection y H]
    obtain ⟨h1, h2⟩ := E_ab (sq_nonneg ‖H.starProjection y‖) (sq_nonneg ‖Hᗮ.starProjection y‖)
    have hpow : (a + b) ^ k = (a + b) ^ i * (a + b) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hik]
    have key : a ^ i * b ^ (k - i) = (a + b) ^ k * (((1 + (a - b) / (a + b)) / 2) ^ i *
        ((1 - (a - b) / (a + b)) / 2) ^ (k - i)) := by
      calc a ^ i * b ^ (k - i) = ((a + b) * ((1 + (a - b) / (a + b)) / 2)) ^ i *
            ((a + b) * ((1 - (a - b) / (a + b)) / 2)) ^ (k - i) := by rw [← h1, ← h2]
        _ = _ := by rw [hpow, mul_pow, mul_pow]; ring
    rw [hy, key]
    ring
  have hΦI : ∀ i ∈ Finset.range (k + 1),
      Integrable (fun p : Vec m × Vec m => Φ i (‖p.1‖, ‖p.2‖)) μ := by
    intro i hi
    have hmeas : Measurable fun p : Vec m × Vec m => Φ i (‖p.1‖, ‖p.2‖) := (hΦm i).comp hNm
    rw [← hmap, integrable_map_measure hmeas.aestronglyMeasurable hCmeas.aemeasurable]
    have e : ((fun p : Vec m × Vec m => Φ i (‖p.1‖, ‖p.2‖)) ∘ Cm) =
        fun y => ‖y‖ ^ (2 * k) * f i (direction y) := funext fun y => hΦpt i hi y
    rw [e]
    obtain ⟨C, -, hC⟩ := E_bound_dir (f i) (hfc i)
    exact (E_int_pow n (2 * k)).mul_bdd
      ((hfc i).measurable.comp (E_measurable_direction n)).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hC y)
  have hΦv : ∀ i ∈ Finset.range (k + 1), ∫ p, Φ i (‖p.1‖, ‖p.2‖) ∂μ =
      Mk n k * ((k.choose i : ℝ) * ((E_pi k i).coeff k * (Nk n k / lead n k))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hmeas : Measurable fun p : Vec m × Vec m => Φ i (‖p.1‖, ‖p.2‖) := (hΦm i).comp hNm
    rw [← htrans _ hmeas]
    have e : ∀ y, Φ i (‖(Cm y).1‖, ‖(Cm y).2‖) =
        (fun r : ℝ => r ^ (2 * k)) ‖y‖ * f i (direction y) := fun y => hΦpt i hi y
    simp_rw [e]
    rw [E_radial n (by omega) (fun r => r ^ (2 * k)) (by fun_prop) (E_int_pow n (2 * k)) (f i)
      (hfc i)]
    congr 1
    simp only [hfdef]
    rw [integral_const_mul]
    congr 1
    exact E_coeffInt n hn hn4 H hH k hk (E_pi k i) (E_pi_deg k i hik)
  have hexp : ∀ y : Vec n, quadG G y ^ k * kap n k (tH n H y) =
      ∑ i ∈ Finset.range (k + 1), Φ i (‖(Cm y).1‖, ‖(Cm y).2‖) *
        (A (direction (Cm y).1) ^ i * B (direction (Cm y).2) ^ (k - i)) := by
    intro y
    rw [hq y, ht y, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hΦdef]
    rw [mul_pow, mul_pow]
    ring
  have hFm : Measurable fun p : Vec m × Vec m => ∑ i ∈ Finset.range (k + 1),
      Φ i (‖p.1‖, ‖p.2‖) * (A (direction p.1) ^ i * B (direction p.2) ^ (k - i)) :=
    Finset.measurable_sum _ fun i _ => ((hΦm i).comp hNm).mul
      (((hAc.pow i).measurable.comp ((E_measurable_direction m).comp measurable_fst)).mul
        ((hBc.pow (k - i)).measurable.comp ((E_measurable_direction m).comp measurable_snd)))
  have hI2 : ∫ y, quadG G y ^ k * kap n k (tH n H y) ∂(gaussVec n) =
      ∑ i ∈ Finset.range (k + 1), Mk n k * ((k.choose i : ℝ) * ((E_pi k i).coeff k *
        (Nk n k / lead n k))) * (∫ x, A (direction x) ^ i ∂(gaussVec m)) *
          (∫ x, B (direction x) ^ (k - i) ∂(gaussVec m)) := by
    simp_rw [hexp]
    rw [htrans _ hFm, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(E_fact m hm1 (Φ i) (hΦm i) (hΦI i hi) (fun x => A x ^ i) (fun x => B x ^ (k - i))
        (hAc.pow i) (hBc.pow _)).2, hΦv i hi]
    · intro i hi
      exact (E_fact m hm1 (Φ i) (hΦm i) (hΦI i hi) (fun x => A x ^ i) (fun x => B x ^ (k - i))
        (hAc.pow i) (hBc.pow _)).1
  set EA := ∫ x, A (direction x) ∂(gaussVec m) with hEAdef
  set EB := ∫ x, B (direction x) ∂(gaussVec m) with hEBdef
  set NL := Nk n k / lead n k with hNLdef
  have hJ : ∫ p, (A (direction p.1) - B (direction p.2)) ^ k ∂μ =
      ∑ i ∈ Finset.range (k + 1), (∫ x, A (direction x) ^ i ∂(gaussVec m)) *
        ((-1) ^ (k - i) * ∫ x, B (direction x) ^ (k - i) ∂(gaussVec m)) * (k.choose i : ℝ) := by
    have e : ∀ p : Vec m × Vec m, (A (direction p.1) - B (direction p.2)) ^ k =
        ∑ i ∈ Finset.range (k + 1), (A (direction p.1) ^ i *
          ((-1) ^ (k - i) * B (direction p.2) ^ (k - i))) * (k.choose i : ℝ) := by
      intro p
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_pow]
    simp_rw [e]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_prod_mul (fun x => A (direction x) ^ i)
        (fun x => (-1) ^ (k - i) * B (direction x) ^ (k - i)), integral_const_mul]
    · intro i _
      exact (Integrable.mul_prod (E_int_dir (gaussVec m) (fun x => A x ^ i) (hAc.pow i)
        (fun x => x) measurable_id)
        ((E_int_dir (gaussVec m) (fun x => B x ^ (k - i)) (hBc.pow (k - i))
          (fun x => x) measurable_id).const_mul _)).mul_const _
  have hmain : ∫ y, quadG G y ^ k * kap n k (tH n H y) ∂(gaussVec n) =
      Mk n k * (2 : ℝ)⁻¹ ^ k * NL * ∫ p, (A (direction p.1) - B (direction p.2)) ^ k ∂μ := by
    rw [hI2, hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [E_pi_coeff k i hik]
    ring
  have hEAc : c ≤ EA := by
    have := integral_mono (integrable_const c)
      (E_int_dir (gaussVec m) A hAc (fun x => x) measurable_id) (fun x => hA_ge x)
    simpa using this
  have hEBc : EB ≤ c := by
    have := integral_mono (E_int_dir (gaussVec m) B hBc (fun x => x) measurable_id)
      (integrable_const c) (fun x => hB_le x)
    simpa using this
  set x0 := EA - EB with hx0def
  have hx0 : 0 ≤ x0 := by linarith
  have hIA : Integrable (fun p : Vec m × Vec m => A (direction p.1)) μ :=
    E_int_dir μ A hAc Prod.fst measurable_fst
  have hIB : Integrable (fun p : Vec m × Vec m => B (direction p.2)) μ :=
    E_int_dir μ B hBc Prod.snd measurable_snd
  have hD : Integrable (fun p : Vec m × Vec m => A (direction p.1) - B (direction p.2)) μ :=
    hIA.sub hIB
  have hDint : ∫ p, (A (direction p.1) - B (direction p.2)) ∂μ = x0 := by
    rw [integral_sub hIA hIB, integral_fun_fst (fun x => A (direction x)),
      integral_fun_snd (fun x => B (direction x))]
    simp [hx0def, hEAdef, hEBdef]
  have hDk : Integrable (fun p : Vec m × Vec m => (A (direction p.1) - B (direction p.2)) ^ k) μ := by
    obtain ⟨CA, hCA0, hCA⟩ := E_bound_dir A hAc
    obtain ⟨CB, hCB0, hCB⟩ := E_bound_dir B hBc
    refine Integrable.of_bound (hD.aestronglyMeasurable.pow k) ((CA + CB) ^ k)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    exact (abs_sub _ _).trans (add_le_add (hCA _) (hCB _))
  have hJge : x0 ^ k ≤ ∫ p, (A (direction p.1) - B (direction p.2)) ^ k ∂μ := by
    have hD' : Integrable (fun p : Vec m × Vec m =>
        A (direction p.1) - B (direction p.2) - x0) μ := hD.sub (integrable_const x0)
    have hD'' : Integrable (fun p : Vec m × Vec m =>
        (k : ℝ) * x0 ^ (k - 1) * (A (direction p.1) - B (direction p.2) - x0)) μ :=
      hD'.const_mul _
    have hmono := integral_mono
      (f := fun p : Vec m × Vec m => x0 ^ k + k * x0 ^ (k - 1) *
        ((A (direction p.1) - B (direction p.2)) - x0))
      ((integrable_const _).add hD'') hDk
      (fun p => E_tangent k (sub_nonneg.2 ((hB_le _).trans (hA_ge _))) hx0)
    have hval : ∫ p, (x0 ^ k + k * x0 ^ (k - 1) *
        ((A (direction p.1) - B (direction p.2)) - x0)) ∂μ = x0 ^ k := by
      rw [integral_add (integrable_const _) hD'', integral_const, integral_const_mul,
        integral_sub hD (integrable_const _), integral_const, hDint]
      simp
    rw [hval] at hmono
    exact hmono
  have hMk1 : ∫ x : Vec m, ‖x‖ ^ 2 ∂(gaussVec m) = m := by
    have h := E_Mk_eq m 1
    simp only [Mk, mul_one, ascPochhammer_one, Polynomial.eval_X, pow_one] at h
    rw [h]; ring
  have hEA : (m : ℝ) * EA = (G * projMat H).trace := by
    have h1 := E_radial m hm1 (fun r => r ^ 2) (by fun_prop) (E_int_pow m 2) A hAc
    rw [hMk1] at h1
    rw [hEAdef, ← h1]
    have e1 : ∀ x : Vec m, ‖x‖ ^ 2 * A (direction x) = quadG G (E_emb H m hHm x) :=
      fun x => E_hom G H m hHm c x
    simp_rw [e1]
    have e2 : ∫ x, quadG G (E_emb H m hHm x) ∂(gaussVec m) =
        ∫ p, quadG G (E_emb H m hHm p.1) ∂μ := by
      rw [hμ, integral_fun_fst (fun x => quadG G (E_emb H m hHm x))]; simp
    rw [e2, ← htrans (fun p => quadG G (E_emb H m hHm p.1))
      (((E_continuous_quadG G).comp (E_continuous_emb H m hHm)).measurable.comp measurable_fst)]
    simp only [hCm, E_emb_co]
    exact E_quad_trace H G
  have hEB : (m : ℝ) * EB = (G * projMat Hᗮ).trace := by
    have h1 := E_radial m hm1 (fun r => r ^ 2) (by fun_prop) (E_int_pow m 2) B hBc
    rw [hMk1] at h1
    rw [hEBdef, ← h1]
    have e1 : ∀ x : Vec m, ‖x‖ ^ 2 * B (direction x) = quadG G (E_emb Hᗮ m hKm x) :=
      fun x => E_hom G Hᗮ m hKm c x
    simp_rw [e1]
    have e2 : ∫ x, quadG G (E_emb Hᗮ m hKm x) ∂(gaussVec m) =
        ∫ p, quadG G (E_emb Hᗮ m hKm p.2) ∂μ := by
      rw [hμ, integral_fun_snd (fun x => quadG G (E_emb Hᗮ m hKm x))]; simp
    rw [e2, ← htrans (fun p => quadG G (E_emb Hᗮ m hKm p.2))
      (((E_continuous_quadG G).comp (E_continuous_emb Hᗮ m hKm)).measurable.comp measurable_snd)]
    simp only [hCm, E_emb_co]
    exact E_quad_trace Hᗮ G
  have htrS : trS G = m * x0 := by
    rw [E_trS_eq G, hx0def, mul_sub, hEA, hEB]
  have hNL : 0 ≤ NL := (div_pos (Nk_pos n hn hn4 k) (lead_pos n k hn4)).le
  have hMk0 : 0 ≤ Mk n k := integral_nonneg fun y => by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hnR : (n : ℝ) = 2 * m := by rw [hm]; push_cast; ring
  refine ⟨by rw [htrS]; exact mul_nonneg hmR.le hx0, ?_⟩
  rw [hmain]
  have e3 : trS G / n = (2 : ℝ)⁻¹ * x0 := by
    rw [htrS, hnR]; field_simp
  rw [e3, mul_pow]
  calc Mk n k * ((2 : ℝ)⁻¹ ^ k * x0 ^ k) * Nk n k / lead n k
      = Mk n k * (2 : ℝ)⁻¹ ^ k * NL * x0 ^ k := by rw [hNLdef]; ring
    _ ≤ Mk n k * (2 : ℝ)⁻¹ ^ k * NL * ∫ p, (A (direction p.1) - B (direction p.2)) ^ k ∂μ :=
        mul_le_mul_of_nonneg_left hJge (mul_nonneg (mul_nonneg hMk0 (by positivity)) hNL)

end ModE6


theorem perG_lower (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) (G : Mat n)
    (hG : G.IsHermitian) (hH : Module.finrank ℝ (topHalf n G) = n / 2) :
    0 ≤ trS G ∧
      Mk n k * (trS G / n) ^ k * Nk n k / lead n k ≤
        ∫ y, quadG G y ^ k * kap n k (tH n (topHalf n G) y) ∂(gaussVec n) :=
  E_perG n k hn hn4 hk G hG hH

theorem Mk_ge (n k : ℕ) (hn4 : 4 ≤ n) : (k.factorial : ℝ) * lead n k ≤ Mk n k :=
  E_Mk_ge n k hn4


-- ===== module F =====

section FAux
open Matrix

lemma F_hd (p p' : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t) (t : ℝ) :
    HasDerivAt (fun t => p t * Real.exp (t ^ 2 / 2)) ((p' t + p t * t) * Real.exp (t ^ 2 / 2)) t := by
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
    have := (Real.hasDerivAt_exp (t ^ 2 / 2)).comp t ((hasDerivAt_pow 2 t).div_const 2)
    exact this.congr_deriv (by push_cast; ring)
  exact ((hp t).mul h2).congr_deriv (by ring)

lemma F_iter4 : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
    fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  have e0 : (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (fun _ => (1:ℝ)) t * Real.exp (t ^ 2 / 2) := by
    funext t; simp
  have d1 : iteratedDeriv 1 (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_one, e0]; funext t
    exact ((F_hd (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1) t).congr_deriv (by ring)).deriv
  have d2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, d1]; funext t
    exact ((F_hd (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t) t).congr_deriv (by ring)).deriv
  have d3 : iteratedDeriv 3 (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_succ, d2]; funext t
    exact ((F_hd (fun t => 1 + t ^ 2) (fun t => 2 * t)
      (fun t => ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by ring)) t).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, d3]; funext t
  exact ((F_hd (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2)
      (fun t => (((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv (by simp)) t).congr_deriv (by ring)).deriv

lemma F_mom (k : ℕ) : ∫ x, x ^ k ∂(gaussianReal 0 1) =
    iteratedDeriv k (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1)
    (by rw [integrableExpSet_id_gaussianReal]; simp) k
  rw [mgf_id_gaussianReal] at h
  have e : (fun t : ℝ => Real.exp (0 * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2)) = fun t => Real.exp (t ^ 2 / 2) := by
    funext t; simp
  rw [e] at h
  rw [h]; rfl

lemma F_mom4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  rw [F_mom, F_iter4]; simp

lemma F_d2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  have e0 : (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => (fun _ => (1:ℝ)) t * Real.exp (t ^ 2 / 2) := by
    funext t; simp
  have d1 : iteratedDeriv 1 (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
    rw [iteratedDeriv_one, e0]; funext t
    exact ((F_hd (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1) t).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, d1]; funext t
  exact ((F_hd (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t) t).congr_deriv (by ring)).deriv

lemma F_mom2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  rw [F_mom, F_d2]; simp

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All finite moments. -/
def F_AllLp (P : Measure Ω) (f : Ω → ℝ) : Prop := ∀ p : ENNReal, p ≠ ⊤ → MemLp f p P

lemma F_holder_two (p : ENNReal) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma F_AllLp.mul {f g : Ω → ℝ} (hf : F_AllLp P f) (hg : F_AllLp P g) :
    F_AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hp
  have := F_holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma F_AllLp.add {f g : Ω → ℝ} (hf : F_AllLp P f) (hg : F_AllLp P g) :
    F_AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma F_AllLp.const_mul {f : Ω → ℝ} (hf : F_AllLp P f) (c : ℝ) :
    F_AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma F_AllLp.const [IsFiniteMeasure P] (c : ℝ) : F_AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma F_AllLp.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, F_AllLp P (f i)) : F_AllLp P (fun x => ∑ i ∈ s, f i x) := by
  intro p hp
  exact memLp_finsetSum s (fun i hi => hf i hi p hp)

lemma F_AllLp.pow [IsFiniteMeasure P] {f : Ω → ℝ} (hf : F_AllLp P f) (k : ℕ) :
    F_AllLp P (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using F_AllLp.const (P := P) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

lemma F_AllLp.integrable {f : Ω → ℝ} (hf : F_AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

lemma F_AllLp.aesm {f : Ω → ℝ} (hf : F_AllLp P f) : AEStronglyMeasurable f P :=
  (hf 1 ENNReal.one_ne_top).aestronglyMeasurable

end AllLp

/-- One row law. -/
noncomputable abbrev F_nu (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
/-- Raw array law. -/
noncomputable abbrev F_mu (n : ℕ) : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ : Fin n => F_nu n

lemma F_integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) : ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq] at hf ⊢
  rw [integral_map hφ.measurable.aemeasurable hf]

lemma F_allLp_nu {n : ℕ} (a : Fin n) : F_AllLp (F_nu n) (fun r => r a) :=
  fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving (measurePreserving_eval _ a)

lemma F_allLp_mu {n : ℕ} (i a : Fin n) : F_AllLp (F_mu n) (fun g => g i a) :=
  fun p hp => (F_allLp_nu a p hp).comp_measurePreserving (measurePreserving_eval _ i)

lemma F_nu_mul {n : ℕ} (a b : Fin n) :
    ∫ r, r a * r b ∂(F_nu n) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [F_integral_comp_mp (φ := fun r : Fin n → ℝ => r a) (f := fun t : ℝ => t * t)
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a) (by fun_prop)]
    simpa [sq] using F_mom2
  · have hind : IndepFun (fun r : Fin n → ℝ => r a) (fun r => r b) (F_nu n) :=
      (iIndepFun_pi (X := fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (F_allLp_nu a).aesm (F_allLp_nu b).aesm]
    rw [F_integral_comp_mp (φ := fun r : Fin n → ℝ => r a) (f := fun t : ℝ => t)
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a) (by fun_prop)]
    simp

lemma F_nu_sq_sq {n : ℕ} (a b : Fin n) :
    ∫ r, r a ^ 2 * r b ^ 2 ∂(F_nu n) = if a = b then 3 else 1 := by
  split_ifs with h
  · subst h
    rw [F_integral_comp_mp (φ := fun r : Fin n → ℝ => r a) (f := fun t : ℝ => t ^ 2 * t ^ 2)
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a) (by fun_prop)]
    rw [← F_mom4]; congr 1; funext t; ring
  · have hind : IndepFun (fun r : Fin n → ℝ => r a) (fun r => r b) (F_nu n) :=
      (iIndepFun_pi (X := fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)).indepFun h
    have hind2 := hind.comp (φ := fun t : ℝ => t ^ 2) (ψ := fun t : ℝ => t ^ 2) (by fun_prop) (by fun_prop)
    have h3 := hind2.integral_fun_mul_eq_mul_integral ((F_allLp_nu a).pow 2).aesm ((F_allLp_nu b).pow 2).aesm
    simp only [Function.comp_def] at h3
    rw [h3]
    rw [F_integral_comp_mp (φ := fun r : Fin n → ℝ => r a) (f := fun t : ℝ => t ^ 2)
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) a) (by fun_prop),
      F_integral_comp_mp (φ := fun r : Fin n → ℝ => r b) (f := fun t : ℝ => t ^ 2)
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) b) (by fun_prop), F_mom2]
    norm_num

lemma F_mu_four {n : ℕ} (i j a b : Fin n) :
    ∫ g, g i a * g j a * g i b * g j b ∂(F_mu n) =
      (if i = j then 1 else 0) + (if a = b then 1 else 0) + (if i = j ∧ a = b then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    rw [F_integral_comp_mp (φ := fun g : Fin n → Fin n → ℝ => g i)
      (f := fun r : Fin n → ℝ => r a * r a * r b * r b)
      (measurePreserving_eval (fun _ : Fin n => F_nu n) i) (by fun_prop)]
    have e : (fun r : Fin n → ℝ => r a * r a * r b * r b) = fun r => r a ^ 2 * r b ^ 2 := by
      funext r; ring
    rw [e, F_nu_sq_sq]
    by_cases hab : a = b <;> (simp [hab]; try norm_num)
  · have hind : IndepFun (fun g : Fin n → Fin n → ℝ => g i) (fun g => g j) (F_mu n) :=
      (iIndepFun_pi (X := fun _ : Fin n => (id : (Fin n → ℝ) → (Fin n → ℝ)))
        (fun _ => aemeasurable_id)).indepFun hij
    have hind2 := hind.comp (φ := fun r : Fin n → ℝ => r a * r b) (ψ := fun r : Fin n → ℝ => r a * r b)
      (by fun_prop) (by fun_prop)
    have e : (fun g : Fin n → Fin n → ℝ => g i a * g j a * g i b * g j b) =
        fun g => (g i a * g i b) * (g j a * g j b) := by funext g; ring
    have h3 := hind2.integral_fun_mul_eq_mul_integral ((F_allLp_mu i a).mul (F_allLp_mu i b)).aesm
      ((F_allLp_mu j a).mul (F_allLp_mu j b)).aesm
    simp only [Function.comp_def] at h3
    rw [e, h3]
    rw [F_integral_comp_mp (φ := fun g : Fin n → Fin n → ℝ => g i) (f := fun r : Fin n → ℝ => r a * r b)
      (measurePreserving_eval (fun _ : Fin n => F_nu n) i) (by fun_prop),
      F_integral_comp_mp (φ := fun g : Fin n → Fin n → ℝ => g j) (f := fun r : Fin n → ℝ => r a * r b)
      (measurePreserving_eval (fun _ : Fin n => F_nu n) j) (by fun_prop), F_nu_mul]
    split_ifs <;> simp_all


lemma F_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]

lemma F_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  obtain ⟨U, h1, h2, hXe⟩ := F_spec hX.1
  have hZ : (Uᵀ * Y * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same U
  have hd0 : ∀ i, 0 ≤ hX.1.eigenvalues i := hX.eigenvalues_nonneg
  generalize hX.1.eigenvalues = d at hXe hd0
  subst hXe
  have e : ((U * diagonal d * Uᵀ) * Y).trace = (diagonal d * (Uᵀ * Y * U)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, diagonal_mul]
  exact mul_nonneg (hd0 i) hZ.diag_nonneg


section KyFan
variable {n : ℕ}

lemma F_vec_eq_sum (z : Vec n) : z = ∑ j, z j • EuclideanSpace.single j (1:ℝ) := by
  ext i; simp [Pi.single_apply]

lemma F_projMat_mulVec (E : Submodule ℝ (Vec n)) (x : Fin n → ℝ) :
    projMat E *ᵥ x = WithLp.ofLp (E.starProjection (WithLp.toLp 2 x)) := by
  ext i
  conv_rhs => rw [F_vec_eq_sum (WithLp.toLp 2 x), map_sum]
  simp [projMat, Matrix.mulVec, dotProduct, mul_comm]

lemma F_projMat_transpose (E : Submodule ℝ (Vec n)) : (projMat E)ᵀ = projMat E := by
  ext i j
  simp only [transpose_apply, projMat]
  have h1 : E.starProjection (EuclideanSpace.single j (1:ℝ)) i =
      inner ℝ (EuclideanSpace.single i (1:ℝ)) (E.starProjection (EuclideanSpace.single j 1)) := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : E.starProjection (EuclideanSpace.single i (1:ℝ)) j =
      inner ℝ (EuclideanSpace.single j (1:ℝ)) (E.starProjection (EuclideanSpace.single i 1)) := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2, ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]

lemma F_projMat_mul_self (E : Submodule ℝ (Vec n)) : projMat E * projMat E = projMat E := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, F_projMat_mulVec, F_projMat_mulVec]
  simp only [WithLp.toLp_ofLp]
  rw [Submodule.starProjection_eq_self_iff.mpr (E.starProjection_apply_mem _)]

lemma F_projMat_trace (E : Submodule ℝ (Vec n)) :
    (projMat E).trace = (Module.finrank ℝ E : ℝ) := by
  have hP : LinearMap.IsProj E (E.starProjection : Vec n →ₗ[ℝ] Vec n) :=
    ⟨fun x => E.starProjection_apply_mem x, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have := hP.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis] at this
  rw [← this]
  congr 1

lemma F_inner_lin (G : Mat n) (y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 y : Vec n) (Matrix.toEuclideanLin G (WithLp.toLp 2 y)) = y ⬝ᵥ G *ᵥ y := by
  change (G *ᵥ y) ⬝ᵥ star y = _
  rw [star_trivial, dotProduct_comm]

lemma F_norm_sq (y : Fin n → ℝ) : ‖(WithLp.toLp 2 y : Vec n)‖ ^ 2 = y ⬝ᵥ y := by
  rw [← real_inner_self_eq_norm_sq]
  change y ⬝ᵥ star y = _
  rw [star_trivial]

lemma F_sandwich (R S X : Mat n) (hR : Rᵀ = R) (v : Fin n → ℝ) :
    v ⬝ᵥ (R * X * S) *ᵥ v = (R *ᵥ v) ⬝ᵥ X *ᵥ (S *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.mulVec_transpose, hR]

lemma F_psd_sandwich (R B : Mat n) (hR : Rᵀ = R) (hB : Bᵀ = B)
    (h : ∀ x : Fin n → ℝ, 0 ≤ (R *ᵥ x) ⬝ᵥ B *ᵥ (R *ᵥ x)) : (R * B * R).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, hR, hB, Matrix.mul_assoc]
  · rw [star_trivial, F_sandwich R R B hR]; exact h x

lemma F_kyfan (H : Submodule ℝ (Vec n)) (hH : 2 * Module.finrank ℝ H = n) (G : Mat n)
    (hG : Gᵀ = G) (hinv : ∀ v ∈ H, Matrix.toEuclideanLin G v ∈ H) (c : ℝ)
    (hc1 : ∀ v ∈ H, c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin G v))
    (hc2 : ∀ v ∈ Hᗮ, inner ℝ v (Matrix.toEuclideanLin G v) ≤ c * ‖v‖ ^ 2)
    (M : Mat n) (hMt : Mᵀ = M) (htr : M.trace = 0)
    (hb : ∀ v : Fin n → ℝ, |v ⬝ᵥ M *ᵥ v| ≤ v ⬝ᵥ v) :
    (G * M).trace ≤ (G * ((2 : ℝ) • projMat H - 1)).trace := by
  set P := projMat H with hPdef
  have hPt : Pᵀ = P := F_projMat_transpose H
  have hPP : P * P = P := F_projMat_mul_self H
  -- G commutes with P
  have hsym : ∀ u w : Vec n, inner ℝ u (Matrix.toEuclideanLin G w) =
      inner ℝ (Matrix.toEuclideanLin G u) w := by
    intro u w
    change (G *ᵥ WithLp.ofLp w) ⬝ᵥ star (WithLp.ofLp u) = WithLp.ofLp w ⬝ᵥ star (G *ᵥ WithLp.ofLp u)
    rw [star_trivial, star_trivial, dotProduct_comm, Matrix.dotProduct_mulVec, ← hG,
      Matrix.vecMul_transpose, dotProduct_comm, hG]
  have hcomm : ∀ v : Vec n, H.starProjection (Matrix.toEuclideanLin G v) =
      Matrix.toEuclideanLin G (H.starProjection v) := by
    intro v
    have hv : v = H.starProjection v + (v - H.starProjection v) := by abel
    have hq : v - H.starProjection v ∈ Hᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hGq : Matrix.toEuclideanLin G (v - H.starProjection v) ∈ Hᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [hsym]
      exact (Submodule.mem_orthogonal _ _).1 hq _ (hinv u hu)
    conv_lhs => rw [hv, map_add, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr (hinv _ (H.starProjection_apply_mem v)),
      (H.starProjection_apply_eq_zero_iff).mpr hGq, add_zero]
  have hGP : G * P = P * G := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, F_projMat_mulVec, F_projMat_mulVec]
    have := hcomm (WithLp.toLp 2 x)
    change G *ᵥ WithLp.ofLp (H.starProjection (WithLp.toLp 2 x)) =
      WithLp.ofLp (H.starProjection (Matrix.toEuclideanLin G (WithLp.toLp 2 x)))
    rw [this]; rfl
  obtain ⟨Q, hQdef⟩ : ∃ Q : Mat n, Q = 1 - P := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Mat n, A = G - c • (1 : Mat n) := ⟨_, rfl⟩
  have hQt : Qᵀ = Q := by rw [hQdef, transpose_sub, transpose_one, hPt]
  have hAt : Aᵀ = A := by rw [hAdef, transpose_sub, transpose_smul, transpose_one, hG]
  have hAP : A * P = P * A := by
    rw [hAdef, Matrix.sub_mul, Matrix.mul_sub, hGP, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have hAQ : A * Q = Q * A := by
    rw [hQdef, Matrix.mul_sub, Matrix.sub_mul, hAP, Matrix.mul_one, Matrix.one_mul]
  have hQQ : Q * Q = Q := by
    rw [hQdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have hPmem : ∀ x, (WithLp.toLp 2 (P *ᵥ x) : Vec n) ∈ H := by
    intro x; rw [F_projMat_mulVec]; simp
  have hQmem : ∀ x, (WithLp.toLp 2 (Q *ᵥ x) : Vec n) ∈ Hᗮ := by
    intro x
    rw [hQdef, Matrix.sub_mulVec, Matrix.one_mulVec, F_projMat_mulVec]
    have : (WithLp.toLp 2 (x - WithLp.ofLp (H.starProjection (WithLp.toLp 2 x))) : Vec n) =
        WithLp.toLp 2 x - H.starProjection (WithLp.toLp 2 x) := rfl
    rw [this]; exact Submodule.sub_starProjection_mem_orthogonal _
  have hquadA : ∀ y : Fin n → ℝ, y ⬝ᵥ A *ᵥ y = y ⬝ᵥ G *ᵥ y - c * (y ⬝ᵥ y) := by
    intro y
    rw [hAdef, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hX1 : (P * A * P).PosSemidef := F_psd_sandwich P A hPt hAt (fun x => by
    rw [hquadA]
    have := hc1 _ (hPmem x)
    rw [F_inner_lin, F_norm_sq] at this
    linarith)
  have hY1 : (P * (1 - M) * P).PosSemidef := F_psd_sandwich P (1 - M) hPt
    (by rw [transpose_sub, transpose_one, hMt]) (fun x => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have := hb (P *ᵥ x)
      linarith [le_abs_self ((P *ᵥ x) ⬝ᵥ M *ᵥ (P *ᵥ x))])
  have hX2 : (Q * (-A) * Q).PosSemidef := F_psd_sandwich Q (-A) hQt
    (by rw [transpose_neg, hAt]) (fun x => by
      rw [Matrix.neg_mulVec, dotProduct_neg, hquadA]
      have := hc2 _ (hQmem x)
      rw [F_inner_lin, F_norm_sq] at this
      linarith)
  have hY2 : (Q * (1 + M) * Q).PosSemidef := F_psd_sandwich Q (1 + M) hQt
    (by rw [transpose_add, transpose_one, hMt]) (fun x => by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      have := hb (Q *ᵥ x)
      linarith [neg_abs_le ((Q *ᵥ x) ⬝ᵥ M *ᵥ (Q *ᵥ x))])
  have T1 := F_trace_mul_nonneg hX1 hY1
  have T2 := F_trace_mul_nonneg hX2 hY2
  have hAPP : A * P * P = A * P := by rw [Matrix.mul_assoc, hPP]
  have hAQQ : A * Q * Q = A * Q := by rw [Matrix.mul_assoc, hQQ]
  have e1 : (P * A * P * (P * (1 - M) * P)).trace = (A * P).trace - (A * P * M).trace := by
    have h1 : P * A * P = A * P := by rw [← hAP, Matrix.mul_assoc, hPP]
    have h2 : P * (1 - M) * P = P - P * M * P := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP]
    rw [h1, h2, Matrix.mul_sub, trace_sub]
    simp only [← Matrix.mul_assoc, hAPP]
    congr 1
    rw [Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [← hAP, hAPP]
  have e2 : (Q * (-A) * Q * (Q * (1 + M) * Q)).trace = -(A * Q).trace - (A * Q * M).trace := by
    have h1 : Q * (-A) * Q = -(A * Q) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← hAQ, Matrix.mul_assoc, hQQ]
    have h2 : Q * (1 + M) * Q = Q + Q * M * Q := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hQQ]
    have t : (A * Q * M * Q).trace = (A * Q * M).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [← hAQ, hAQQ]
    rw [h1, h2, Matrix.neg_mul, trace_neg, Matrix.mul_add, trace_add, neg_add, sub_eq_add_neg]
    simp only [← Matrix.mul_assoc, hAQQ]
    rw [t]
  rw [e1] at T1
  rw [e2] at T2
  have htrP := F_projMat_trace H
  rw [← hPdef] at htrP
  have hn' : (n : ℝ) = 2 * (Module.finrank ℝ H : ℝ) := by exact_mod_cast hH.symm
  simp only [hAdef, hQdef, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin] at T1 T2 ⊢
  have k1 : c * (n : ℝ) = 2 * (c * trace P) := by rw [htrP, hn']; ring
  rw [htr] at T2
  linarith



lemma F_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (d e : ι → ℝ) :
    U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) = U * diagonal (fun k => d k * e k) * Uᵀ := by
  have : U * diagonal d * Uᵀ * (U * diagonal e * Uᵀ) = U * diagonal d * (Uᵀ * U) * diagonal e * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

lemma F_conj_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1)
    (d : ι → ℝ) : (U * diagonal d * Uᵀ).trace = ∑ k, d k := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

lemma F_conj_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (d : ι → ℝ) :
    (U * diagonal d * Uᵀ)ᵀ = U * diagonal d * Uᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

lemma F_conj_quad_le {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1)
    (d : ι → ℝ) (hd : ∀ k, d k ≤ 1) (a : ι → ℝ) :
    a ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ a ≤ a ⬝ᵥ a := by
  have h1 : a ⬝ᵥ (U * diagonal d * Uᵀ) *ᵥ a = (Uᵀ *ᵥ a) ⬝ᵥ diagonal d *ᵥ (Uᵀ *ᵥ a) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have h2 : a ⬝ᵥ a = (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ a) := by
    conv_rhs => rw [Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  rw [h1, h2]
  set y := Uᵀ *ᵥ a
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_le_sum fun k _ => ?_
  have := hd k
  nlinarith [mul_self_nonneg (y k)]

end KyFan

section TestMatrix
variable {n : ℕ}

/-- indicator of the first half of indices -/
noncomputable def F_e1 (n : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < n / 2 then 1 else 0
/-- indicator of the second half -/
noncomputable def F_e2 (n : ℕ) (i : Fin n) : ℝ := 1 - F_e1 n i
/-- the off-diagonal block -/
noncomputable def F_B (G : Mat n) : Mat n := diagonal (F_e1 n) * G * diagonal (F_e2 n)
noncomputable def F_Q1 (G : Mat n) : ℝ := ∑ i, ∑ a, F_B G i a ^ 2
noncomputable def F_Q2 (G : Mat n) : ℝ := ∑ i, ∑ j, (∑ a, F_B G i a * F_B G j a) ^ 2

lemma F_B_apply (G : Mat n) (i a : Fin n) : F_B G i a = F_e1 n i * G i a * F_e2 n a := by
  simp [F_B, diagonal_mul, mul_diagonal]

lemma F_e1_sq (i : Fin n) : F_e1 n i * F_e1 n i = F_e1 n i := by
  unfold F_e1; split_ifs <;> norm_num
lemma F_e2_sq (i : Fin n) : F_e2 n i * F_e2 n i = F_e2 n i := by
  unfold F_e2 F_e1; split_ifs <;> norm_num
lemma F_e12 (i : Fin n) : F_e1 n i * F_e2 n i = 0 := by
  unfold F_e2 F_e1; split_ifs <;> norm_num

lemma F_dot_le (u b : Fin n → ℝ) : |2 * (u ⬝ᵥ b)| ≤ u ⬝ᵥ u + b ⬝ᵥ b := by
  have h1 : 0 ≤ ∑ i, (u i + b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, (u i - b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : ∑ i, (u i + b i) ^ 2 = u ⬝ᵥ u + b ⬝ᵥ b + 2 * (u ⬝ᵥ b) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (u i - b i) ^ 2 = u ⬝ᵥ u + b ⬝ᵥ b - 2 * (u ⬝ᵥ b) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [abs_le]; constructor <;> linarith

lemma F_sqrt_ineq (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    3 * t * c - t ^ 3 * c ^ 2 ≤ 2 * Real.sqrt c := by
  have hs := Real.sqrt_nonneg c
  have hcs : c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc).symm
  set s := Real.sqrt c
  rw [hcs]
  have : 0 ≤ s * ((t * s - 1) ^ 2 * (t * s + 2)) :=
    mul_nonneg hs (mul_nonneg (sq_nonneg _) (by positivity))
  nlinarith [this]

lemma F_pointwise (G : Mat n) (hG : Gᵀ = G) (T : ℝ)
    (hKF : ∀ M : Mat n, Mᵀ = M → M.trace = 0 → (∀ v : Fin n → ℝ, |v ⬝ᵥ M *ᵥ v| ≤ v ⬝ᵥ v) →
      (G * M).trace ≤ T) (t : ℝ) (ht : 0 ≤ t) :
    3 * t * F_Q1 G - t ^ 3 * F_Q2 G ≤ T := by
  obtain ⟨D1, hD1⟩ : ∃ D : Mat n, D = diagonal (F_e1 n) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D : Mat n, D = diagonal (F_e2 n) := ⟨_, rfl⟩
  have hD1t : D1ᵀ = D1 := by rw [hD1, diagonal_transpose]
  have hD2t : D2ᵀ = D2 := by rw [hD2, diagonal_transpose]
  have hD22 : D2 * D2 = D2 := by
    rw [hD2, diagonal_mul_diagonal]; congr 1; funext i; exact F_e2_sq i
  have hD21 : D2 * D1 = 0 := by
    rw [hD2, hD1, diagonal_mul_diagonal]
    rw [show (fun i => F_e2 n i * F_e1 n i) = fun _ => (0:ℝ) by
      funext i; rw [mul_comm]; exact F_e12 i]
    exact diagonal_zero
  obtain ⟨B, hB⟩ : ∃ B : Mat n, B = D1 * G * D2 := ⟨_, rfl⟩
  have hBF : B = F_B G := by rw [hB, hD1, hD2]; rfl
  have hCh : (B * Bᴴ).IsHermitian := isHermitian_mul_conjTranspose_self B
  have hc0 : ∀ k, 0 ≤ hCh.eigenvalues k := eigenvalues_self_mul_conjTranspose_nonneg B
  obtain ⟨U, hU1, hU2, hCe⟩ := F_spec hCh
  generalize hCh.eigenvalues = c at hc0 hCe
  rw [conjTranspose_eq_transpose_of_trivial] at hCe
  obtain ⟨K, hK⟩ : ∃ K : Mat n, K = U * diagonal (fun k => (Real.sqrt (c k))⁻¹) * Uᵀ := ⟨_, rfl⟩
  have hKt : Kᵀ = K := by rw [hK, F_conj_transpose]
  obtain ⟨W, hW⟩ : ∃ W : Mat n, W = D1 * K * B := ⟨_, rfl⟩
  have hBBt : B * Bᵀ = B * (G * D1) := by
    rw [hB, transpose_mul, transpose_mul, hD1t, hD2t, hG]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D2 D2, hD22]
  have htrW : W.trace = 0 := by
    have : W = D1 * K * D1 * G * D2 := by rw [hW, hB]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc, hD21, Matrix.zero_mul, trace_zero]
  have htrGW : (G * W).trace = ∑ k, Real.sqrt (c k) := by
    have : (G * W).trace = (K * (B * Bᵀ)).trace := by
      rw [hW, show G * (D1 * K * B) = (G * D1) * (K * B) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hBBt]
      simp only [Matrix.mul_assoc]
    rw [this, hCe, hK, F_conj_mul U hU1, F_conj_trace U hU1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs := Real.mul_self_sqrt (hc0 k)
    by_cases h0 : Real.sqrt (c k) = 0
    · rw [h0]; simp
    · field_simp; linarith
  have htrGWt : (G * Wᵀ).trace = (G * W).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hG, Matrix.trace_mul_comm]
  have hbound : ∀ v : Fin n → ℝ, |v ⬝ᵥ (W + Wᵀ) *ᵥ v| ≤ v ⬝ᵥ v := by
    intro v
    have e1 : v ⬝ᵥ (W + Wᵀ) *ᵥ v = 2 * (v ⬝ᵥ W *ᵥ v) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec v Wᵀ, Matrix.vecMul_transpose,
        dotProduct_comm (W *ᵥ v) v]
      ring
    have e2 : W = D1 * (K * B) * D2 := by
      rw [hW, hB]; simp only [Matrix.mul_assoc]; rw [hD22]
    set a := D1 *ᵥ v
    set b := D2 *ᵥ v
    have e3 : v ⬝ᵥ W *ᵥ v = ((K * B)ᵀ *ᵥ a) ⬝ᵥ b := by
      rw [e2, F_sandwich D1 D2 (K * B) hD1t, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    set u := (K * B)ᵀ *ᵥ a
    have e4 : u ⬝ᵥ u = a ⬝ᵥ (K * (B * Bᵀ) * K) *ᵥ a := by
      have : K * (B * Bᵀ) * K = (K * B) * (K * B)ᵀ := by
        rw [transpose_mul, hKt]; simp only [Matrix.mul_assoc]
      show ((K * B)ᵀ *ᵥ a) ⬝ᵥ ((K * B)ᵀ *ᵥ a) = _
      rw [this, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a (K * B), ← Matrix.mulVec_transpose]
    have e5 : u ⬝ᵥ u ≤ a ⬝ᵥ a := by
      rw [e4, hCe, hK, F_conj_mul U hU1, F_conj_mul U hU1]
      refine F_conj_quad_le U hU2 _ (fun k => ?_) a
      have hs := Real.mul_self_sqrt (hc0 k)
      by_cases h0 : Real.sqrt (c k) = 0
      · rw [h0]; simp
      · set s := Real.sqrt (c k)
        have : s⁻¹ * c k * s⁻¹ = (s⁻¹ * s) * (s * s⁻¹) := by rw [← hs]; ring
        rw [this, inv_mul_cancel₀ h0, mul_inv_cancel₀ h0]; norm_num
    have e6 : a ⬝ᵥ a + b ⬝ᵥ b = v ⬝ᵥ v := by
      simp only [a, b, hD1, hD2, mulVec_diagonal, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := F_e1_sq i
      have h2 := F_e2_sq i
      have h3 : F_e1 n i + F_e2 n i = 1 := by unfold F_e2; ring
      nlinarith
    rw [e1, e3]
    linarith [F_dot_le u b]
  have hM := hKF (W + Wᵀ) (by rw [transpose_add, transpose_transpose, add_comm])
    (by rw [trace_add, trace_transpose, htrW, add_zero]) hbound
  rw [Matrix.mul_add, trace_add, htrGWt, htrGW] at hM
  have hQ1 : F_Q1 G = ∑ k, c k := by
    rw [← F_conj_trace U hU1, ← hCe, hBF]
    simp [F_Q1, Matrix.trace, Matrix.mul_apply, sq]
  have hQ2 : F_Q2 G = ∑ k, c k ^ 2 := by
    have : (B * Bᵀ * (B * Bᵀ)).trace = ∑ k, c k ^ 2 := by
      rw [hCe, F_conj_mul U hU1, F_conj_trace U hU1]
      simp [sq]
    rw [← this, hBF]
    simp only [F_Q2, Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, transpose_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hsum : 3 * t * F_Q1 G - t ^ 3 * F_Q2 G ≤ 2 * ∑ k, Real.sqrt (c k) := by
    rw [hQ1, hQ2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := F_sqrt_ineq (c k) t (hc0 k) ht
    linarith
  linarith

end TestMatrix


lemma F_sum4 {n : ℕ} (f g : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i * f j * g a * g b *
      ((if i = j then 1 else 0) + (if a = b then 1 else 0) + (if i = j ∧ a = b then 1 else 0)) =
    (∑ i, f i ^ 2) * (∑ a, g a) ^ 2 + (∑ i, f i) ^ 2 * (∑ a, g a ^ 2) +
      (∑ i, f i ^ 2) * (∑ a, g a ^ 2) := by
  simp only [mul_add, Finset.sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have h1 : ∑ i, ∑ a, ∑ b, f i * f i * g a * g b = (∑ i, f i ^ 2) * (∑ a, g a) ^ 2 := by
    rw [sq (∑ a, g a), Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ i, ∑ j, ∑ a, f i * f j * g a * g a = (∑ i, f i) ^ 2 * (∑ a, g a ^ 2) := by
    rw [sq (∑ i, f i), Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ i, ∑ a, f i * f i * g a * g a = (∑ i, f i ^ 2) * (∑ a, g a ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, h3]

end FAux

section FProb
open Matrix

variable {n : ℕ}

lemma F_meas_proj (i j : Fin n) :
    Measurable (fun H : Submodule ℝ (Vec n) => projMat H i j) := by
  have h1 : @Measurable _ _ (instMeasurableSpaceSubspace n) (borel (Vec n →L[ℝ] Vec n))
      (fun H : Submodule ℝ (Vec n) => H.starProjection) := fun s hs => ⟨s, hs, rfl⟩
  have h2 : Continuous (fun L : Vec n →L[ℝ] Vec n => L (EuclideanSpace.single j 1) i) := by
    fun_prop
  let _ : MeasurableSpace (Vec n →L[ℝ] Vec n) := borel _
  have : BorelSpace (Vec n →L[ℝ] Vec n) := ⟨rfl⟩
  exact h2.measurable.comp h1

lemma F_meas_entry (i j : Fin n) : Measurable (fun G : Mat n => G i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma F_trS_eq (G : Mat n) : trS G =
    ∑ i, ∑ j, G i j * (2 * projMat (topHalf n G) j i - (if j = i then 1 else 0)) := by
  simp [trS, Matrix.trace, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]

lemma F_measurable_trS : Measurable (fun G : Mat n => trS G) := by
  simp_rw [F_trS_eq]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (F_meas_entry i j).mul
    ((((F_meas_proj j i).comp (measurable_topHalf n)).const_mul 2).sub_const _)

lemma F_abs_proj (H : Submodule ℝ (Vec n)) (i j : Fin n) : |projMat H i j| ≤ 1 := by
  unfold projMat
  calc |H.starProjection (EuclideanSpace.single j (1:ℝ)) i|
      = ‖(H.starProjection (EuclideanSpace.single j (1:ℝ))) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖H.starProjection (EuclideanSpace.single j (1:ℝ))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖EuclideanSpace.single j (1:ℝ)‖ := H.norm_starProjection_apply_le _
    _ = 1 := by simp

lemma F_abs_trS (G : Mat n) : |trS G| ≤ ∑ i, ∑ j, 3 * |G i j| := by
  rw [F_trS_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  have hp := F_abs_proj (topHalf n G) j i
  have h3 : |2 * projMat (topHalf n G) j i - (if j = i then (1:ℝ) else 0)| ≤ 3 := by
    rw [abs_le] at hp ⊢
    split_ifs <;> constructor <;> linarith [hp.1, hp.2]
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

lemma F_goe_eq : goe n = (F_mu n).map (symOfRaw n) := rfl

lemma F_allLp_sym (i j : Fin n) : F_AllLp (F_mu n) (fun g => symOfRaw n g i j) := by
  by_cases h : i = j
  · subst h
    simp only [symOfRaw, if_true]
    exact (F_allLp_mu i i).const_mul _
  · by_cases h2 : i < j
    · simp only [symOfRaw, h, h2, if_true, if_false]
      exact F_allLp_mu i j
    · simp only [symOfRaw, h, h2, if_false]
      exact F_allLp_mu j i

lemma F_int_entry (i j : Fin n) : Integrable (fun G : Mat n => G i j) (goe n) := by
  rw [F_goe_eq, integrable_map_measure (F_meas_entry i j).aestronglyMeasurable
    (measurable_symOfRaw n).aemeasurable]
  exact (F_allLp_sym i j).integrable

lemma F_sym_t (g : Fin n → Fin n → ℝ) : (symOfRaw n g)ᵀ = symOfRaw n g := by
  ext i j
  simp only [transpose_apply, symOfRaw]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun e => h e.symm
    rcases lt_or_gt_of_ne h with h2 | h2
    · simp [h, h', h2, not_lt.2 h2.le]
    · simp [h, h', h2, not_lt.2 h2.le]

lemma F_B_sym (g : Fin n → Fin n → ℝ) (i a : Fin n) :
    F_B (symOfRaw n g) i a = F_e1 n i * g i a * F_e2 n a := by
  rw [F_B_apply]
  by_cases h1 : (i : ℕ) < n / 2
  · by_cases h2 : (a : ℕ) < n / 2
    · simp [F_e2, F_e1, h2]
    · have hia : i < a := by rw [Fin.lt_def]; omega
      simp [symOfRaw, hia, ne_of_lt hia]
  · simp [F_e1, h1]

lemma F_e1_pow (i : Fin n) (k : ℕ) (hk : 1 ≤ k) : F_e1 n i ^ k = F_e1 n i := by
  unfold F_e1; split_ifs
  · simp
  · exact zero_pow (by omega)

lemma F_e2_pow (i : Fin n) (k : ℕ) (hk : 1 ≤ k) : F_e2 n i ^ k = F_e2 n i := by
  unfold F_e2 F_e1; split_ifs
  · rw [sub_self, zero_pow (by omega)]
  · rw [sub_zero, one_pow]

lemma F_sum_e1 : ∑ i, F_e1 n i = ((n / 2 : ℕ) : ℝ) := by
  unfold F_e1
  rw [Finset.sum_boole, Fin.card_filter_val_lt]
  congr 1
  omega

lemma F_sum_e2 : ∑ i, F_e2 n i = (n : ℝ) - ((n / 2 : ℕ) : ℝ) := by
  unfold F_e2
  rw [Finset.sum_sub_distrib, F_sum_e1]
  simp

lemma F_mu_sq (i a : Fin n) : ∫ g, g i a * g i a ∂(F_mu n) = 1 := by
  rw [F_integral_comp_mp (φ := fun g : Fin n → Fin n → ℝ => g i)
    (f := fun r : Fin n → ℝ => r a * r a)
    (measurePreserving_eval (fun _ : Fin n => F_nu n) i) (by fun_prop), F_nu_mul]
  simp

end FProb

theorem integrable_trS (n : ℕ) : Integrable (fun G : Mat n => trS G) (goe n) := by
  refine Integrable.mono' (g := fun G : Mat n => ∑ i, ∑ j, 3 * |G i j|) ?_
    F_measurable_trS.aestronglyMeasurable (ae_of_all _ fun G => ?_)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (F_int_entry i j).abs.const_mul 3
  · rw [Real.norm_eq_abs]; exact F_abs_trS G

theorem trS_expect (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) :
    (n : ℝ) * Real.sqrt n / Real.sqrt 6 ≤ ∫ G, trS G ∂(goe n) := by
  obtain ⟨m, hm⟩ := hn
  have hm2 : n / 2 = m := by omega
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set t : ℝ := 1 / Real.sqrt (3 * m) with htdef
  have hm0 : (0:ℝ) < m := by linarith
  have hs : 0 < Real.sqrt (3 * m) := Real.sqrt_pos.2 (by positivity)
  have ht : 0 < t := by positivity
  -- pointwise bound on the raw space
  have hae : ∀ᵐ g ∂(F_mu n), 3 * t * F_Q1 (symOfRaw n g) - t ^ 3 * F_Q2 (symOfRaw n g) ≤
      trS (symOfRaw n g) := by
    have h1 := ae_of_ae_map (measurable_symOfRaw n).aemeasurable
      (ae_finrank_topHalf n ⟨m, hm⟩ (by omega))
    filter_upwards [h1] with g hg
    have hGt : Matrix.transpose (symOfRaw n g) = symOfRaw n g := F_sym_t g
    have hGh : (symOfRaw n g).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hGt]
    obtain ⟨hinv, c, hc1, hc2⟩ := topHalf_spec (by omega) _ hGh
    exact F_pointwise _ hGt _ (fun M hMt htr hb => F_kyfan _ (by rw [hg]; omega) _ hGt hinv c
      hc1 hc2 M hMt htr hb) t ht.le
  have hint_trS : Integrable (fun g => trS (symOfRaw n g)) (F_mu n) := by
    have := integrable_trS n
    rw [F_goe_eq, integrable_map_measure F_measurable_trS.aestronglyMeasurable
      (measurable_symOfRaw n).aemeasurable] at this
    exact this
  have hQ1e : ∀ g, F_Q1 (symOfRaw n g) =
      ∑ i, ∑ a, (F_e1 n i * F_e2 n a) ^ 2 * (g i a * g i a) := by
    intro g
    simp only [F_Q1, F_B_sym]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hQ2e : ∀ g, F_Q2 (symOfRaw n g) =
      ∑ i, ∑ j, ∑ a, ∑ b, (F_e1 n i ^ 2 * F_e1 n j ^ 2 * F_e2 n a ^ 2 * F_e2 n b ^ 2) *
        (g i a * g j a * g i b * g j b) := by
    intro g
    simp only [F_Q2, F_B_sym]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hall1 : F_AllLp (F_mu n) (fun g => F_Q1 (symOfRaw n g)) := by
    simp_rw [hQ1e]
    exact F_AllLp.sum _ fun i _ => F_AllLp.sum _ fun a _ =>
      ((F_allLp_mu i a).mul (F_allLp_mu i a)).const_mul _
  have hall2 : F_AllLp (F_mu n) (fun g => F_Q2 (symOfRaw n g)) := by
    simp_rw [hQ2e]
    exact F_AllLp.sum _ fun i _ => F_AllLp.sum _ fun j _ => F_AllLp.sum _ fun a _ =>
      F_AllLp.sum _ fun b _ => ((((F_allLp_mu i a).mul (F_allLp_mu j a)).mul
        (F_allLp_mu i b)).mul (F_allLp_mu j b)).const_mul _
  have hs1 : ∑ i, F_e1 n i = (m : ℝ) := by rw [F_sum_e1, hm2]
  have hs2 : ∑ i, F_e2 n i = (m : ℝ) := by rw [F_sum_e2, hm2, hm]; push_cast; ring
  have hE1 : ∫ g, F_Q1 (symOfRaw n g) ∂(F_mu n) = m * m := by
    simp_rw [hQ1e]
    rw [integral_finsetSum _ fun i _ => (F_AllLp.sum _ fun a _ =>
      ((F_allLp_mu i a).mul (F_allLp_mu i a)).const_mul _).integrable]
    simp_rw [integral_finsetSum _ fun a _ =>
      (((F_allLp_mu _ a).mul (F_allLp_mu _ a)).const_mul _).integrable, integral_const_mul,
      F_mu_sq, mul_one, mul_pow, F_e1_pow _ 2 (by norm_num), F_e2_pow _ 2 (by norm_num),
      ← Finset.mul_sum, ← Finset.sum_mul, hs1, hs2]
  have hE2 : ∫ g, F_Q2 (symOfRaw n g) ∂(F_mu n) = 2 * m ^ 3 + m ^ 2 := by
    simp_rw [hQ2e]
    have hI : ∀ i j a b : Fin n, Integrable (fun g : Fin n → Fin n → ℝ =>
        (F_e1 n i ^ 2 * F_e1 n j ^ 2 * F_e2 n a ^ 2 * F_e2 n b ^ 2) *
          (g i a * g j a * g i b * g j b)) (F_mu n) := fun i j a b =>
      ((((F_allLp_mu i a).mul (F_allLp_mu j a)).mul (F_allLp_mu i b)).mul
        (F_allLp_mu j b)).const_mul _ |>.integrable
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI i j a b]
    simp_rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hI _ j a b]
    simp_rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI _ _ a b]
    simp_rw [integral_finsetSum _ fun b _ => hI _ _ _ b]
    simp_rw [integral_const_mul, F_mu_four]
    rw [F_sum4 (fun i => F_e1 n i ^ 2) (fun a => F_e2 n a ^ 2)]
    simp_rw [← pow_mul, F_e1_pow _ _ (by norm_num : 1 ≤ 2 * 2), F_e2_pow _ _ (by norm_num : 1 ≤ 2 * 2),
      F_e1_pow _ 2 (by norm_num), F_e2_pow _ 2 (by norm_num), hs1, hs2]
    ring
  have hlow : (n : ℝ) * Real.sqrt n / Real.sqrt 6 ≤
      3 * t * (m * m) - t ^ 3 * (2 * m ^ 3 + m ^ 2) := by
    have hs2' : Real.sqrt (3 * m) ^ 2 = 3 * m := Real.sq_sqrt (by positivity)
    have ht2 : t ^ 2 * (3 * m) - 1 = 0 := by
      rw [htdef, div_pow, hs2']; field_simp; ring
    have key : Real.sqrt (2 * m) * Real.sqrt (3 * m) = Real.sqrt 6 * m := by
      rw [← Real.sqrt_mul (by positivity), show (2 * (m:ℝ)) * (3 * m) = 6 * m ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hm0.le]
    have h6 : 0 < Real.sqrt 6 := by positivity
    have lhs : (n : ℝ) * Real.sqrt n / Real.sqrt 6 = 2 * m ^ 2 * t := by
      rw [hm]; push_cast
      rw [show (m:ℝ) + m = 2 * m by ring, htdef, div_eq_iff h6.ne']
      have : (2:ℝ) * m ^ 2 * (1 / Real.sqrt (3 * m)) * Real.sqrt 6 =
          2 * m * (Real.sqrt 6 * m) / Real.sqrt (3 * m) := by ring
      rw [this, ← key]
      field_simp
    have e : t ^ 3 * (2 * m ^ 3 + m ^ 2) = t * (2 * m ^ 2 + m) / 3 := by
      linear_combination (t * (2 * m ^ 2 + m) / 3) * ht2
    rw [lhs, e]
    nlinarith [mul_nonneg ht.le (by nlinarith : (0:ℝ) ≤ m ^ 2 - m)]
  calc (n : ℝ) * Real.sqrt n / Real.sqrt 6
      ≤ 3 * t * (m * m) - t ^ 3 * (2 * m ^ 3 + m ^ 2) := hlow
    _ = ∫ g, (3 * t * F_Q1 (symOfRaw n g) - t ^ 3 * F_Q2 (symOfRaw n g)) ∂(F_mu n) := by
        rw [integral_sub (hall1.integrable.const_mul _) (hall2.integrable.const_mul _),
          integral_const_mul, integral_const_mul, hE1, hE2]
    _ ≤ ∫ g, trS (symOfRaw n g) ∂(F_mu n) :=
        integral_mono_ae ((hall1.integrable.const_mul _).sub (hall2.integrable.const_mul _))
          hint_trS hae
    _ = ∫ G, trS G ∂(goe n) := by
        rw [F_goe_eq, integral_map (measurable_symOfRaw n).aemeasurable
          F_measurable_trS.aestronglyMeasurable]


-- ===== module G =====

section GAux

instance G_instBorelMat (n : ℕ) : BorelSpace (Mat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))

instance G_instSecondCountableMat (n : ℕ) : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

lemma G_measurable_direction (n : ℕ) : Measurable (fun y : Vec n => direction y) := by
  unfold direction; exact measurable_id.norm.inv.smul measurable_id

lemma G_measurable_starProj (n : ℕ) :
    Measurable (fun H : Submodule ℝ (Vec n) => H.starProjection) :=
  comap_measurable _

lemma G_measurable_reflForm (n : ℕ) :
    Measurable (fun q : Vec n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) := by
  have h : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have h2 : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n => (2:ℝ) • p.1 p.2 - p.2) :=
    (h.const_smul (2:ℝ)).sub continuous_snd
  have hc : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n =>
      inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) :=
    continuous_inner.comp (continuous_snd.prodMk h2)
  have hm : Measurable (fun q : Vec n × Submodule ℝ (Vec n) => (q.2.starProjection, q.1)) :=
    ((G_measurable_starProj n).comp measurable_snd).prodMk measurable_fst
  have heq : (fun q : Vec n × Submodule ℝ (Vec n) => reflForm n q.2 q.1) =
      (fun p : (Vec n →L[ℝ] Vec n) × Vec n => inner ℝ p.2 ((2:ℝ) • p.1 p.2 - p.2)) ∘
        (fun q : Vec n × Submodule ℝ (Vec n) => (q.2.starProjection, q.1)) := by
    funext q; rfl
  rw [heq]
  exact hc.measurable.comp hm

lemma G_continuous_kap (n j : ℕ) : Continuous (kap n j) := by
  unfold kap
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (by unfold gegenbauer; fun_prop)

lemma G_kap_bound (n j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (-1:ℝ) 1, |kap n j s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (G_continuous_kap n j).continuousOn
  exact ⟨max B 0, le_max_right _ _, fun s hs => by
    have := hB s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩

lemma G_measurable_Kk_pair (n j : ℕ) :
    Measurable (fun q : Vec n × Submodule ℝ (Vec n) => Kk n j q.1 q.2) :=
  (G_continuous_kap n j).measurable.comp (G_measurable_reflForm n)

lemma G_direction_U {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) :
    direction (U y) = U (direction y) := by
  simp [direction]

lemma G_reflForm_map {n : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (H : Submodule ℝ (Vec n)) (x : Vec n) :
    reflForm n (H.map (U.toLinearEquiv : Vec n →ₗ[ℝ] Vec n)) (U x) = reflForm n H x := by
  unfold reflForm
  rw [Submodule.starProjection_map_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [show (2:ℝ) • U (H.starProjection x) - U x = U ((2:ℝ) • H.starProjection x - x) by
    simp [map_sub, map_smul]]
  exact LinearIsometryEquiv.inner_map_map U _ _

lemma G_Kk_inv {n j : ℕ} (U : Vec n ≃ₗᵢ[ℝ] Vec n) (y : Vec n) (G : Mat n) :
    Kk n j (direction (U y)) (topHalf n (conjU U G)) = Kk n j (direction y) (topHalf n G) := by
  rw [topHalf_conjU, G_direction_U, Kk_eq_kap, Kk_eq_kap, G_reflForm_map]

lemma G_Fk_eq (n k : ℕ) (hk : 1 ≤ k) (y : Vec n) (G : Mat n) :
    Fk k n y G = ((Fre k n y G : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Fre]
  · simp [(VSPSqrt.lemma_2_2 n k hk).2.1 y G]

lemma G_memLp_raw (n : ℕ) (a b : Fin n) (p : NNReal) :
    MemLp (fun g : Fin n → Fin n → ℝ => g a b) p
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have h1 : MeasurePreserving (fun g : Fin n → Fin n → ℝ => g a)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := measurePreserving_eval _ a
  have h2 : MeasurePreserving (fun r : Fin n → ℝ => r b)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ b
  exact (memLp_id_gaussianReal p).comp_measurePreserving (h2.comp h1)

lemma G_memLp_entry (n : ℕ) (i j : Fin n) (p : NNReal) :
    MemLp (fun G : Mat n => G i j) p (goe n) := by
  have hm : Measurable (fun G : Mat n => G i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  unfold goe
  refine (memLp_map_measure_iff hm.aestronglyMeasurable
    (measurable_symOfRaw n).aemeasurable).mpr ?_
  show MemLp (fun g => symOfRaw n g i j) p _
  unfold symOfRaw
  split_ifs with h1 h2
  · exact (G_memLp_raw n i i p).const_mul _
  · exact G_memLp_raw n i j p
  · exact G_memLp_raw n j i p

lemma G_abs_projMat_le {n : ℕ} (E : Submodule ℝ (Vec n)) (i j : Fin n) :
    |projMat E i j| ≤ 1 := by
  unfold projMat
  rw [← Real.norm_eq_abs]
  calc ‖E.starProjection (EuclideanSpace.single j (1:ℝ)) i‖
      ≤ ‖E.starProjection (EuclideanSpace.single j (1:ℝ))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖EuclideanSpace.single j (1:ℝ)‖ := E.norm_starProjection_apply_le _
    _ = 1 := by simp

lemma G_abs_trS_le {n : ℕ} (G : Mat n) : |trS G| ≤ ∑ i, ∑ j, 3 * ‖G i j‖ := by
  unfold trS
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, Real.norm_eq_abs, mul_comm 3]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp := G_abs_projMat_le (topHalf n G) j i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> [skip; skip] <;>
  · rw [abs_le] at hp ⊢; constructor <;> linarith [hp.1, hp.2]

lemma G_memLp_trS (n : ℕ) (p : NNReal) : MemLp (fun G : Mat n => trS G) p (goe n) := by
  have hg : MemLp (fun G : Mat n => ∑ i, ∑ j, 3 * ‖G i j‖) p (goe n) :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
      ((G_memLp_entry n i j p).norm).const_mul 3
  refine hg.of_le (integrable_trS n).aestronglyMeasurable (Filter.Eventually.of_forall fun G => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (G_abs_trS_le G).trans (le_abs_self _)

lemma G_integrable_prod_kap (n k j : ℕ) :
    Integrable (fun p : Vec n × Mat n => Fre k n p.1 p.2 * kap n j (tH n (topHalf n p.2) p.1))
      ((gaussVec n).prod (goe n)) := by
  obtain ⟨B, hB0, hB⟩ := G_kap_bound n j
  refine ((integrable_Fre n k).norm.const_mul B).mono'
    ((measurable_Fre n k).mul ((G_continuous_kap n j).measurable.comp
      (measurable_tH_pair n))).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [norm_mul, mul_comm B, Real.norm_eq_abs (kap _ _ _)]
  exact mul_le_mul_of_nonneg_left (hB _ (tH_mem n _ _)) (norm_nonneg _)

lemma G_integrable_cco (n k j : ℕ) : Integrable (fun G => cco n k j G) (goe n) := by
  have h := (G_integrable_prod_kap n k j).integral_prod_right
  simp only [cco]
  exact h.div_const _

lemma G_symOfRaw_symm (n : ℕ) (g : Fin n → Fin n → ℝ) : (symOfRaw n g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symOfRaw]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.ne', not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne, h.ne', not_lt.2 h.le]

lemma G_ae_herm (n : ℕ) : ∀ᵐ G ∂(goe n), G.IsHermitian := by
  have hmeas : MeasurableSet {M : Mat n | M.IsSymm} := by
    have h1 : Measurable (fun M : Mat n => M.transpose) := by
      apply Continuous.measurable; fun_prop
    exact measurableSet_eq_fun h1 measurable_id
  have : ∀ᵐ M ∂(goe n), M.IsSymm := by
    unfold goe
    rw [ae_map_iff (measurable_symOfRaw n).aemeasurable hmeas]
    exact ae_of_all _ (G_symOfRaw_symm n)
  filter_upwards [this] with M hM
  exact hM

end GAux

theorem lead_coef (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) :
    (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2) * (6 : ℝ) ^ (-(k : ℝ) / 2) ≤ alph n k k := by
  have hn2 : 2 ≤ n := by omega
  have hlead := lead_pos n k hn4
  have hNk := Nk_pos n hn hn4 k
  have hMk := Mk_ge n k hn4
  set c : ℝ := Mk n k / lead n k with hc
  have hc_ge : (k.factorial : ℝ) ≤ c := by rw [hc, le_div_iff₀ hlead]; exact hMk
  have hc0 : 0 ≤ c := le_trans (by positivity) hc_ge
  have hpt : ∀ᵐ G ∂(goe n), 0 ≤ trS G ∧ c * (trS G / n) ^ k ≤ cco n k k G := by
    filter_upwards [G_ae_herm n, ae_finrank_topHalf n hn hn2] with G hG hH
    obtain ⟨h0, h1⟩ := perG_lower n k hn hn4 hk G hG hH
    refine ⟨h0, ?_⟩
    unfold cco
    rw [top_reduce n k hn hn4 hk (topHalf n G) hH G, le_div_iff₀ hNk]
    calc c * (trS G / n) ^ k * Nk n k = Mk n k * (trS G / n) ^ k * Nk n k / lead n k := by
          rw [hc]; field_simp
      _ ≤ _ := h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hint_f : Integrable (fun G : Mat n => trS G / n) (goe n) := (integrable_trS n).div_const _
  have hint_pow : Integrable (fun G : Mat n => (trS G / n) ^ k) (goe n) := by
    have hm : MemLp (fun G : Mat n => trS G / n) (k : NNReal) (goe n) := by
      have := (G_memLp_trS n k).const_mul ((n : ℝ)⁻¹)
      simpa only [div_eq_inv_mul] using this
    refine (hm.integrable_norm_pow' (p := k)).mono' (hint_f.aestronglyMeasurable.pow k) ?_
    · exact Filter.Eventually.of_forall fun G => by rw [norm_pow]
  have step1 : ∫ G, c * (trS G / n) ^ k ∂(goe n) ≤ alph n k k :=
    integral_mono_ae (hint_pow.const_mul c) (G_integrable_cco n k k)
      (hpt.mono fun G hG => hG.2)
  have jensen : (∫ G, trS G / n ∂(goe n)) ^ k ≤ ∫ G, (trS G / n) ^ k ∂(goe n) := by
    have := (convexOn_pow k).map_integral_le (μ := goe n) (f := fun G => trS G / n)
      (continuous_pow k).continuousOn isClosed_Ici
      (hpt.mono fun G hG => by
        show 0 ≤ trS G / n; exact div_nonneg hG.1 hnpos.le) hint_f hint_pow
    simpa using this
  have hmean : Real.sqrt n / Real.sqrt 6 ≤ ∫ G, trS G / n ∂(goe n) := by
    rw [integral_div, le_div_iff₀ hnpos]
    have := trS_expect n hn hn4
    calc Real.sqrt n / Real.sqrt 6 * n = n * Real.sqrt n / Real.sqrt 6 := by ring
      _ ≤ _ := this
  have hsq : 0 ≤ Real.sqrt n / Real.sqrt 6 := by positivity
  have step2 : c * (Real.sqrt n / Real.sqrt 6) ^ k ≤ alph n k k := by
    calc c * (Real.sqrt n / Real.sqrt 6) ^ k ≤ c * (∫ G, trS G / n ∂(goe n)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsq hmean k) hc0
      _ ≤ c * ∫ G, (trS G / n) ^ k ∂(goe n) := mul_le_mul_of_nonneg_left jensen hc0
      _ = ∫ G, c * (trS G / n) ^ k ∂(goe n) := (integral_const_mul _ _).symm
      _ ≤ _ := step1
  have e1 : (n : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt n ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  have e2 : (6 : ℝ) ^ (-(k : ℝ) / 2) = (Real.sqrt 6 ^ k)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [e1, e2]
  calc (k.factorial : ℝ) * Real.sqrt n ^ k * (Real.sqrt 6 ^ k)⁻¹
      = (k.factorial : ℝ) * (Real.sqrt n / Real.sqrt 6) ^ k := by rw [div_pow]; ring
    _ ≤ c * (Real.sqrt n / Real.sqrt 6) ^ k :=
        mul_le_mul_of_nonneg_right hc_ge (pow_nonneg hsq k)
    _ ≤ _ := step2

lemma G_tau_eq (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (H : Submodule ℝ (Vec n))
    (hH : Module.finrank ℝ H = n / 2) (h : ℝ → ℝ) (hh : Measurable h) :
    ∫ y, h (tH n H y) ∂(gaussVec n) = tau n h := by
  unfold tau
  rw [← integral_map (measurable_tH n H).aemeasurable hh.aestronglyMeasurable,
    ← integral_map (measurable_tH n (H0 n)).aemeasurable hh.aestronglyMeasurable,
    law_tH n hn hn4 H hH]

lemma G_integrable_kw (n j : ℕ) (H : Submodule ℝ (Vec n)) (w : ℝ → ℝ) (hw : Measurable w)
    (hw1 : ∀ s, |w s| ≤ 1) :
    Integrable (fun y => kap n j (tH n H y) * w (tH n H y)) (gaussVec n) := by
  obtain ⟨B, hB0, hB⟩ := G_kap_bound n j
  refine Integrable.of_bound
    (((G_continuous_kap n j).measurable.comp (measurable_tH n H)).mul
      (hw.comp (measurable_tH n H))).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |kap n j (tH n H y)| * |w (tH n H y)| ≤ B * 1 :=
        mul_le_mul (hB _ (tH_mem n H y)) (hw1 _) (abs_nonneg _) hB0
    _ = B := mul_one B

lemma G_side_F (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) (w : ℝ → ℝ)
    (hw : Measurable w) (hw1 : ∀ s, |w s| ≤ 1) :
    ∫ p, Fre k n p.1 p.2 * w (tH n (topHalf n p.2) p.1) ∂(gaussPair n) =
      ∑ j ∈ Finset.range (k + 1), alph n k j * tau n (fun s => kap n j s * w s) := by
  have hn2 : 2 ≤ n := by omega
  have hint : Integrable (fun p : Vec n × Mat n => Fre k n p.1 p.2 * w (tH n (topHalf n p.2) p.1))
      ((gaussVec n).prod (goe n)) := by
    refine (integrable_Fre n k).norm.mono'
      ((measurable_Fre n k).mul (hw.comp (measurable_tH_pair n))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (w _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw1 _)
  unfold gaussPair
  rw [integral_prod_symm _ hint]
  have hae : ∀ᵐ G ∂(goe n), ∫ y, Fre k n y G * w (tH n (topHalf n G) y) ∂(gaussVec n) =
      ∑ j ∈ Finset.range (k + 1), cco n k j G * tau n (fun s => kap n j s * w s) := by
    filter_upwards [ae_finrank_topHalf n hn hn2] with G hH
    obtain ⟨P, hP, hPe⟩ := Fre_poly n k hk G
    have := perG_expand n k hn hn4 (topHalf n G) hH P hP w hw 1 hw1
    simp only [← hPe] at this
    rw [this]
    rfl
  rw [integral_congr_ae hae,
    integral_finsetSum _ (fun j _ => (G_integrable_cco n k j).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  rfl

lemma G_side_phi (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (w : ℝ → ℝ)
    (hw : Measurable w) (hw1 : ∀ s, |w s| ≤ 1) :
    ∫ p, (∑ j ∈ Finset.range (k + 1), alph n k j * Kk n j (direction p.1) (topHalf n p.2)) *
        w (tH n (topHalf n p.2) p.1) ∂(gaussPair n) =
      ∑ j ∈ Finset.range (k + 1), alph n k j * tau n (fun s => kap n j s * w s) := by
  have hn2 : 2 ≤ n := by omega
  have hrw : ∀ p : Vec n × Mat n,
      (∑ j ∈ Finset.range (k + 1), alph n k j * Kk n j (direction p.1) (topHalf n p.2)) *
        w (tH n (topHalf n p.2) p.1) =
      ∑ j ∈ Finset.range (k + 1), alph n k j *
        (kap n j (tH n (topHalf n p.2) p.1) * w (tH n (topHalf n p.2) p.1)) := by
    intro p
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Kk_eq_kap]; unfold tH; ring
  simp_rw [hrw]
  have hintj : ∀ j, Integrable (fun p : Vec n × Mat n => alph n k j *
      (kap n j (tH n (topHalf n p.2) p.1) * w (tH n (topHalf n p.2) p.1)))
      ((gaussVec n).prod (goe n)) := by
    intro j
    obtain ⟨B, hB0, hB⟩ := G_kap_bound n j
    refine (Integrable.of_bound
      (((G_continuous_kap n j).measurable.comp (measurable_tH_pair n)).mul
        (hw.comp (measurable_tH_pair n))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => ?_)).const_mul _
    show ‖kap n j (tH n (topHalf n p.2) p.1) * w (tH n (topHalf n p.2) p.1)‖ ≤ B
    rw [Real.norm_eq_abs, abs_mul]
    calc |kap n j (tH n (topHalf n p.2) p.1)| * |w (tH n (topHalf n p.2) p.1)| ≤ B * 1 :=
          mul_le_mul (hB _ (tH_mem n _ _)) (hw1 _) (abs_nonneg _) hB0
      _ = B := mul_one B
  unfold gaussPair
  rw [integral_finsetSum _ (fun j _ => hintj j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_symm _ (hintj j)]
  have hae : ∀ᵐ G ∂(goe n), ∫ y, alph n k j *
      (kap n j (tH n (topHalf n G) y) * w (tH n (topHalf n G) y)) ∂(gaussVec n) =
      alph n k j * tau n (fun s => kap n j s * w s) := by
    filter_upwards [ae_finrank_topHalf n hn hn2] with G hH
    rw [integral_const_mul]
    congr 1
    exact G_tau_eq n hn hn4 (topHalf n G) hH (fun s => kap n j s * w s)
      ((G_continuous_kap n j).measurable.mul hw)
  rw [integral_congr_ae hae]
  simp

theorem condexp_eq (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) :
    (gaussPair n)[fun p : Vec n × Mat n => Fk k n p.1 p.2 |
        MeasurableSpace.comap (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2))
          inferInstance]
      =ᵐ[gaussPair n]
        (fun p : Vec n × Mat n =>
          ((∑ j ∈ Finset.range (k + 1), alph n k j * Kk n j (direction p.1) (topHalf n p.2) : ℝ) :
            ℂ)) := by
  classical
  set Φ : Vec n × Mat n → Vec n × Submodule ℝ (Vec n) :=
    fun p => (direction p.1, topHalf n p.2) with hΦdef
  have hΦ : Measurable Φ :=
    ((G_measurable_direction n).comp measurable_fst).prodMk
      ((measurable_topHalf n).comp measurable_snd)
  have hm : MeasurableSpace.comap Φ inferInstance ≤
      (inferInstance : MeasurableSpace (Vec n × Mat n)) := hΦ.comap_le
  set ψ : Vec n × Submodule ℝ (Vec n) → ℝ :=
    fun q => ∑ j ∈ Finset.range (k + 1), alph n k j * Kk n j q.1 q.2 with hψdef
  have hψm : Measurable ψ :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (G_measurable_Kk_pair n j)
  choose B hB0 hB using fun j => G_kap_bound n j
  have hbd : ∀ p, |ψ (Φ p)| ≤ ∑ j ∈ Finset.range (k + 1), |alph n k j| * B j := by
    intro p
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB j _ (tH_mem n _ _)) (abs_nonneg _)
  have hFk : (fun p : Vec n × Mat n => Fk k n p.1 p.2) =
      fun p => ((Fre k n p.1 p.2 : ℝ) : ℂ) := funext fun p => G_Fk_eq n k hk p.1 p.2
  rw [hFk]
  have hgint : Integrable (fun p => ((ψ (Φ p) : ℝ) : ℂ)) (gaussPair n) := by
    refine Integrable.of_bound
      (Complex.measurable_ofReal.comp (hψm.comp hΦ)).aestronglyMeasurable
      (∑ j ∈ Finset.range (k + 1), |alph n k j| * B j)
      (Filter.Eventually.of_forall fun p => ?_)
    show ‖((ψ (Φ p) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hbd p
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_Fre n k).ofReal
    (fun s _ _ => hgint.integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨A, hA, rfl⟩ := hs
    rw [integral_complex_ofReal, integral_complex_ofReal]
    congr 1
    rw [← integral_indicator (hΦ hA), ← integral_indicator (hΦ hA)]
    have hind : ∀ f : Vec n × Mat n → ℝ, (Φ ⁻¹' A).indicator f =
        fun p => f p * A.indicator (fun _ => (1 : ℝ)) (direction p.1, topHalf n p.2) := by
      intro f; funext p
      by_cases h : Φ p ∈ A
      · rw [Set.indicator_of_mem (show p ∈ Φ ⁻¹' A from h), Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem (show p ∉ Φ ⁻¹' A from h), Set.indicator_of_notMem h,
          mul_zero]
    rw [hind, hind]
    obtain ⟨w, hw, hw1, hO⟩ := otrick n hn hn4 A hA
    have hinv : ∀ (U : Vec n ≃ₗᵢ[ℝ] Vec n) (p : Vec n × Mat n),
        ψ (Φ (U p.1, conjU U p.2)) = ψ (Φ p) := by
      intro U p
      simp only [hψdef, hΦdef]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [G_Kk_inv]
    have hψint : Integrable (fun p => ψ (Φ p)) (gaussPair n) :=
      Integrable.of_bound (hψm.comp hΦ).aestronglyMeasurable
        (∑ j ∈ Finset.range (k + 1), |alph n k j| * B j)
        (Filter.Eventually.of_forall fun p => by
          show ‖ψ (Φ p)‖ ≤ _
          rw [Real.norm_eq_abs]; exact hbd p)
    rw [hO (fun p => ψ (Φ p)) (hψm.comp hΦ) hψint hinv,
      hO (fun p => Fre k n p.1 p.2) (measurable_Fre n k) (integrable_Fre n k)
        (fun U p => Fre_conjU U p.1 p.2)]
    rw [G_side_F n k hn hn4 hk w hw hw1]
    exact G_side_phi n k hn hn4 w hw hw1
  · exact (Complex.measurable_ofReal.comp
      (hψm.comp (comap_measurable Φ))).aestronglyMeasurable


end VSPSqrt.L34Aux

open VSPSqrt in
theorem solution (n k : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hk : 1 ≤ k) :
    ∃ α : ℕ → ℝ,
      (gaussPair n)[fun p : Vec n × Mat n => Fk k n p.1 p.2 |
          MeasurableSpace.comap (fun p : Vec n × Mat n => (direction p.1, topHalf n p.2))
            inferInstance]
        =ᵐ[gaussPair n]
          (fun p : Vec n × Mat n =>
            ((∑ j ∈ Finset.range (k + 1), α j * Kk n j (direction p.1) (topHalf n p.2) : ℝ) : ℂ)) ∧
      (k.factorial : ℝ) * (n : ℝ) ^ ((k : ℝ) / 2) * (6 : ℝ) ^ (-(k : ℝ) / 2) ≤ α k :=
  ⟨VSPSqrt.L34Aux.alph n k, VSPSqrt.L34Aux.condexp_eq n k hn hn4 hk,
    VSPSqrt.L34Aux.lead_coef n k hn hn4 hk⟩
