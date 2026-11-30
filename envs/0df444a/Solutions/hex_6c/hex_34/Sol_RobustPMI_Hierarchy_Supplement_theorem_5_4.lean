-- Prove2me | solution 1 for RobustPMI.Hierarchy.Supplement.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:42:32.170507+00:00
-- url     : https://prove2.me/submissions/81f2943f-985a-44cb-83d5-4198c1dbbb6b

import Mathlib
import Definitions.hex_e8.hex_14.Def_RobustPMI_Hierarchy_Model
import Definitions.hex_55.hex_66.Def_RobustPMI_Hierarchy_Supplement_Model

open RobustPMI
open RobustPMI.Hierarchy
open RobustPMI.Hierarchy.Supplement

open MvPolynomial Matrix Filter Topology
set_option maxHeartbeats 0

/-- Theorem 5.4 (pp. 29–30): let `(ρ⋆_k, S^{(k,⋆)})` and `s^{(k,⋆)}` be optimal solutions of (5.1)
and (5.2) for some `k ≥ max{⌈k_x/2⌉, ⌈k_y/2⌉}`. With the FECs
(5.3) `∃ ⌈k_x/2⌉ ≤ t₁ ≤ k`, `rank M_{t₁}(S^{(k,⋆)}) = rank M_{t₁−d_G}(S^{(k,⋆)})` and
(5.4) `∃ ⌈k_y/2⌉ ≤ t₂ ≤ k`, `rank M_{t₂}(s^{(k,⋆)}) = rank M_{t₂−d_Θ}(s^{(k,⋆)})`:
(i) if (5.3) holds (and `d_G ≥ 1`), the truncation of order `2t₁` of `S^{(k,⋆)}` admits a
representing measure `∑_i W_i δ_{x^{(i)}}` on `𝒳`, and `f_k^primal ≤ f⋆`;
(ii) under Assumption 5, if (5.4) holds (and `d_Θ ≥ 1`), the truncation of order `2t₂` of
`s^{(k,⋆)}` admits a representing probability measure `∑_j λ_j δ_{y^{(j)}}`, `y^{(j)} ∈ 𝒴`,
`λ_j > 0`, and `f_k^dual ≥ f⋆`.
Consequently, under (5.3), (5.4) and Assumption 5, if `f_k^primal = f_k^dual`, then
(iii) `f_k^primal = f_k^dual = f⋆`; and for all such measures (iv) `∑_j λ_j y^{(j)}` is an optimal
solution of (RPMIO) and (v) `P(∑_j λ_j y^{(j)}, x^{(i)}) v^{(i,l)} = 0` for every decomposition
`W_i = ∑_l v^{(i,l)} (v^{(i,l)})ᵀ`. -/
theorem solution {ℓ n m q s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ)
    (θ : Fin s → MvPolynomial (Fin ℓ) ℝ)
    (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ))
    (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ))
    (hP : P.IsSymm) (hG : G.IsSymm) (hmin : ∃ y, IsGlobalMin f θ P G y)
    (k : ℕ) (hkx : (kx P G + 1) / 2 ≤ k) (hky : (ky f θ P + 1) / 2 ≤ k)
    (ρ : ℝ) (S : MatSeq (Fin n) (Fin m)) (hS : IsPrimalOpt5 f θ P G k ρ S)
    (sv : (Fin ℓ →₀ ℕ) → ℝ) (hs : IsDualMinimizer5 f θ P G k sv) :
    (∀ t₁ : ℕ, 1 ≤ dG G → FECAt (kx P G) G k t₁ S →
      (∃ μ : AtomicMeasure m G, Represents μ t₁ S) ∧
        fprimal5 f θ P G k ≤ (fstar f θ P G : EReal)) ∧
    (Assumption5 f θ P G → ∀ t₂ : ℕ, 1 ≤ dTheta θ →
      (ky f θ P + 1) / 2 ≤ t₂ → t₂ ≤ k →
      (momentMat t₂ (scalarSeq sv)).rank = (momentMat (t₂ - dTheta θ) (scalarSeq sv)).rank →
      (∃ ν : AtomicProb θ, ∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), sv α = ν.moments α) ∧
        (fstar f θ P G : EReal) ≤ fdual5 f θ P G k) ∧
    (Assumption5 f θ P G → ∀ t₁ t₂ : ℕ, 1 ≤ dG G → 1 ≤ dTheta θ →
      FECAt (kx P G) G k t₁ S →
      (ky f θ P + 1) / 2 ≤ t₂ → t₂ ≤ k →
      (momentMat t₂ (scalarSeq sv)).rank = (momentMat (t₂ - dTheta θ) (scalarSeq sv)).rank →
      fprimal5 f θ P G k = fdual5 f θ P G k →
      fprimal5 f θ P G k = (fstar f θ P G : EReal) ∧
        fdual5 f θ P G k = (fstar f θ P G : EReal) ∧
        ∀ ν : AtomicProb θ, (∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), sv α = ν.moments α) →
          IsGlobalMin f θ P G ν.barycenter ∧
          ∀ μ : AtomicMeasure m G, Represents μ t₁ S →
            ∀ (i : Fin μ.r) (mi : ℕ) (v : Fin mi → Fin m → ℝ), IsRankOneDecomp (μ.W i) v →
              ∀ l, evalP P ν.barycenter (μ.pts i) *ᵥ v l = 0) := by
                have flat : ∀ {n m q : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (hG : G.IsSymm) (k t : ℕ) (S : MatSeq (Fin n) (Fin m)) (hS : S ∈ MM k G) (hdG : 1 ≤ dG G) (hdt : dG G ≤ t) (htk : t ≤ k) (hrank : (momentMat t S).rank = (momentMat (t - dG G) S).rank), ∃ μ : AtomicMeasure m G, Represents μ t S := by
                  intro n m q G hG k t S hS hdG hdt htk hrank
                  classical
                  obtain ⟨hSsymm, hSM, hSL⟩ := hS
                  have hmono : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α ∈ monos (σ := Fin n) d ↔ α.degree ≤ d := by
                    intro d α
                    simp only [monos, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
                    intro h i
                    exact (Finsupp.le_degree i α).trans h
                  have hMt : (momentMat t S).PosSemidef := by
                    have := hSM.submatrix (fun p : (monos (σ := Fin n) t) × Fin m =>
                      ((⟨p.1.1, (hmono _ _).2 (((hmono _ _).1 p.1.2).trans htk)⟩, p.2) : (monos (σ := Fin n) k) × Fin m))
                    exact this
                  have hLt : (locMat (t - dG G) G S).PosSemidef := by
                    have := hSL.submatrix (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) =>
                      ((⟨p.1.1, (hmono _ _).2 (((hmono _ _).1 p.1.2).trans (by omega))⟩, p.2) : (monos (σ := Fin n) (k - dG G)) × (Fin m × Fin q)))
                    exact this
                  have h1 : ∃ (v : (monos (σ := Fin n) t) × Fin m → EuclideanSpace ℝ ((monos (σ := Fin n) t) × Fin m)),
                      (∀ p p', inner ℝ (v p) (v p') = S (p.1.1 + p'.1.1) p.2 p'.2) ∧
                      ∀ p, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ,
                        v p = ∑ r, c r • v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) := by
                    obtain ⟨B, hB⟩ : ∃ B : Matrix ((monos (σ := Fin n) t) × Fin m) ((monos (σ := Fin n) t) × Fin m) ℝ,
                        momentMat t S = Bᴴ * B := by
                      open scoped MatrixOrder in
                      exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hMt)
                    set e : (monos (σ := Fin n) (t - dG G)) × Fin m → (monos (σ := Fin n) t) × Fin m :=
                      fun r => (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) with he
                    have hB' : momentMat (t - dG G) S = (B.submatrix id e)ᴴ * (B.submatrix id e) := by
                      have : momentMat (t - dG G) S = (momentMat t S).submatrix e e := rfl
                      rw [this, hB]
                      ext i j
                      simp [Matrix.mul_apply]
                    have hr : B.rank = (B.submatrix id e).rank := by
                      rw [← Matrix.rank_conjTranspose_mul_self B, ← hB, hrank, hB', Matrix.rank_conjTranspose_mul_self]
                    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols] at hr
                    have hle : Submodule.span ℝ (Set.range (B.submatrix id e).col) ≤ Submodule.span ℝ (Set.range B.col) := by
                      apply Submodule.span_mono
                      rintro _ ⟨r, rfl⟩
                      exact ⟨e r, rfl⟩
                    have heq := Submodule.eq_of_le_of_finrank_eq hle hr.symm
                    refine ⟨fun p => WithLp.toLp 2 (B.col p), ?_, ?_⟩
                    · intro p p'
                      have : momentMat t S p p' = S (p.1.1 + p'.1.1) p.2 p'.2 := rfl
                      rw [← this, hB]
                      simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]
                    · intro p
                      have hp : B.col p ∈ Submodule.span ℝ (Set.range (B.submatrix id e).col) := by
                        rw [heq]; exact Submodule.subset_span ⟨p, rfl⟩
                      rw [Submodule.mem_span_range_iff_exists_fun] at hp
                      obtain ⟨c, hc⟩ := hp
                      refine ⟨c, ?_⟩
                      ext i
                      have := congrFun hc i
                      simp only [Finset.sum_apply, Pi.smul_apply] at this
                      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
                      rw [← this]; rfl
                  have h2 : ∃ (d : ℕ) (b : (Fin n →₀ ℕ) → Fin m → EuclideanSpace ℝ (Fin d)),
                      (∀ α β j j', α.degree ≤ t → β.degree ≤ t → inner ℝ (b α j) (b β j') = S (α + β) j j') ∧
                      ∀ u, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ, u = ∑ r, c r • b r.1.1 r.2 := by
                    obtain ⟨v, hv, hgen⟩ := h1
                    set V := Submodule.span ℝ (Set.range v) with hV
                    let φ := (stdOrthonormalBasis ℝ V).repr
                    have hmem : ∀ p, v p ∈ V := fun p => Submodule.subset_span ⟨p, rfl⟩
                    obtain ⟨bb, hbb⟩ : ∃ bb : (Fin n →₀ ℕ) → Fin m → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
                        ∀ α j (h : α.degree ≤ t), bb α j = φ ⟨v (⟨α, (hmono _ _).2 h⟩, j), hmem _⟩ :=
                      ⟨fun α j => if h : α.degree ≤ t then φ ⟨v (⟨α, (hmono _ _).2 h⟩, j), hmem _⟩ else 0,
                        fun α j h => by simp only [dif_pos h]⟩
                    refine ⟨Module.finrank ℝ V, bb, ?_, ?_⟩
                    · intro α β j j' hα hβ
                      rw [hbb _ _ hα, hbb _ _ hβ, LinearIsometryEquiv.inner_map_map]
                      exact hv _ _
                    · intro u
                      have key : ∀ x ∈ V, ∃ c : (monos (σ := Fin n) (t - dG G)) × Fin m → ℝ, 
                          x = ∑ r, c r • v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2) := by
                        intro x hx
                        have hsub : V ≤ Submodule.span ℝ (Set.range (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => v (⟨r.1.1, (hmono _ _).2 (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _))⟩, r.2))) := by
                          rw [hV, Submodule.span_le]
                          rintro _ ⟨p, rfl⟩
                          obtain ⟨c, hc⟩ := hgen p
                          exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, hc.symm⟩
                        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hsub hx)
                        exact ⟨c, hc.symm⟩
                      obtain ⟨c, hc⟩ := key (φ.symm u) (φ.symm u).2
                      refine ⟨c, ?_⟩
                      apply φ.symm.injective
                      apply Subtype.ext
                      rw [hc, map_sum, Submodule.coe_sum]
                      apply Finset.sum_congr rfl
                      intro r _
                      rw [hbb _ _ (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _)), map_smul, LinearIsometryEquiv.symm_apply_apply]
                      rfl
                  obtain ⟨d, b, hb, hgen⟩ := h2
                  have hsep : ∀ u, (∀ α j, α.degree ≤ t - dG G → inner ℝ u (b α j) = (0:ℝ)) → u = 0 := by
                    intro u hu
                    obtain ⟨c, hc⟩ := hgen u
                    have : inner ℝ u u = (0:ℝ) := by
                      conv_lhs => rw [hc]
                      rw [← hc, hc, inner_sum, ← hc]
                      apply Finset.sum_eq_zero
                      intro r _
                      rw [inner_smul_right, hu _ _ ((hmono _ _).1 r.1.2), mul_zero]
                    exact inner_self_eq_zero.1 this
                  have hop : ∃ X : Fin n → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
                      ∀ i u β j, β.degree + 1 ≤ t →
                        inner ℝ (X i u) (b β j) = (inner ℝ u (b (β + Finsupp.single i 1) j) : ℝ) := by
                    set T := Fintype.linearCombination ℝ
                      (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => b r.1.1 r.2) with hT
                    have hTs : LinearMap.range T = ⊤ := by
                      rw [LinearMap.range_eq_top]
                      intro u
                      obtain ⟨c, hc⟩ := hgen u
                      exact ⟨c, by rw [hc, hT, Fintype.linearCombination_apply]⟩
                    obtain ⟨g, hg⟩ := T.exists_rightInverse_of_surjective hTs
                    refine ⟨fun i => (Fintype.linearCombination ℝ
                      (fun r : (monos (σ := Fin n) (t - dG G)) × Fin m => b (r.1.1 + Finsupp.single i 1) r.2)) ∘ₗ g, ?_⟩
                    intro i u β j hβ
                    have hu : u = T (g u) := by
                      have := LinearMap.congr_fun hg u
                      simpa using this.symm
                    conv_rhs => rw [hu]
                    rw [hT, LinearMap.comp_apply, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
                      sum_inner, sum_inner]
                    apply Finset.sum_congr rfl
                    intro r _
                    have hr := (hmono _ _).1 r.1.2
                    rw [inner_smul_left, inner_smul_left, hb, hb]
                    · congr 2; abel
                    · omega
                    · simp only [map_add, Finsupp.degree_single]; omega
                    · simp only [map_add, Finsupp.degree_single]; omega
                    · omega
                  obtain ⟨X, hX⟩ := hop
                  have hXb : ∀ i α j, α.degree + 1 ≤ t → X i (b α j) = b (α + Finsupp.single i 1) j := by
                    intro i α j hα
                    rw [← sub_eq_zero]
                    apply hsep
                    intro β j' hβ
                    rw [inner_sub_left, hX _ _ _ _ (by omega), hb, hb, sub_eq_zero]
                    · exact congrArg (fun γ => S γ j j') (by abel)
                    · simp only [map_add, Finsupp.degree_single]; omega
                    · omega
                    · omega
                    · simp only [map_add, Finsupp.degree_single]; omega
                  have hXsymm : ∀ i, (X i).IsSymmetric := by
                    intro i u w
                    obtain ⟨c, hc⟩ := hgen w
                    rw [hc, map_sum, inner_sum, inner_sum]
                    apply Finset.sum_congr rfl
                    intro r _
                    have hr := (hmono _ _).1 r.1.2
                    rw [map_smul, inner_smul_right, inner_smul_right, hX _ _ _ _ (by omega), hXb _ _ _ (by omega)]
                  have hXcomm : Pairwise (Function.onFun Commute X) := by
                    intro i j hij
                    show X i * X j = X j * X i
                    apply LinearMap.ext
                    intro u
                    have key : ∀ α j', α.degree ≤ t - dG G → X i (X j (b α j')) = X j (X i (b α j')) := by
                      intro α j' hα
                      rw [← sub_eq_zero]
                      apply hsep
                      intro β j'' hβ
                      rw [hXb j α j' (by omega), hXb i α j' (by omega), inner_sub_left, hX _ _ _ _ (by omega), hX _ _ _ _ (by omega), hb, hb, sub_eq_zero]
                      · exact congrArg (fun γ => S γ j' j'') (by abel)
                      all_goals (simp only [map_add, Finsupp.degree_single]; omega)
                    obtain ⟨c, hc⟩ := hgen u
                    simp only [Module.End.mul_apply]
                    rw [hc]
                    simp only [map_sum, map_smul]
                    apply Finset.sum_congr rfl
                    intro r _
                    rw [key _ _ ((hmono _ _).1 r.1.2)]
                  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hXsymm hXcomm
                  have horth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hXsymm
                  have hf : ∀ j, ∃ f : (Fin n → ℝ) →₀ EuclideanSpace ℝ (Fin d),
                      (∀ a i, X i (f a) = a i • f a) ∧ (f.sum fun _ x => x) = b 0 j := by
                    intro j
                    have : b 0 j ∈ ⨆ χ : Fin n → ℝ, ⨅ i, Module.End.eigenspace (X i) (χ i) := by rw [htop]; trivial
                    obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 this
                    refine ⟨f, fun a i => ?_, hs⟩
                    exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (hf a) i)
                  choose w hwX hwsum using hf
                  have hworth : ∀ (a a' : Fin n → ℝ) (u u' : EuclideanSpace ℝ (Fin d)), a ≠ a' → (∀ i, X i u = a i • u) → (∀ i, X i u' = a' i • u') →
                      inner ℝ u u' = (0:ℝ) := by
                    intro a a' u u' haa h h'
                    have := horth haa ⟨u, (Submodule.mem_iInf _).2 fun i => Module.End.mem_eigenspace_iff.2 (h i)⟩
                      ⟨u', (Submodule.mem_iInf _).2 fun i => Module.End.mem_eigenspace_iff.2 (h' i)⟩
                    simpa using this
                  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n → ℝ), A = Finset.univ.biUnion fun j => (w j).support := ⟨_, rfl⟩
                  have hw0 : ∀ j, b 0 j = ∑ a ∈ A, w j a := by
                    intro j
                    rw [← hwsum j, Finsupp.sum]
                    apply Finset.sum_subset
                    · rw [hA]; exact Finset.subset_biUnion_of_mem (fun j => (w j).support) (Finset.mem_univ j)
                    · intro a _ ha; simpa using ha
                  have hwb : ∀ α j, α.degree ≤ t → b α j = ∑ a ∈ A, (eval a (monomial α (1:ℝ))) • w j a := by
                    have key : ∀ (e : ℕ) (α : Fin n →₀ ℕ) (j : Fin m), α.degree = e → α.degree ≤ t →
                        b α j = ∑ a ∈ A, (eval a (monomial α (1:ℝ))) • w j a := by
                      intro e
                      induction e with
                      | zero =>
                        intro α j h0 _
                        have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 h0
                        subst this
                        rw [hw0]
                        apply Finset.sum_congr rfl
                        intro a _
                        simp
                      | succ e ih =>
                        intro α j h0 ht
                        have hne : α ≠ 0 := by
                          rintro rfl
                          simp at h0
                        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
                        have hle : Finsupp.single i 1 ≤ α := by
                          rw [Finsupp.single_le_iff]
                          exact Nat.one_le_iff_ne_zero.2 hi
                        obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
                        have hd : β.degree = e := by
                          simp only [map_add, Finsupp.degree_single] at h0; omega
                        have hd' : β.degree + 1 ≤ t := by
                          simp only [map_add, Finsupp.degree_single] at ht; omega
                        rw [← hXb i β j hd', ih β j hd (by omega), map_sum]
                        apply Finset.sum_congr rfl
                        intro a _
                        rw [map_smul, hwX, smul_smul]
                        congr 1
                        have : eval a (monomial (β + Finsupp.single i 1) (1:ℝ)) = eval a (monomial β (1:ℝ)) * eval a (monomial (Finsupp.single i 1) (1:ℝ)) := by
                          rw [← map_mul, monomial_mul, one_mul]
                        rw [this]
                        congr 1
                        rw [← X_pow_eq_monomial]; simp
                    exact fun α j h => key _ α j rfl h
                  have hSf : ∀ α j j', α.degree ≤ 2 * t → S α j j' = ∑ a ∈ A, eval a (monomial α (1:ℝ)) * inner ℝ (w j a) (w j' a) := by
                    intro γ j j' hγ
                    obtain ⟨α, β, hαβ, hα, hβ⟩ : ∃ α β : Fin n →₀ ℕ, α + β = γ ∧ α.degree ≤ t ∧ β.degree ≤ t := by
                      obtain ⟨α, hα, hd⟩ := Finsupp.exists_le_degree_eq γ (min t γ.degree) (min_le_right _ _)
                      refine ⟨α, γ - α, add_tsub_cancel_of_le hα, by omega, ?_⟩
                      have h : α + (γ - α) = γ := add_tsub_cancel_of_le hα
                      have h' := congrArg Finsupp.degree h
                      rw [map_add] at h'
                      omega
                    rw [← hαβ, ← hb α β j j' hα hβ, hwb _ _ hα, hwb _ _ hβ, sum_inner]
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [inner_sum, Finset.sum_eq_single a]
                    · have : eval a (monomial (α + β) (1:ℝ)) = eval a (monomial α (1:ℝ)) * eval a (monomial β (1:ℝ)) := by
                        rw [← map_mul, monomial_mul, one_mul]
                      rw [inner_smul_left, inner_smul_right, this]
                      simp only [RCLike.conj_to_real]; ring
                    · intro a' _ hne
                      rw [inner_smul_left, inner_smul_right, hworth a a' _ _ hne.symm (hwX j a) (hwX j' a')]
                      simp
                    · exact fun h => absurd ha h
                  have hmemX : ∀ a ∈ A, ∀ j, w j a ≠ 0 → a ∈ Xset G := by
                    intro a ha j0 hwne
                    have hmonmul : ∀ (a : Fin n → ℝ) (α β : Fin n →₀ ℕ), eval a (monomial (α + β) (1:ℝ)) = eval a (monomial α (1:ℝ)) * eval a (monomial β (1:ℝ)) := by
                      intro a α β
                      rw [← map_mul, monomial_mul, one_mul]
                    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                    · ext i j
                      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
                      rw [hG.apply]
                    intro z
                    obtain ⟨c, hc⟩ := hgen (w j0 a)
                    obtain ⟨ω, hω⟩ : ∃ ω : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d), ∀ a', ω a' =
                        ∑ r, (c r * eval a' (monomial r.1.1 (1:ℝ))) • w r.2 a' := ⟨_, fun _ => rfl⟩
                    have hsum : ∑ a' ∈ A, ω a' = w j0 a := by
                      rw [hc]
                      simp only [hω]
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl
                      intro r _
                      rw [hwb _ _ (((hmono _ _).1 r.1.2).trans (Nat.sub_le _ _)), Finset.smul_sum]
                      apply Finset.sum_congr rfl
                      intro a' _
                      rw [smul_smul]
                    have hωX : ∀ a' i, X i (ω a') = a' i • ω a' := by
                      intro a' i
                      rw [hω, map_sum, Finset.smul_sum]
                      apply Finset.sum_congr rfl
                      intro r _
                      rw [map_smul, hwX, smul_comm]
                    have hself : ∀ a' ∈ A, inner ℝ (ω a') (ω a') = (inner ℝ (ω a') (w j0 a) : ℝ) := by
                      intro a' ha'
                      rw [← hsum, inner_sum, Finset.sum_eq_single a']
                      · intro a'' _ hne
                        exact hworth _ _ _ _ hne.symm (hωX _) (hωX _)
                      · exact fun h => absurd ha' h
                    have hzero : ∀ a' ∈ A, a' ≠ a → ω a' = 0 := by
                      intro a' ha' hne
                      have := hself a' ha'
                      rw [hworth _ _ _ _ hne (hωX _) (hwX j0 a)] at this
                      exact inner_self_eq_zero.1 this
                    have hωa : ω a = w j0 a := by
                      rw [← hsum, Finset.sum_eq_single a]
                      · intro a' ha' hne; exact hzero a' ha' hne
                      · exact fun h => absurd ha h
                    have hdeg : ∀ γ ∈ suppMat G, γ.degree ≤ 2 * dG G := by
                      intro γ hγ
                      simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and] at hγ
                      obtain ⟨p, hp⟩ := hγ
                      have h1 : γ.degree ≤ (G p.1 p.2).totalDegree := by
                        have := le_totalDegree hp
                        rwa [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype γ (fun _ e => e) (fun _ => rfl)]
                      have h2 : (G p.1 p.2).totalDegree ≤ degMat G :=
                        Finset.le_sup (f := fun p : Fin q × Fin q => (G p.1 p.2).totalDegree) (Finset.mem_univ p)
                      have h3 : degMat G ≤ 2 * dG G := by unfold dG; omega
                      omega
                    have hev : ∀ (a' : Fin n → ℝ) κ κ', eval a' (G κ κ') = ∑ γ ∈ suppMat G, eval a' (monomial γ (1:ℝ)) * coeff γ (G κ κ') := by
                      intro a' κ κ'
                      conv_lhs => rw [(G κ κ').as_sum, map_sum]
                      have hs : (G κ κ').support ⊆ suppMat G := by
                        intro γ hγ
                        simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                        exact ⟨(κ, κ'), hγ⟩
                      rw [← Finset.sum_subset hs]
                      · apply Finset.sum_congr rfl
                        intro γ _
                        simp [eval_monomial, mul_comm]
                      · intro γ _ hγ
                        rw [MvPolynomial.notMem_support_iff.1 hγ, mul_zero]
                    have hentry : ∀ p p', locMat (t - dG G) G S p p' = ∑ a' ∈ A,
                        (eval a' (monomial p.1.1 (1:ℝ)) * eval a' (monomial p'.1.1 (1:ℝ)) * inner ℝ (w p.2.1 a') (w p'.2.1 a')) * eval a' (G p.2.2 p'.2.2) := by
                      intro p p'
                      simp only [locMat, Matrix.of_apply]
                      simp only [hev, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl
                      intro γ hγ
                      have hp := (hmono _ _).1 p.1.2
                      have hp' := (hmono _ _).1 p'.1.2
                      have hg := hdeg γ hγ
                      rw [hSf _ _ _ (by simp only [map_add]; omega), Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro a' _
                      rw [hmonmul, hmonmul]
                      ring
                    have hnn := hLt.dotProduct_mulVec_nonneg (fun p => c (p.1, p.2.1) * z p.2.2)
                    have hform : star (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) => c (p.1, p.2.1) * z p.2.2) ⬝ᵥ
                        (locMat (t - dG G) G S *ᵥ (fun p => c (p.1, p.2.1) * z p.2.2)) =
                        ∑ a' ∈ A, (star z ⬝ᵥ (G.map (eval a') *ᵥ z)) * inner ℝ (ω a') (ω a') := by
                      have e1 : ∀ F : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) → ℝ,
                          ∑ p, F p = ∑ r : (monos (σ := Fin n) (t - dG G)) × Fin m, ∑ κ, F (r.1, (r.2, κ)) := by
                        intro F
                        rw [← Equiv.sum_comp (Equiv.prodAssoc _ _ _) F, Fintype.sum_prod_type]
                        rfl
                      have e2 : star (fun p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q) => c (p.1, p.2.1) * z p.2.2) ⬝ᵥ
                        (locMat (t - dG G) G S *ᵥ (fun p => c (p.1, p.2.1) * z p.2.2)) =
                          ∑ a' ∈ A, ∑ p : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q), ∑ p' : (monos (σ := Fin n) (t - dG G)) × (Fin m × Fin q),
                          (c (p.1, p.2.1) * z p.2.2) * (((eval a' (monomial p.1.1 (1:ℝ)) * eval a' (monomial p'.1.1 (1:ℝ)) * inner ℝ (w p.2.1 a') (w p'.2.1 a')) * eval a' (G p.2.2 p'.2.2)) * (c (p'.1, p'.2.1) * z p'.2.2)) := by
                        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
                        rw [Finset.sum_comm]
                        apply Finset.sum_congr rfl
                        intro p _
                        rw [Finset.sum_comm, Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro p' _
                        rw [hentry, Finset.sum_mul, Finset.mul_sum]
                      rw [e2]
                      apply Finset.sum_congr rfl
                      intro a' _
                      rw [e1]
                      simp only [e1]
                      have e3 : (inner ℝ (ω a') (ω a') : ℝ) = ∑ r, ∑ r', (c r * eval a' (monomial r.1.1 (1:ℝ))) * ((c r' * eval a' (monomial r'.1.1 (1:ℝ))) * inner ℝ (w r.2 a') (w r'.2 a')) := by
                        rw [hω, sum_inner]
                        apply Finset.sum_congr rfl
                        intro r _
                        rw [inner_sum]
                        apply Finset.sum_congr rfl
                        intro r' _
                        rw [inner_smul_left, inner_smul_right]; simp
                      have e4 : star z ⬝ᵥ (G.map (eval a') *ᵥ z) = ∑ κ, ∑ κ', z κ * (eval a' (G κ κ') * z κ') := by
                        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.map_apply, Finset.mul_sum]
                      rw [e3, e4, Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro r _
                      rw [Finset.sum_comm, Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro r' _
                      rw [Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro κ _
                      rw [Finset.sum_mul]
                      apply Finset.sum_congr rfl
                      intro κ' _
                      ring
                    rw [hform, Finset.sum_eq_single a] at hnn
                    · have hpos : (0:ℝ) < inner ℝ (ω a) (ω a) := by
                        rw [hωa]; exact real_inner_self_pos.2 hwne
                      exact nonneg_of_mul_nonneg_left hnn hpos
                    · intro a' ha' hne
                      rw [hzero a' ha' hne, inner_zero_left, mul_zero]
                    · exact fun h => absurd ha h
                  set A' := A.filter (fun a => ∃ j, w j a ≠ 0) with hA'
                  refine ⟨{ r := A'.card, pts := fun i => (A'.equivFin.symm i).1, 
                            W := fun i => Matrix.of fun j j' => inner ℝ (w j (A'.equivFin.symm i).1) (w j' (A'.equivFin.symm i).1)
                            inj := ?_, mem := ?_, psd := ?_ }, ?_⟩
                  · intro i i' h
                    exact A'.equivFin.symm.injective (Subtype.ext h)
                  · intro i
                    obtain ⟨h1, j, h2⟩ := Finset.mem_filter.1 (A'.equivFin.symm i).2
                    exact hmemX _ h1 j h2
                  · intro i
                    exact Matrix.posSemidef_gram ℝ (fun j => w j (A'.equivFin.symm i).1)
                  · intro α hα
                    ext j j'
                    rw [hSf α j j' ((hmono _ _).1 hα)]
                    simp only [AtomicMeasure.moments, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
                    rw [Equiv.sum_comp A'.equivFin.symm (fun x : A' => eval x.1 (monomial α (1:ℝ)) * inner ℝ (w j x.1) (w j' x.1)),
                      Finset.sum_coe_sort A' (fun a => eval a (monomial α (1:ℝ)) * inner ℝ (w j a) (w j' a))]
                    apply Finset.sum_subset (Finset.filter_subset _ _)
                    intro a ha hna
                    have : w j a = 0 := by
                      by_contra h
                      exact hna (Finset.mem_filter.2 ⟨ha, j, h⟩)
                    rw [this, inner_zero_left, mul_zero]
                have qm_psd : ∀ {n m q k : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (hF : F ∈ QM k G) (x : Fin n → ℝ) (hx : x ∈ Xset G) (v : Fin m → ℝ), 0 ≤ v ⬝ᵥ (F.map (eval x)) *ᵥ v := by
                  intro n m q k G F hF x hx v
                  obtain ⟨Sig0, Sig1, ⟨l0, T0, rfl⟩, ⟨l1, T1, rfl⟩, _, _, rfl⟩ := hF
                  have hG : ∀ u : Fin q → ℝ, 0 ≤ ∑ b, ∑ a, u b * eval x (G b a) * u a := by
                    intro u
                    have hx' : (G.map (eval x)).PosSemidef := hx
                    have h := hx'.dotProduct_mulVec_nonneg u
                    simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Finset.mul_sum] at h
                    refine h.trans (le_of_eq ?_)
                    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by simp [mul_assoc]
                  have e0 : (T0ᵀ * T0).map (eval x) = (T0.map (eval x))ᵀ * (T0.map (eval x)) := by
                    ext i j; rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]; simp
                  have hpair : ∀ j k, (pairM (T1ᵀ * T1) G) j k =
                      ∑ a, ∑ b, (∑ l, T1 l (k, b) * T1 l (j, a)) * G b a := by
                    intro j k
                    simp only [pairM, trBlocks, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
                      Matrix.kroneckerMap_apply, Matrix.one_apply]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
                    · simp
                    · intro i _ hi; simp [hi]
                    · simp
                  have e1 : v ⬝ᵥ ((pairM (T1ᵀ * T1) G).map (eval x)) *ᵥ v =
                      ∑ l, ∑ b, ∑ a, (∑ k, eval x (T1 l (k, b)) * v k) * eval x (G b a) *
                        (∑ j, eval x (T1 l (j, a)) * v j) := by
                    simp only [dotProduct, mulVec, Matrix.map_apply, hpair, map_sum, map_mul, Finset.mul_sum,
                      Finset.sum_mul]
                    -- LHS ∑ j k a b l ; RHS ∑ l b a k' j'
                    have R : ∀ H : Fin m → Fin m → Fin q → Fin q → Fin l1 → ℝ,
                        ∑ j, ∑ k, ∑ a, ∑ b, ∑ l, H j k a b l = ∑ l, ∑ b, ∑ a, ∑ j, ∑ k, H j k a b l := by
                      intro H
                      have s1 : ∀ j, ∑ k, ∑ a, ∑ b, ∑ l, H j k a b l = ∑ l, ∑ b, ∑ a, ∑ k, H j k a b l := by
                        intro j
                        have : ∀ k, ∑ a, ∑ b, ∑ l, H j k a b l = ∑ l, ∑ b, ∑ a, H j k a b l := by
                          intro k
                          rw [Finset.sum_comm]
                          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q))) (t := (Finset.univ : Finset (Fin l1)))]
                        simp_rw [this]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun l _ => ?_
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun b _ => ?_
                        rw [Finset.sum_comm]
                      simp_rw [s1]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun l _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [Finset.sum_comm]
                    rw [R]
                    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
                        Finset.sum_congr rfl fun k _ => by ring
                  have e2 : (T0ᵀ * T0 + pairM (T1ᵀ * T1) G).map (eval x) =
                      (T0ᵀ * T0).map (eval x) + (pairM (T1ᵀ * T1) G).map (eval x) := by
                    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
                  rw [e2, Matrix.add_mulVec, dotProduct_add, e1, e0]
                  refine add_nonneg ?_ (Finset.sum_nonneg fun l _ => hG _)
                  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
                  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
                have HsL : ∀ {ℓ : ℕ} (v : (Fin ℓ →₀ ℕ) → ℝ), ∃ L : MvPolynomial (Fin ℓ) ℝ →ₗ[ℝ] ℝ, (∀ p, L p = Hs v p) ∧ ∀ α c, L (monomial α c) = c * v α := by
                  intro ℓ v
                  refine ⟨(MvPolynomial.basisMonomials (Fin ℓ) ℝ).constr ℝ v, ?_, ?_⟩
                  · intro p
                    rw [Module.Basis.constr_apply]
                    simp only [Hs, Finsupp.sum, smul_eq_mul]
                    rfl
                  · intro α c
                    have : monomial α c = c • (MvPolynomial.basisMonomials (Fin ℓ) ℝ) α := by
                      simp [MvPolynomial.smul_monomial]
                    rw [this, map_smul, Module.Basis.constr_basis, smul_eq_mul]
                have rieszL : ∀ {n m : ℕ} (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)), ∃ L : MatSeq (Fin n) (Fin m) →ₗ[ℝ] ℝ, ∀ S, L S = riesz S F := by
                  intro n m F
                  refine ⟨∑ α ∈ suppMat F, (Matrix.traceLinearMap (Fin m) ℝ ℝ) ∘ₗ (LinearMap.mulLeft ℝ (coeffMat F α)) ∘ₗ (LinearMap.proj α), ?_⟩
                  intro S
                  simp [riesz]
                have rieszPL : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)), ∃ L : MatSeq (Fin n) (Fin m) →ₗ[ℝ] MvPolynomial (Fin ℓ) ℝ, ∀ S, L S = rieszP S P := by
                  intro ℓ n m P
                  choose L hL using fun F => rieszL (n := n) (m := m) F
                  refine ⟨∑ β ∈ suppMat (Py P), (monomial β) ∘ₗ L (Pbeta P β), ?_⟩
                  intro S
                  simp [rieszP, hL]
                have rieszAtom : ∀ {n m : ℕ} (F : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ)) (a : Fin n → ℝ) (W : Matrix (Fin m) (Fin m) ℝ), riesz (fun α => eval a (monomial α (1:ℝ)) • W) F = trace (F.map (eval a) * W) := by
                  intro n m F a W
                  have : F.map (eval a) = ∑ α ∈ suppMat F, eval a (monomial α (1:ℝ)) • coeffMat F α := by
                    ext i j
                    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, coeffMat]
                    rw [MvPolynomial.eval_eq]
                    rw [Finset.sum_subset (s₁ := (F i j).support) (s₂ := suppMat F)]
                    · refine Finset.sum_congr rfl fun α _ => ?_
                      rw [eval_monomial, smul_eq_mul, Finsupp.prod, one_mul, mul_comm]
                    · intro x hx
                      simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                      exact ⟨(i,j), hx⟩
                    · intro x _ hx
                      rw [MvPolynomial.notMem_support_iff.mp hx, zero_mul]
                  rw [this, Finset.sum_mul, Matrix.trace_sum, riesz]
                  refine Finset.sum_congr rfl fun α _ => ?_
                  simp
                have pyEval : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (y : Fin ℓ → ℝ) (a : Fin n → ℝ), evalP P y a = ∑ β ∈ suppMat (Py P), eval y (monomial β (1:ℝ)) • (Pbeta P β).map (eval a) := by
                  intro ℓ n m P y a
                  ext i j
                  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, evalP, Pbeta, coeffMat]
                  have h1 : eval (Sum.elim y a) (P i j) = eval₂ (eval a) y (Py P i j) := by
                    simp only [Py, Matrix.map_apply]
                    induction P i j using MvPolynomial.induction_on with
                    | C r => rw [sumAlgEquiv_C_inl]; simp
                    | add p q hp hq => simp [hp, hq]
                    | mul_X p s hp =>
                      rw [map_mul, map_mul, eval₂_mul, hp]
                      congr 1
                      cases s with
                      | inl s => rw [sumAlgEquiv_X_inl]; simp
                      | inr s => rw [sumAlgEquiv_X_inr]; simp
                  rw [h1, MvPolynomial.eval₂_eq]
                  rw [Finset.sum_subset (s₁ := (Py P i j).support) (s₂ := suppMat (Py P))]
                  · refine Finset.sum_congr rfl fun α _ => ?_
                    rw [eval_monomial, smul_eq_mul, Finsupp.prod, one_mul, mul_comm]
                  · intro x hx
                    simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                    exact ⟨(i,j), hx⟩
                  · intro x _ hx
                    rw [MvPolynomial.notMem_support_iff.mp hx, map_zero, zero_mul]
                have rieszPAtom : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (y : Fin ℓ → ℝ) (a : Fin n → ℝ) (W : Matrix (Fin m) (Fin m) ℝ), eval y (rieszP (fun α => eval a (monomial α (1:ℝ)) • W) P) = trace (evalP P y a * W) := by
                  intro ℓ n m P y a W
                  rw [pyEval, Finset.sum_mul, Matrix.trace_sum, rieszP, map_sum]
                  refine Finset.sum_congr rfl fun β _ => ?_
                  rw [rieszAtom]
                  simp [eval_monomial]
                  ring
                have HsRiesz : ∀ {ℓ n m : ℕ} (sv : (Fin ℓ →₀ ℕ) → ℝ) (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (a : Fin n → ℝ) (W : Matrix (Fin m) (Fin m) ℝ), Hs sv (rieszP (fun α => eval a (monomial α (1:ℝ)) • W) P) = trace ((HsP sv P).map (eval a) * W) := by
                  intro ℓ n m sv P a W
                  obtain ⟨L, hL, hL2⟩ := HsL sv
                  rw [← hL, rieszP, map_sum]
                  have : (HsP sv P).map (eval a) = ∑ β ∈ suppMat (Py P), sv β • (Pbeta P β).map (eval a) := by
                    ext i j
                    simp [HsP, Matrix.sum_apply, MvPolynomial.smul_eval]
                  rw [this, Finset.sum_mul, Matrix.trace_sum]
                  refine Finset.sum_congr rfl fun β _ => ?_
                  rw [hL2, rieszAtom]
                  simp [mul_comm]
                have trVec : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), trace (A * vecMulVec v v) = v ⬝ᵥ A *ᵥ v := by
                  intro m A v
                  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
                have quadRiesz : ∀ {ℓ n m : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (x : Fin n → ℝ) (v : Fin m → ℝ), quadForm (-(Patx P x)) v = - rieszP (fun α => eval x (monomial α (1:ℝ)) • vecMulVec v v) P := by
                  intro ℓ n m P x v
                  apply MvPolynomial.funext
                  intro y
                  rw [map_neg, rieszPAtom, trVec]
                  have h2 : ∀ p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ, eval y (aeval (Sum.elim (X : Fin ℓ → MvPolynomial (Fin ℓ) ℝ) fun i => C (x i)) p) = eval (Sum.elim y x) p := by
                    intro p
                    induction p using MvPolynomial.induction_on with
                    | C r => simp
                    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
                    | mul_X p s hp =>
                      rw [map_mul, map_mul, map_mul, hp]
                      cases s <;> simp
                  simp only [quadForm, Patx, Matrix.neg_apply, Matrix.map_apply, map_sum, map_mul, map_neg, h2, evalP, dotProduct, mulVec, Finset.mul_sum, eval_C]
                  simp [mul_assoc]
                have rieszDeg : ∀ {ℓ n m s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ) (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (S : MatSeq (Fin n) (Fin m)), (rieszP S P).totalDegree ≤ ky f θ P ∧ ∀ β ∈ suppMat (Py P), ∀ α ∈ suppMat (Pbeta P β), ∃ p : Fin m × Fin m, β.degree ≤ degY (P p.1 p.2) ∧ α.degree ≤ degX (P p.1 p.2) := by
                  intro ℓ n m s f θ P S
                  have hc : ∀ (p : MvPolynomial (Fin ℓ ⊕ Fin n) ℝ) (β : Fin ℓ →₀ ℕ) (α : Fin n →₀ ℕ), coeff α (coeff β (sumAlgEquiv ℝ (Fin ℓ) (Fin n) p)) ≠ 0 → ∃ δ ∈ p.support, (∀ j, δ (Sum.inl j) = β j) ∧ (∀ i, δ (Sum.inr i) = α i) := by
                    intro p β α h
                    refine ⟨Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, α), ?_, ?_, ?_⟩
                    · rw [MvPolynomial.mem_support_iff]
                      convert h using 1
                      simp [sumAlgEquiv, coeff, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]
                    · intro j; simp
                    · intro j; simp
                  have hdeg : ∀ β ∈ suppMat (Py P), ∀ α ∈ suppMat (Pbeta P β), ∃ p : Fin m × Fin m, β.degree ≤ degY (P p.1 p.2) ∧ α.degree ≤ degX (P p.1 p.2) := by
                    intro β hβ α hα
                    simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and, MvPolynomial.mem_support_iff] at hα
                    obtain ⟨p, hp⟩ := hα
                    obtain ⟨δ, hδ, h1, h2⟩ := hc _ _ _ hp
                    refine ⟨p, ?_, ?_⟩
                    · rw [Finsupp.degree_eq_sum]
                      simp only [← h1]
                      exact Finset.le_sup (f := fun α : (Fin ℓ ⊕ Fin n) →₀ ℕ => ∑ j, α (Sum.inl j)) hδ
                    · rw [Finsupp.degree_eq_sum]
                      simp only [← h2]
                      exact Finset.le_sup (f := fun α : (Fin ℓ ⊕ Fin n) →₀ ℕ => ∑ j, α (Sum.inr j)) hδ
                  refine ⟨?_, hdeg⟩
                  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_)
                  by_cases hα : (suppMat (Pbeta P β)).Nonempty
                  · obtain ⟨α, hα⟩ := hα
                    obtain ⟨p, hp, -⟩ := hdeg β hβ α hα
                    refine (totalDegree_monomial_le _ _).trans ?_
                    refine le_trans ?_ (hp.trans ((Finset.le_sup (f := fun p : Fin m × Fin m => degY (P p.1 p.2)) (Finset.mem_univ p)).trans (le_trans (le_max_right _ _) (le_max_right _ _))))
                    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype]
                    · simp
                    · intro _; rfl
                  · rw [Finset.not_nonempty_iff_eq_empty] at hα
                    simp [riesz, hα]
                have qthetaNonneg : ∀ {ℓ s d : ℕ} (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (p : MvPolynomial (Fin ℓ) ℝ) (hp : p ∈ QTheta d θ) (y : Fin ℓ → ℝ) (hy : y ∈ Yset θ), 0 ≤ eval y p := by
                  intro ℓ s d θ p hp y hy
                  obtain ⟨Sig0, Sig1, ⟨l, T, hT⟩, ⟨l', T', hT'⟩, -, -, he⟩ := hp
                  have := congrFun (congrFun he 0) 0
                  simp only [Matrix.of_apply] at this
                  rw [this, hT, hT']
                  simp only [Matrix.add_apply, map_add, pairM, trBlocks, Matrix.of_apply, map_sum, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, map_mul, Fintype.sum_prod_type, Matrix.diagonal_apply]
                  refine add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Finset.sum_nonneg fun i _ => ?_)
                  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Fin.isValue, Matrix.one_apply_eq, map_one, one_mul]
                  rw [Finset.sum_eq_single i]
                  · simp only [if_true]
                    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (hy _)
                  · intro b _ hb
                    simp [hb]
                  · simp
                have rieszRep : ∀ {ℓ n m q : ℕ} (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (t : ℕ) (ht : (kx P G + 1) / 2 ≤ t) (S : MatSeq (Fin n) (Fin m)) (μ : AtomicMeasure m G) (hμ : Represents μ t S) (y : Fin ℓ → ℝ), eval y (rieszP S P) = ∑ i, trace (evalP P y (μ.pts i) * μ.W i) := by
                  intro ℓ n m q P G t ht S μ hμ y
                  obtain ⟨L, hL⟩ := rieszPL (ℓ := ℓ) (n := n) (m := m) P
                  have hd := (rieszDeg (0 : MvPolynomial (Fin ℓ) ℝ) (fun _ : Fin 0 => 0) P S).2
                  have hmem : ∀ α : Fin n →₀ ℕ, α.degree ≤ 2 * t → α ∈ monos (σ := Fin n) (2 * t) := by
                    intro α h
                    simp only [monos, Finset.mem_filter, Finset.mem_Iic]
                    refine ⟨fun i => ?_, h⟩
                    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                    exact (Finsupp.le_degree i α).trans h
                  have h1 : rieszP S P = rieszP μ.moments P := by
                    unfold rieszP
                    refine Finset.sum_congr rfl fun β hβ => ?_
                    congr 1
                    unfold riesz
                    refine Finset.sum_congr rfl fun α hα => ?_
                    rw [hμ α]
                    apply hmem
                    obtain ⟨p, -, hp⟩ := hd β hβ α hα
                    have h3 : degX (P p.1 p.2) ≤ kx P G := le_trans (Finset.le_sup (f := fun p : Fin m × Fin m => degX (P p.1 p.2)) (Finset.mem_univ p)) (le_max_left _ _)
                    omega
                  have h2 : μ.moments = ∑ i, (fun α => eval (μ.pts i) (monomial α (1:ℝ)) • μ.W i : MatSeq (Fin n) (Fin m)) := by
                    funext α
                    simp only [AtomicMeasure.moments, Finset.sum_apply]
                  rw [h1, h2, ← hL, map_sum, map_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hL, rieszPAtom]
                classical
                obtain ⟨ys, hys⟩ := hmin
                have hfs : fstar f θ P G = eval ys f := by
                  apply IsLeast.csInf_eq
                  exact ⟨⟨ys, hys.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hys.2 y hy⟩
                obtain ⟨hS1, hS2, hS3⟩ := hS
                have trnn : ∀ y ∈ Feasible θ P G, ∀ x ∈ Xset G, ∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosSemidef → 0 ≤ trace (evalP P y x * W) := by
                  intro y hy x hx W hW
                  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin m) (Fin m) ℝ, W = Rᴴ * R := by
                    open scoped MatrixOrder in
                    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
                  rw [hR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
                  exact ((hy.2 x hx).mul_mul_conjTranspose_same R).trace_nonneg
                have hfd : fdual5 f θ P G k = (Hs sv f : EReal) := by
                  apply IsLeast.csInf_eq
                  refine ⟨⟨sv, hs.1, rfl⟩, ?_⟩
                  rintro _ ⟨v, hv, rfl⟩
                  exact EReal.coe_le_coe_iff.2 (hs.2 v hv)
                have partI : ∀ t₁ : ℕ, 1 ≤ dG G → FECAt (kx P G) G k t₁ S → ∃ μ : AtomicMeasure m G, Represents μ t₁ S := by
                  intro t₁ hdG hF
                  obtain ⟨ht1, htk, hrank⟩ := hF
                  have hdt : dG G ≤ t₁ := by
                    have : degMat G ≤ kx P G := le_max_right _ _
                    unfold dG
                    omega
                  exact flat G hG k t₁ S hS1 hdG hdt htk hrank
                have hle : ∀ t₁, FECAt (kx P G) G k t₁ S → ∀ μ : AtomicMeasure m G, Represents μ t₁ S → ρ ≤ eval ys f := by
                  intro t₁ hF μ0 hμ0
                  have h1 := qthetaNonneg θ _ hS2 ys hys.1.1
                  simp only [map_sub, eval_C] at h1
                  rw [rieszRep P G t₁ hF.1 S μ0 hμ0] at h1
                  have h2 : 0 ≤ ∑ i, trace (evalP P ys (μ0.pts i) * μ0.W i) := Finset.sum_nonneg fun i _ => trnn ys hys.1 _ (μ0.mem i) _ (μ0.psd i)
                  linarith
                have hdθ : ∀ j, (θ j).totalDegree ≤ ky f θ P := fun j => le_trans (Finset.le_sup (f := fun j => (θ j).totalDegree) (Finset.mem_univ j)) (le_trans (le_max_left _ _) (le_max_right _ _))
                have hdf : f.totalDegree ≤ ky f θ P := le_max_left _ _
                have hdeq : dG (Matrix.diagonal θ) = dTheta θ := by
                  unfold dG dTheta
                  apply le_antisymm
                  · have hT : ∀ j, (θ j).totalDegree ≤ 2 * (Finset.univ.sup fun j => ((θ j).totalDegree + 1) / 2) := fun j => by
                      have := Finset.le_sup (f := fun j => ((θ j).totalDegree + 1) / 2) (Finset.mem_univ j)
                      omega
                    have : degMat (Matrix.diagonal θ) ≤ 2 * (Finset.univ.sup fun j => ((θ j).totalDegree + 1) / 2) := by
                      unfold degMat
                      refine Finset.sup_le fun p _ => ?_
                      by_cases h : p.1 = p.2
                      · rw [h, Matrix.diagonal_apply_eq]; exact hT _
                      · rw [Matrix.diagonal_apply_ne _ h, totalDegree_zero]; exact Nat.zero_le _
                    omega
                  · refine Finset.sup_le fun j _ => Nat.div_le_div_right ?_
                    have := Finset.le_sup (f := fun p : Fin s × Fin s => (Matrix.diagonal θ p.1 p.2).totalDegree) (Finset.mem_univ (j, j))
                    simp only [Matrix.diagonal_apply_eq] at this
                    unfold degMat
                    omega
                have hmem : ∀ (d : ℕ) (α : Fin ℓ →₀ ℕ), α.degree ≤ d → α ∈ monos (σ := Fin ℓ) d := by
                  intro d α h
                  simp only [monos, Finset.mem_filter, Finset.mem_Iic]
                  refine ⟨fun i => ?_, h⟩
                  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                  exact (Finsupp.le_degree i α).trans h
                have hev : ∀ (y : Fin ℓ → ℝ) (h : MvPolynomial (Fin ℓ) ℝ), eval y h = ∑ α ∈ h.support, coeff α h * eval y (monomial α (1:ℝ)) := by
                  intro y h
                  conv_lhs => rw [h.as_sum]
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun α _ => ?_
                  simp [eval_monomial]
                have hHsrep : ∀ t₂ (ν : AtomicProb θ), (∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), sv α = ν.moments α) → ∀ h : MvPolynomial (Fin ℓ) ℝ, h.totalDegree ≤ 2 * t₂ → Hs sv h = ∑ j, ν.wt j * eval (ν.pts j) h := by
                  intro t₂ ν hν h hh
                  have h1 : ∀ α ∈ h.support, coeff α h * sv α = ∑ j, ν.wt j * (coeff α h * eval (ν.pts j) (monomial α (1:ℝ))) := by
                    intro α hα
                    have hd : α.degree ≤ 2 * t₂ := le_trans (le_totalDegree hα) hh
                    rw [hν α (hmem _ _ hd), AtomicProb.moments, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun j _ => by ring
                  unfold Hs
                  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hev, Finset.mul_sum]
                have hq : ∀ (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ) ℝ)) (v : Fin m → ℝ) (y : Fin ℓ → ℝ), eval y (quadForm Q v) = v ⬝ᵥ Q.map (eval y) *ᵥ v := by
                  intro Q v y
                  simp only [quadForm, map_sum, map_mul, eval_C, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                have hbar : Assumption5 f θ P G → ∀ t₂, (ky f θ P + 1) / 2 ≤ t₂ → ∀ ν : AtomicProb θ, (∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), sv α = ν.moments α) → ν.barycenter ∈ Feasible θ P G ∧ eval ν.barycenter f ≤ Hs sv f := by
                  intro hA t₂ ht2 ν hν
                  obtain ⟨hf, hθ, hPc, hX⟩ := hA
                  have hw0 : ∀ j ∈ Finset.univ, 0 ≤ ν.wt j := fun j _ => (ν.pos j).le
                  have hw1 : ∑ j, ν.wt j = 1 := ν.sum_one
                  have jen : ∀ g : MvPolynomial (Fin ℓ) ℝ, ConvexOn ℝ Set.univ (fun y => eval y g) → eval ν.barycenter g ≤ ∑ j, ν.wt j * eval (ν.pts j) g := by
                    intro g hg
                    have := hg.map_sum_le hw0 hw1 (fun j _ => Set.mem_univ (ν.pts j))
                    simpa [AtomicProb.barycenter, smul_eq_mul] using this
                  refine ⟨⟨fun j => ?_, fun x hx => ?_⟩, ?_⟩
                  · have h1 := jen (-θ j) (hθ j)
                    simp only [map_neg, mul_neg, Finset.sum_neg_distrib] at h1
                    have h3 : 0 ≤ ∑ i, ν.wt i * eval (ν.pts i) (θ j) := Finset.sum_nonneg fun i _ => mul_nonneg (ν.pos i).le (ν.mem i j)
                    linarith
                  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                    · ext i j
                      simp only [Matrix.conjTranspose_apply, evalP, Matrix.map_apply, star_trivial]
                      rw [← hP.apply i j]
                    · intro v
                      rw [star_trivial]
                      have hg : ∀ y, eval y (quadForm (-(Patx P x)) v) = -(v ⬝ᵥ evalP P y x *ᵥ v) := fun y => by
                        rw [quadRiesz, map_neg, rieszPAtom, trVec]
                      have hconv : ConvexOn ℝ Set.univ (fun y => eval y (quadForm (-(Patx P x)) v)) := by
                        refine ⟨convex_univ, fun y1 _ y2 _ a b ha hb hab => ?_⟩
                        rcases ha.eq_or_lt with rfl | ha'
                        · obtain rfl : b = 1 := by linarith
                          simp
                        rcases hb.eq_or_lt with rfl | hb'
                        · obtain rfl : a = 1 := by linarith
                          simp
                        obtain rfl : b = 1 - a := by linarith
                        have hpsd := (hPc x hx y1 y2 a ha' (by linarith)).dotProduct_mulVec_nonneg v
                        simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hpsd
                        simp only [hq, smul_eq_mul]
                        linarith
                      have h1 := jen _ hconv
                      simp only [hg, mul_neg, Finset.sum_neg_distrib] at h1
                      have h2 := hHsrep t₂ ν hν (rieszP (fun α => eval x (monomial α (1:ℝ)) • vecMulVec v v) P) (by have := (rieszDeg f θ P (fun α => eval x (monomial α (1:ℝ)) • vecMulVec v v)).1; omega)
                      rw [HsRiesz, trVec] at h2
                      simp only [rieszPAtom, trVec] at h2
                      have h3 := qm_psd G _ hs.1.2.2 x hx v
                      linarith
                  · rw [hHsrep t₂ ν hν f (by omega)]
                    exact jen f hf
                have partII : ∀ t₂, 1 ≤ dTheta θ → (ky f θ P + 1) / 2 ≤ t₂ → t₂ ≤ k → (momentMat t₂ (scalarSeq sv)).rank = (momentMat (t₂ - dTheta θ) (scalarSeq sv)).rank → ∃ ν : AtomicProb θ, ∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), sv α = ν.moments α := by
                  intro t₂ hd ht2 htk hrank
                  have hdt : dTheta θ ≤ t₂ := by
                    refine le_trans (Finset.sup_le fun j _ => Nat.div_le_div_right (Nat.add_le_add_right (hdθ j) 1)) ht2
                  have hd' : 1 ≤ dG (Matrix.diagonal θ) := by rw [hdeq]; exact hd
                  have hdt' : dG (Matrix.diagonal θ) ≤ t₂ := by rw [hdeq]; exact hdt
                  have hrank' : (momentMat t₂ (scalarSeq sv)).rank = (momentMat (t₂ - dG (Matrix.diagonal θ)) (scalarSeq sv)).rank := by rw [hdeq]; exact hrank
                  obtain ⟨μ, hμ⟩ := flat (Matrix.diagonal θ) (Matrix.isSymm_diagonal θ) k t₂ (scalarSeq sv) hs.1.1 hd' hdt' htk hrank'
                  have hμ' : ∀ α ∈ monos (σ := Fin ℓ) (2 * t₂), ∑ i, eval (μ.pts i) (monomial α (1:ℝ)) * μ.W i 0 0 = sv α := by
                    intro α hα
                    have := congrFun (congrFun (hμ α hα) 0) 0
                    simpa [AtomicMeasure.moments, scalarSeq, Matrix.sum_apply] using this
                  have hsv0 : sv 0 = 1 := by
                    have := hs.1.2.1
                    simpa [Hs] using this
                  let e := Fintype.equivFin {i // μ.W i 0 0 ≠ 0}
                  have key : ∀ F : Fin μ.r → ℝ, (∀ i, μ.W i 0 0 = 0 → F i = 0) → ∑ j, F (e.symm j).1 = ∑ i, F i := by
                    intro F hF
                    rw [Equiv.sum_comp e.symm (fun i => F i.1)]
                    rw [← Finset.sum_subtype (Finset.univ.filter fun i => μ.W i 0 0 ≠ 0) (by simp) F]
                    exact Finset.sum_filter_of_ne (fun i _ h => fun h0 => h (hF i h0))
                  have hnn : ∀ i, 0 ≤ μ.W i 0 0 := fun i => (μ.psd i).diag_nonneg
                  refine ⟨⟨Fintype.card {i // μ.W i 0 0 ≠ 0}, fun j => μ.pts (e.symm j).1, fun j => μ.W (e.symm j).1 0 0, ?_, ?_, ?_, ?_⟩, ?_⟩
                  · intro a b hab
                    exact e.symm.injective (Subtype.ext (μ.inj hab))
                  · intro j i'
                    have := (μ.mem (e.symm j).1).diag_nonneg (i := i')
                    simpa [Matrix.diagonal_apply_eq] using this
                  · intro j
                    exact lt_of_le_of_ne (hnn _) (Ne.symm (e.symm j).2)
                  · rw [key (fun i => μ.W i 0 0) (fun i h => h), ← hsv0, ← hμ' 0 (hmem _ _ (by simp))]
                    simp
                  · intro α hα
                    rw [AtomicProb.moments, key (fun i => μ.W i 0 0 * eval (μ.pts i) (monomial α (1:ℝ))) (by intro i h; simp [h]), ← hμ' α hα]
                    exact Finset.sum_congr rfl fun i _ => by ring
                refine ⟨fun t₁ hdG hF => ?_, fun hA t₂ hd ht2 htk hrank => ?_, fun hA t₁ t₂ hdG hd hF ht2 htk hrank hpd => ?_⟩
                · obtain ⟨μ, hμ⟩ := partI t₁ hdG hF
                  refine ⟨⟨μ, hμ⟩, ?_⟩
                  rw [hS3, hfs]
                  exact EReal.coe_le_coe_iff.2 (hle t₁ hF μ hμ)
                · obtain ⟨ν, hν⟩ := partII t₂ hd ht2 htk hrank
                  refine ⟨⟨ν, hν⟩, ?_⟩
                  obtain ⟨hfeas, hfle⟩ := hbar hA t₂ ht2 ν hν
                  rw [hfd, hfs]
                  exact EReal.coe_le_coe_iff.2 ((hys.2 _ hfeas).trans hfle)
                · obtain ⟨μ0, hμ0⟩ := partI t₁ hdG hF
                  obtain ⟨ν0, hν0⟩ := partII t₂ hd ht2 htk hrank
                  have h1 := hle t₁ hF μ0 hμ0
                  obtain ⟨hfeas0, hfle0⟩ := hbar hA t₂ ht2 ν0 hν0
                  have h2 : eval ys f ≤ Hs sv f := (hys.2 _ hfeas0).trans hfle0
                  have hpd' : ρ = Hs sv f := by
                    rw [hS3, hfd] at hpd
                    exact EReal.coe_eq_coe_iff.1 hpd
                  have hρ : ρ = eval ys f := by linarith
                  have hHs : Hs sv f = eval ys f := by linarith
                  refine ⟨by rw [hS3, hfs, hρ], by rw [hfd, hfs, hHs], fun ν hν => ?_⟩
                  obtain ⟨hfeas, hfle⟩ := hbar hA t₂ ht2 ν hν
                  have hglob : IsGlobalMin f θ P G ν.barycenter := ⟨hfeas, fun y hy => (hfle.trans hHs.le).trans (hys.2 y hy)⟩
                  refine ⟨hglob, ?_⟩
                  intro μ hμ i mi v hv l
                  have hfb : eval ν.barycenter f = ρ := by
                    have := hys.2 _ hfeas
                    linarith
                  have h1 := qthetaNonneg θ _ hS2 ν.barycenter hfeas.1
                  simp only [map_sub, eval_C] at h1
                  rw [rieszRep P G t₁ hF.1 S μ hμ] at h1
                  have hnn : ∀ i ∈ Finset.univ, 0 ≤ trace (evalP P ν.barycenter (μ.pts i) * μ.W i) := fun i _ => trnn _ hfeas _ (μ.mem i) _ (μ.psd i)
                  have h2 : ∑ i, trace (evalP P ν.barycenter (μ.pts i) * μ.W i) = 0 := le_antisymm (by linarith) (Finset.sum_nonneg hnn)
                  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h2 i (Finset.mem_univ i)
                  have hv' : μ.W i = ∑ l, Matrix.vecMulVec (v l) (v l) := hv
                  rw [hv', Finset.mul_sum, Matrix.trace_sum] at h3
                  simp only [trVec] at h3
                  have hpsd := hfeas.2 _ (μ.mem i)
                  have hnn' : ∀ l ∈ Finset.univ, 0 ≤ v l ⬝ᵥ evalP P ν.barycenter (μ.pts i) *ᵥ v l := fun l _ => by simpa using hpsd.dotProduct_mulVec_nonneg (v l)
                  have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 h3 l (Finset.mem_univ l)
                  exact (hpsd.dotProduct_mulVec_zero_iff (v l)).1 (by simpa using h4)
