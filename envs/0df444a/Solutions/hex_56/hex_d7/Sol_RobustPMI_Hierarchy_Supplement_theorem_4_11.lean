-- Prove2me | solution 1 for RobustPMI.Hierarchy.Supplement.theorem_4_11
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:55:54.12149+00:00
-- url     : https://prove2.me/submissions/e9de4e6a-a8d3-439c-83c6-67e4c3d7a8f5

import Mathlib
import Definitions.hex_e8.hex_14.Def_RobustPMI_Hierarchy_Model
import Definitions.hex_55.hex_66.Def_RobustPMI_Hierarchy_Supplement_Model

open RobustPMI
open RobustPMI.Hierarchy
open RobustPMI.Hierarchy.Supplement

open MvPolynomial Matrix Filter Topology
set_option maxHeartbeats 0

/-- Theorem 4.11 (p. 21): let `(f_k^primal, S^{(k,⋆)})` and `s^{(k,⋆)}` be optimal solutions of
(4.4) and (4.5) for some `k ≥ ⌈k_x/2⌉`, and let the FEC (4.8) hold at the order
`⌈k_x/2⌉ ≤ t ≤ k`, with `d_G ≥ 1`. Then
(i) the truncation `(S^{(k,⋆)}_α)_{|α| ≤ 2t}` admits a representing measure
`Φ⋆ = ∑_i W_i δ_{x^{(i)}}`, `x^{(i)} ∈ 𝒳`, `W_i ⪰ 0`;
(ii) `f_k^primal ≤ f⋆`, with equality under Assumptions 1 and 3.
Consequently, under Assumptions 1 and 3, if `f_k^primal = f_k^dual` then
`f_k^primal = f_k^dual = f⋆`, (iii) `s_e^{(k,⋆)}` is an optimal solution of (RPMIO), and
(iv) for every such `Φ⋆` and every decomposition `W_i = ∑_l v^{(i,l)} (v^{(i,l)})ᵀ`,
`P(s_e^{(k,⋆)}, x^{(i)}) v^{(i,l)} = 0`. -/
theorem solution {ℓ n m q s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ)
    (θ : Fin s → MvPolynomial (Fin ℓ) ℝ)
    (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ))
    (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ))
    (hP : P.IsSymm) (hG : G.IsSymm) (hmin : ∃ y, IsGlobalMin f θ P G y)
    (k : ℕ) (hk : (kx P G + 1) / 2 ≤ k)
    (ρ : ℝ) (S : MatSeq (Fin n) (Fin m)) (hS : IsPrimalOpt f θ P G k ρ S)
    (sv : (Fin ℓ →₀ ℕ) → ℝ) (hs : IsDualMinimizer f θ P G k sv)
    (hdG : 1 ≤ dG G) (t : ℕ) (hFEC : FECAt (kx P G) G k t S) :
    (∃ μ : AtomicMeasure m G, Represents μ t S) ∧
    (fprimal f θ P G k ≤ (fstar f θ P G : EReal) ∧
      (Assumption1 f θ P G → Assumption3 θ P G →
        fprimal f θ P G k = (fstar f θ P G : EReal))) ∧
    (Assumption1 f θ P G → Assumption3 θ P G → fprimal f θ P G k = fdual f θ P G k →
      fprimal f θ P G k = (fstar f θ P G : EReal) ∧ fdual f θ P G k = (fstar f θ P G : EReal) ∧
      IsGlobalMin f θ P G (sE sv) ∧
      ∀ μ : AtomicMeasure m G, Represents μ t S →
        ∀ (i : Fin μ.r) (mi : ℕ) (v : Fin mi → Fin m → ℝ), IsRankOneDecomp (μ.W i) v →
          ∀ l, evalP P (sE sv) (μ.pts i) *ᵥ v l = 0) := by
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
            have sosA : ∀ {ℓ : ℕ} (h : MvPolynomial (Fin ℓ) ℝ) (hh : IsSOSConvex h) (y0 : Fin ℓ → ℝ), ∃ g : Fin ℓ → ℝ, IsSOSPoly (h - C (eval y0 h) - ∑ i, C (g i) * (X i - C (y0 i))) := by
              intro ℓ h hh y0
              classical
              obtain ⟨l, F, hF⟩ := hh
              let T : MvPolynomial (Fin ℓ) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ) ℝ := aeval (fun i => X i + C (y0 i))
              let T' : MvPolynomial (Fin ℓ) ℝ →ₐ[ℝ] MvPolynomial (Fin ℓ) ℝ := aeval (fun i => X i - C (y0 i))
              have hTX : ∀ i, T (X i) = X i + C (y0 i) := fun i => by simp [T]
              have hTX' : ∀ i, T' (X i) = X i - C (y0 i) := fun i => by simp [T']
              have hTC : ∀ c, T (C c) = C c := fun c => by simp [T, algebraMap_eq]
              have hTC' : ∀ c, T' (C c) = C c := fun c => by simp [T', algebraMap_eq]
              have hTT : ∀ p, T' (T p) = p := by
                intro p
                induction p using MvPolynomial.induction_on with
                | C a => rw [hTC, hTC']
                | add p q hp hq => rw [map_add, map_add, hp, hq]
                | mul_X p i hp => rw [map_mul, map_mul, hp, hTX, map_add, hTX', hTC']; ring
              have hder : ∀ i p, pderiv i (T p) = T (pderiv i p) := by
                intro i p
                induction p using MvPolynomial.induction_on with
                | C a => rw [hTC]; simp
                | add p q hp hq => simp only [map_add, hp, hq]
                | mul_X p j hp =>
                  rw [map_mul, hTX, Derivation.leibniz, hp, Derivation.leibniz]
                  simp only [map_add, smul_eq_mul, map_mul, hTX, pderiv_C, add_zero, pderiv_X]
                  congr 1
                  by_cases hij : i = j
                  · subst hij; simp
                  · simp [Pi.single_apply, Ne.symm hij]
              have heval : coeff 0 (T h) = eval y0 h := by
                rw [← constantCoeff_eq]
                have : ∀ p, constantCoeff (T p) = eval y0 p := by
                  intro p
                  induction p using MvPolynomial.induction_on with
                  | C a => rw [hTC]; simp
                  | add p q hp hq => simp only [map_add, hp, hq]
                  | mul_X p j hp => simp only [map_mul, hp, hTX, map_add, constantCoeff_X, constantCoeff_C, eval_X, zero_add]
                exact this h
              let p : Fin l → MvPolynomial (Fin ℓ) ℝ := fun k => ∑ i, X i * T (F k i)
              set h' := T h with hh'
              have hE1 : ∑ k, p k ^ 2 = ∑ i, ∑ j, X i * (X j * pderiv i (pderiv j h')) := by
                have h1 : ∀ i j, pderiv i (pderiv j h') = ∑ k, T (F k i) * T (F k j) := by
                  intro i j
                  rw [hh', hder, hder]
                  have := congrFun (congrFun hF i) j
                  simp only [hessian, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply] at this
                  rw [this, map_sum]
                  simp
                simp_rw [h1]
                simp only [p, pow_two, Finset.sum_mul_sum]
                simp only [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
              have hD : ∀ q : MvPolynomial (Fin ℓ) ℝ, ∀ α, coeff α (∑ i, X i * pderiv i q) = (α.degree : ℝ) * coeff α q := by
                intro q α
                induction q using MvPolynomial.induction_on' with
                | add p q hp hq =>
                  simp only [map_add, mul_add, Finset.sum_add_distrib, coeff_add, hp, hq]
                | monomial a b =>
                  simp only [X_mul_pderiv_monomial, ← Finset.sum_smul, coeff_smul, coeff_monomial]
                  by_cases h0 : a = α
                  · subst h0; simp [Finsupp.degree_eq_sum]
                  · simp [h0]
              have hE2 : ∀ α, coeff α (∑ k, p k ^ 2) = (α.degree : ℝ) * ((α.degree : ℝ) - 1) * coeff α h' := by
                intro α
                have h2 : ∑ i, ∑ j, X i * (X j * pderiv i (pderiv j h')) =
                    ∑ i, X i * pderiv i (∑ j, X j * pderiv j h') - ∑ i, X i * pderiv i h' := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [map_sum, ← Finset.mul_sum, ← mul_sub]
                  congr 1
                  simp only [Derivation.leibniz, Finset.sum_add_distrib, smul_eq_mul, pderiv_X]
                  rw [add_sub_assoc, left_eq_add, sub_eq_zero]
                  simp [Pi.single_apply]
                rw [hE1, h2, coeff_sub, hD, hD]
                ring
              have hp0 : ∀ k, coeff 0 (p k) = 0 := by
                intro k
                rw [← constantCoeff_eq]; simp [p]
              let N : ℕ := Finset.univ.sup fun k => (p k).totalDegree
              let c : Fin l → Fin N → MvPolynomial (Fin ℓ) ℝ := fun k a => homogeneousComponent ((a:ℕ)+1) (p k)
              have hpc : ∀ k, p k = ∑ a, c k a := by
                intro k
                have h1 : p k = ∑ i ∈ Finset.range (N+1), homogeneousComponent i (p k) := by
                  conv_lhs => rw [← sum_homogeneousComponent (φ := p k)]
                  apply Finset.sum_subset
                  · apply Finset.range_mono
                    have : (p k).totalDegree ≤ N := Finset.le_sup (f := fun k => (p k).totalDegree) (Finset.mem_univ k)
                    omega
                  · intro x _ hx
                    apply homogeneousComponent_eq_zero
                    simp at hx; omega
                rw [Finset.sum_range_succ', homogeneousComponent_zero, hp0, map_zero, add_zero] at h1
                rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => homogeneousComponent (i+1) (p k))]
              let w : ℕ → ℝ := fun d => 1 / ((d:ℝ) * ((d:ℝ) - 1))
              let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b => w (((a:ℕ)+1) + ((b:ℕ)+1))
              have hA : A.PosSemidef := by
                refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                · ext a b
                  simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, star_trivial]
                  rw [add_comm]
                · intro x
                  have hAi : ∀ a b, A a b = ∫ s in (0:ℝ)..1, (1 - s) * (s ^ (a:ℕ) * s ^ (b:ℕ)) := by
                    intro a b
                    have : ∀ s : ℝ, (1 - s) * (s ^ (a:ℕ) * s ^ (b:ℕ)) = s ^ ((a:ℕ)+(b:ℕ)) - s ^ ((a:ℕ)+(b:ℕ)+1) := by
                      intro s; ring
                    simp_rw [this]
                    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
                    simp only [A, w, Matrix.of_apply]
                    push_cast
                    have h1 : (a:ℝ) + b + 1 ≠ 0 := by positivity
                    have h2 : (a:ℝ) + b + 1 + 1 ≠ 0 := by positivity
                    have h3 : (a:ℝ) + 1 + (b + 1) ≠ 0 := by positivity
                    have h4 : (a:ℝ) + 1 + (b + 1) - 1 ≠ 0 := by
                      have : (a:ℝ) + 1 + (b + 1) - 1 = a + b + 1 := by ring
                      rw [this]; exact h1
                    field_simp
                    simp
                    ring
                  have hq : star x ⬝ᵥ A *ᵥ x = ∫ s in (0:ℝ)..1, (1 - s) * (∑ a, x a * s ^ (a:ℕ)) ^ 2 := by
                    have : ∀ s : ℝ, (1 - s) * (∑ a, x a * s ^ (a:ℕ)) ^ 2 = ∑ a, ∑ b, (x a * x b) * ((1 - s) * (s ^ (a:ℕ) * s ^ (b:ℕ))) := by
                      intro s
                      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b _ => by ring
                    simp_rw [this]
                    rw [intervalIntegral.integral_finsetSum (fun a _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
                    simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial, Pi.star_apply]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [intervalIntegral.integral_finsetSum (fun a _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [intervalIntegral.integral_const_mul, hAi]
                    ring
                  rw [hq]
                  apply intervalIntegral.integral_nonneg zero_le_one
                  intro s hs
                  have := hs.2
                  exact mul_nonneg (by linarith) (sq_nonneg _)
              obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin N) (Fin N) ℝ, A = Bᴴ * B := by
                open scoped MatrixOrder in
                exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
              let g : Fin ℓ → ℝ := fun i => coeff (Finsupp.single i 1) h'
              let r : Fin l → Fin N → MvPolynomial (Fin ℓ) ℝ := fun k e => ∑ a, C (B e a) * c k a
              have hr : ∑ k, ∑ e, r k e ^ 2 = ∑ k, ∑ a, ∑ b, C (A a b) * (c k a * c k b) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have : ∀ a b, A a b = ∑ e, B e a * B e b := by
                  intro a b
                  conv_lhs => rw [hB]
                  simp [Matrix.mul_apply]
                simp_rw [this]
                simp only [r, pow_two, Finset.sum_mul_sum]
                simp only [map_sum, map_mul, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
              have hcoef : ∀ α, coeff α (∑ k, ∑ e, r k e ^ 2) = w α.degree * coeff α (∑ k, p k ^ 2) := by
                intro α
                rw [hr]
                simp only [hpc, pow_two, Finset.sum_mul_sum]
                simp only [coeff_sum, coeff_C_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                have hm : (c k a * c k b).IsHomogeneous (((a:ℕ)+1) + ((b:ℕ)+1)) :=
                  (homogeneousComponent_isHomogeneous _ _).mul (homogeneousComponent_isHomogeneous _ _)
                by_cases hd : α.degree = ((a:ℕ)+1) + ((b:ℕ)+1)
                · rw [hd]; rfl
                · rw [hm.coeff_eq_zero hd]; simp
              have hmain : h' - C (eval y0 h) - ∑ i, C (g i) * X i = ∑ k, ∑ e, r k e ^ 2 := by
                ext α
                rw [hcoef, hE2, coeff_sub, coeff_sub, coeff_sum]
                simp only [coeff_C_mul, MvPolynomial.coeff_X, coeff_C, w]
                by_cases h0 : α = 0
                · subst h0
                  have : ∀ x : Fin ℓ, ¬ (Finsupp.single x 1 = (0 : Fin ℓ →₀ ℕ)) := by intro x; simp
                  simp [heval, this]
                · by_cases h1 : ∃ i, α = Finsupp.single i 1
                  · obtain ⟨i, rfl⟩ := h1
                    have : ∀ x : Fin ℓ, (Finsupp.single x 1 = (Finsupp.single i 1 : Fin ℓ →₀ ℕ)) ↔ x = i := by
                      intro x; simp [Finsupp.single_left_inj]
                    simp [this, g, Ne.symm h0]
                  · have h2 : 2 ≤ α.degree := by
                      by_contra hlt
                      have h01 : α.degree = 0 ∨ α.degree = 1 := by omega
                      rcases h01 with h01 | h01
                      · exact h0 ((Finsupp.degree_eq_zero_iff α).mp h01)
                      · apply h1
                        obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
                          by_contra hne; push Not at hne; exact h0 (Finsupp.ext hne)
                        refine ⟨i, ?_⟩
                        have hle : Finsupp.single i 1 ≤ α := by
                          rw [Finsupp.single_le_iff]; omega
                        obtain ⟨γ, rfl⟩ := exists_add_of_le hle
                        rw [map_add, Finsupp.degree_single] at h01
                        have : γ.degree = 0 := by omega
                        rw [Finsupp.degree_eq_zero_iff] at this
                        simp [this]
                    have h3 : ∀ x, ¬ (Finsupp.single x 1 = α) := fun x hx => h1 ⟨x, hx.symm⟩
                    have h4 : (2:ℝ) ≤ α.degree := by exact_mod_cast h2
                    have h5 : (α.degree:ℝ) ≠ 0 := by linarith
                    have h6 : (α.degree:ℝ) - 1 ≠ 0 := by linarith
                    simp only [h3, Ne.symm h0, if_false, mul_zero, Finset.sum_const_zero, sub_zero]
                    field_simp
              refine ⟨g, l * N, fun x => T' (r (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2), ?_⟩
              have h7 := congrArg T' hmain
              rw [hh'] at h7
              simp only [map_sub, map_sum, map_mul, map_pow, hTT, hTC', hTX'] at h7
              rw [h7, ← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
            have sosDeg : ∀ {ℓ N : ℕ} (r : Fin N → MvPolynomial (Fin ℓ) ℝ) (i : Fin N), 2 * (r i).totalDegree ≤ (∑ j, r j ^ 2).totalDegree := by
              intro ℓ N r i
              classical
              let M : ℕ := Finset.univ.sup fun j => (r j).totalDegree
              have hM : ∀ j, (r j).totalDegree ≤ M := fun j => Finset.le_sup (f := fun j => (r j).totalDegree) (Finset.mem_univ j)
              obtain ⟨i0, hi0⟩ : ∃ i0, (r i0).totalDegree = M := by
                have : Nonempty (Fin N) := ⟨i⟩
                obtain ⟨i0, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N)) Finset.univ_nonempty (fun j => (r j).totalDegree)
                exact ⟨i0, h.symm⟩
              suffices hs : 2 * M ≤ (∑ j, r j ^ 2).totalDegree from le_trans (Nat.mul_le_mul_left 2 (hM i)) hs
              by_contra hlt
              push Not at hlt
              have hsq : ∀ p : MvPolynomial (Fin ℓ) ℝ, p.totalDegree ≤ M → homogeneousComponent (2*M) (p^2) = (homogeneousComponent M p)^2 := by
                intro p hp
                ext α
                rw [coeff_homogeneousComponent]
                have hh : ((homogeneousComponent M p)^2).IsHomogeneous (2*M) := by
                  have := (homogeneousComponent_isHomogeneous M p).pow 2
                  rwa [mul_comm] at this
                split_ifs with hd
                · rw [pow_two, pow_two, coeff_mul, coeff_mul]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
                  have hx' : x.1.degree + x.2.degree = 2 * M := by rw [← map_add, hx, hd]
                  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
                  by_cases h1 : x.1.degree = M
                  · have h2 : x.2.degree = M := by omega
                    simp [h1, h2]
                  · have hbig : M < x.1.degree ∨ M < x.2.degree := by omega
                    have hz : coeff x.1 p * coeff x.2 p = 0 := by
                      rcases hbig with hb | hb
                      · rw [coeff_eq_zero_of_totalDegree_lt (f := p) (d := x.1), zero_mul]
                        exact lt_of_le_of_lt hp hb
                      · rw [coeff_eq_zero_of_totalDegree_lt (f := p) (d := x.2), mul_zero]
                        exact lt_of_le_of_lt hp hb
                    simp [h1, hz]
                · rw [hh.coeff_eq_zero hd]
              have h0 : ∑ j, (homogeneousComponent M (r j))^2 = 0 := by
                rw [← homogeneousComponent_eq_zero _ _ hlt, map_sum]
                exact Finset.sum_congr rfl fun j _ => (hsq (r j) (hM j)).symm
              have hz : homogeneousComponent M (r i0) = 0 := by
                apply MvPolynomial.funext
                intro x
                have h1 := congrArg (eval x) h0
                simp only [map_sum, map_pow, map_zero] at h1 ⊢
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h1 i0 (Finset.mem_univ _)
                exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
              by_cases hr0 : r i0 = 0
              · rw [hr0, totalDegree_zero] at hi0
                omega
              · have hne : (r i0).support.Nonempty := by
                  rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
                obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ e => e)
                have hd2 : d.degree = M := by
                  rw [← hi0]; exact hdeg.symm
                have := congrArg (coeff d) hz
                rw [coeff_homogeneousComponent, if_pos hd2, coeff_zero] at this
                exact (mem_support_iff.mp hd) this
            have sosZero : ∀ {ℓ : ℕ} (h : MvPolynomial (Fin ℓ) ℝ) (y0 : Fin ℓ → ℝ) (hA : ∃ g : Fin ℓ → ℝ, IsSOSPoly (h - C (eval y0 h) - ∑ i, C (g i) * (X i - C (y0 i)))) (hnn : ∀ y, 0 ≤ eval y h) (h0 : eval y0 h = 0), IsSOSPoly h := by
              intro ℓ h y0 hA hnn h0
              classical
              obtain ⟨g, t, r, hr⟩ := hA
              have hid : h = ∑ i, C (g i) * (X i - C (y0 i)) + ∑ k, r k ^ 2 := by
                rw [← hr, h0, map_zero]; ring
              have hr0 : ∀ k, eval y0 (r k) = 0 := by
                have h1 := congrArg (eval y0) hid
                simp only [map_add, map_sum, map_mul, map_sub, eval_C, eval_X, sub_self, mul_zero, Finset.sum_const_zero, zero_add, map_pow, h0] at h1
                intro k
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h1.symm k (Finset.mem_univ _)
                exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
              have hg : g = 0 := by
                let L : MvPolynomial (Fin ℓ) ℝ →ₐ[ℝ] Polynomial ℝ := aeval (fun i => Polynomial.C (y0 i) + Polynomial.C (g i) * Polynomial.X)
                have hL : ∀ p s, Polynomial.eval s (L p) = eval (fun i => y0 i + g i * s) p := by
                  intro p s
                  induction p using MvPolynomial.induction_on with
                  | C a => simp [L]
                  | add p q hp hq => simp [hp, hq]
                  | mul_X p i hp => simp [hp, L]
                have hnn' : ∀ s, 0 ≤ Polynomial.eval s (L h) := fun s => by rw [hL]; exact hnn _
                have hz' : Polynomial.eval 0 (L h) = 0 := by rw [hL]; simpa using h0
                have hmin : IsLocalMin (fun s => Polynomial.eval s (L h)) 0 :=
                  Filter.Eventually.of_forall fun s => by simpa [hz'] using hnn' s
                have hd := hmin.deriv_eq_zero
                rw [Polynomial.deriv, hid] at hd
                have hrk : ∀ k, Polynomial.eval 0 (L (r k)) = 0 := fun k => by rw [hL]; simpa using hr0 k
                have hLX : ∀ i, L (X i) = Polynomial.C (y0 i) + Polynomial.C (g i) * Polynomial.X := fun i => by simp [L]
                have hLC : ∀ c, L (C c) = Polynomial.C c := fun c => by simp [L]
                simp only [map_add, map_sum, map_mul, map_sub, map_pow, hLX, hLC, Polynomial.eval_add, Polynomial.eval_finsetSum] at hd
                have e1 : ∀ i, Polynomial.eval 0 (Polynomial.derivative (Polynomial.C (g i) * (Polynomial.C (y0 i) + Polynomial.C (g i) * Polynomial.X - Polynomial.C (y0 i)))) = g i ^ 2 := by
                  intro i; simp [pow_two]
                have e2 : ∀ k, Polynomial.eval 0 (Polynomial.derivative (L (r k) ^ 2)) = 0 := by
                  intro k; simp [pow_two, hrk]
                simp only [e1, e2, Finset.sum_const_zero, add_zero] at hd
                funext i
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hd i (Finset.mem_univ _)
                exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
              refine ⟨t, r, ?_⟩
              rw [hid, hg]; simp
            have kkt_abs : ∀ {ℓ : ℕ} {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) (hK : IsCompact K) (ev : (Fin ℓ → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ) (f : (Fin ℓ → ℝ) → ℝ) (hf : ConvexOn ℝ Set.univ f) (hconc : ∀ c ∈ K, ConcaveOn ℝ Set.univ (fun y => ev y c)) (ybar : Fin ℓ → ℝ) (hbar : ∀ c ∈ K, 0 < ev ybar c) (fs : ℝ) (hfs : ∀ y, (∀ c ∈ K, 0 ≤ ev y c) → fs ≤ f y), ∃ Λ : ℝ, 0 ≤ Λ ∧ ∃ p ∈ convexHull ℝ (insert (0 : ι → ℝ) ((fun c => Λ • c) '' K)), ∀ y, fs ≤ f y - ev y p := by
              intro ℓ ι _ K hK ev f hf hconc ybar hbar fs hfs
              classical
              have hcont : ∀ y, Continuous (ev y) := fun y => LinearMap.continuous_of_finiteDimensional _
              -- compactness of convex hulls
              have hull : ∀ T : Set (ι → ℝ), IsCompact T → (0 : ι → ℝ) ∈ T → IsCompact (convexHull ℝ T) := by
                intro T hT h0
                have hcomp : IsCompact (stdSimplex ℝ (Fin (Module.finrank ℝ (ι → ℝ) + 1)) ×ˢ
                    Set.pi Set.univ (fun _ : Fin (Module.finrank ℝ (ι → ℝ) + 1) => T)) :=
                  (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hT)
                have himg := hcomp.image (f := fun wz : (Fin (Module.finrank ℝ (ι → ℝ) + 1) → ℝ) ×
                    (Fin (Module.finrank ℝ (ι → ℝ) + 1) → ι → ℝ) => ∑ i, wz.1 i • wz.2 i) (by fun_prop)
                convert himg using 1
                ext x
                constructor
                · intro hx
                  obtain ⟨ι', _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
                  have hcard : Fintype.card ι' ≤ Fintype.card (Fin (Module.finrank ℝ (ι → ℝ) + 1)) := by
                    rw [Fintype.card_fin]
                    exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
                  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
                  refine ⟨(Function.extend e w 0, Function.extend e z 0), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · intro i
                    by_cases hi : ∃ j, e j = i
                    · obtain ⟨j, rfl⟩ := hi
                      simp [e.injective.extend_apply, (hw j).le]
                    · simp [Function.extend_apply' _ _ _ hi]
                  · rw [← hw1]
                    symm
                    apply Fintype.sum_of_injective e e.injective
                    · intro i hi
                      exact Function.extend_apply' _ _ _ hi
                    · intro j; simp [e.injective.extend_apply]
                  · intro i _
                    by_cases hi : ∃ j, e j = i
                    · obtain ⟨j, rfl⟩ := hi
                      simp only [e.injective.extend_apply]
                      exact hz ⟨j, rfl⟩
                    · simp only [Function.extend_apply' _ _ _ hi]
                      exact h0
                  · rw [← hsum]
                    symm
                    apply Fintype.sum_of_injective e e.injective
                    · intro i hi
                      simp only [Function.extend_apply' w _ _ hi]; simp
                    · intro j; simp [e.injective.extend_apply]
                · rintro ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
                  exact (convex_convexHull ℝ T).sum_mem (fun i _ => hw0 i) hw1
                    (fun i _ => subset_convexHull ℝ T (hz i trivial))
              obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (hcont ybar).continuousOn hbar
              have hfb : fs ≤ f ybar := hfs ybar fun c hc => (hbar c hc).le
              obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (f ybar - fs) / δ := ⟨_, rfl⟩
              have hΛ : 0 ≤ Λ := by rw [hΛdef]; exact div_nonneg (by linarith) hδ.le
              have hΛδ : Λ * δ = f ybar - fs := by rw [hΛdef]; field_simp
              refine ⟨Λ, hΛ, ?_⟩
              set T : Set (ι → ℝ) := insert (0 : ι → ℝ) ((fun c => Λ • c) '' K) with hTdef
              have hT : IsCompact T := (hK.image (by fun_prop)).insert 0
              have h0T : (0 : ι → ℝ) ∈ T := Set.mem_insert _ _
              have hD := hull T hT h0T
              have h0D : (0 : ι → ℝ) ∈ convexHull ℝ T := subset_convexHull ℝ T h0T
              have hDc : ∀ p ∈ convexHull ℝ T, ConcaveOn ℝ Set.univ (fun y => ev y p) := by
                have hsub : convexHull ℝ T ⊆ {p | ConcaveOn ℝ Set.univ (fun y => ev y p)} := by
                  apply convexHull_min
                  · intro p hp
                    rcases hp with rfl | ⟨c, hc, rfl⟩
                    · simp only [Set.mem_setOf_eq, map_zero]; exact concaveOn_const 0 convex_univ
                    · simp only [Set.mem_setOf_eq, map_smul]
                      exact (hconc c hc).smul hΛ
                  · intro p hp p' hp' a b ha hb hab
                    simp only [Set.mem_setOf_eq, map_add, map_smul] at *
                    exact (hp.smul ha).add (hp'.smul hb)
                exact hsub
              -- penalty claim
              have hpen : ∀ y, ∃ p ∈ convexHull ℝ T, fs ≤ f y - ev y p := by
                intro y
                by_cases hy : ∀ c ∈ K, 0 ≤ ev y c
                · exact ⟨0, h0D, by simpa using hfs y hy⟩
                · push_neg at hy
                  obtain ⟨c1, hc1, hc1n⟩ := hy
                  obtain ⟨c0, hc0, hmin⟩ := hK.exists_isMinOn ⟨c1, hc1⟩ (hcont y).continuousOn
                  have hmin' : ∀ c ∈ K, ev y c0 ≤ ev y c := fun c hc => hmin hc
                  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = -ev y c0 := ⟨_, rfl⟩
                  have hηp : 0 < η := by have := hmin' c1 hc1; linarith
                  refine ⟨Λ • c0, subset_convexHull ℝ T (Set.mem_insert_of_mem _ ⟨c0, hc0, rfl⟩), ?_⟩
                  have hs : 0 < δ + η := by linarith
                  have ha : 0 ≤ δ / (δ + η) := by positivity
                  have hb : 0 ≤ η / (δ + η) := by positivity
                  have hab : δ / (δ + η) + η / (δ + η) = 1 := by field_simp
                  have h1 : fs ≤ f ((δ / (δ + η)) • y + (η / (δ + η)) • ybar) := by
                    apply hfs
                    intro c hc
                    have := (hconc c hc).2 (Set.mem_univ y) (Set.mem_univ ybar) ha hb hab
                    simp only [smul_eq_mul] at this
                    refine le_trans ?_ this
                    have e1 : δ / (δ + η) * (-η) + η / (δ + η) * δ = 0 := by field_simp; ring
                    have e2 := mul_le_mul_of_nonneg_left (show -η ≤ ev y c by have := hmin' c hc; linarith) ha
                    have e3 := mul_le_mul_of_nonneg_left (hδK c hc) hb
                    linarith
                  have h2 := hf.2 (Set.mem_univ y) (Set.mem_univ ybar) ha hb hab
                  simp only [smul_eq_mul] at h2
                  have h3 : fs * (δ + η) ≤ δ * f y + η * f ybar := by
                    have := mul_le_mul_of_nonneg_right (h1.trans h2) hs.le
                    have e : (δ / (δ + η) * f y + η / (δ + η) * f ybar) * (δ + η) = δ * f y + η * f ybar := by
                      field_simp
                    linarith
                  rw [map_smul, smul_eq_mul]
                  have h4 : fs * δ ≤ δ * (f y + Λ * η) := by
                    have : δ * (f y + Λ * η) = δ * f y + (Λ * δ) * η := by ring
                    rw [this, hΛδ]; nlinarith
                  have h5 : fs ≤ f y + Λ * η := by
                    have : δ * fs ≤ δ * (f y + Λ * η) := by linarith
                    exact le_of_mul_le_mul_left this hδ
                  have : ev y c0 = -η := by linarith
                  rw [this]; linarith
              -- finite minimax
              have hfin : ∀ Y : Finset (Fin ℓ → ℝ), ∃ p ∈ convexHull ℝ T, ∀ y ∈ Y, fs ≤ f y - ev y p := by
                intro Y
                by_contra hcon
                push_neg at hcon
                let A : (ι → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.pi fun y => ev y.1
                have hA : Continuous A := LinearMap.continuous_of_finiteDimensional _
                have hBconv : Convex ℝ {u : Y → ℝ | ∀ y, u y ≤ f y.1 - fs} := by
                  intro u hu v hv a b ha hb hab y
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  have e1 := mul_le_mul_of_nonneg_left (hu y) ha
                  have e2 := mul_le_mul_of_nonneg_left (hv y) hb
                  have e3 : a * (f y.1 - fs) + b * (f y.1 - fs) = f y.1 - fs := by rw [← add_mul, hab, one_mul]
                  linarith
                have hBcl : IsClosed {u : Y → ℝ | ∀ y, u y ≤ f y.1 - fs} := by
                  rw [Set.setOf_forall]
                  exact isClosed_iInter fun y => isClosed_le (by fun_prop) continuous_const
                have hdisj : Disjoint (A '' convexHull ℝ T) {u : Y → ℝ | ∀ y, u y ≤ f y.1 - fs} := by
                  rw [Set.disjoint_left]
                  rintro _ ⟨p, hp, rfl⟩ hu
                  obtain ⟨y, hy, hlt⟩ := hcon p hp
                  have : ev y p ≤ f y - fs := hu ⟨y, hy⟩
                  linarith
                obtain ⟨g, a, b, hga, hab, hgb⟩ := geometric_hahn_banach_compact_closed
                  ((convex_convexHull ℝ T).linear_image A) (hD.image hA) hBconv hBcl hdisj
                obtain ⟨u0, hu0⟩ : ∃ u0 : Y → ℝ, u0 = fun y => f y.1 - fs := ⟨_, rfl⟩
                have hgu : ∀ u : Y → ℝ, g u = ∑ y, u y * g (Pi.single y 1) := by
                  intro u
                  conv_lhs => rw [pi_eq_sum_univ' u]
                  simp
                have hgu0 : b < g u0 := hgb u0 (by intro y; rw [hu0])
                have hneg : ∀ y : Y, g (Pi.single y 1) ≤ 0 := by
                  intro y
                  by_contra hpos
                  push_neg at hpos
                  have hmem := hgb (u0 - ((g u0 - b) / g (Pi.single y 1)) • Pi.single y (1:ℝ)) (by
                    intro z
                    have h1 : 0 ≤ (g u0 - b) / g (Pi.single y 1) := div_nonneg (by linarith) hpos.le
                    have h2 : (0:ℝ) ≤ (Pi.single y (1:ℝ) : Y → ℝ) z := by
                      by_cases h : z = y
                      · subst h; simp
                      · simp [Pi.single_eq_of_ne h]
                    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0]
                    have := mul_nonneg h1 h2
                    rw [hu0] at this
                    linarith)
                  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hmem
                  linarith
                obtain ⟨w, hw⟩ : ∃ w : Y → ℝ, w = fun y => -g (Pi.single y 1) := ⟨_, rfl⟩
                have hw0 : ∀ y, 0 ≤ w y := fun y => by rw [hw]; have := hneg y; simpa using this
                have hgw : ∀ u : Y → ℝ, g u = -∑ y, w y * u y := by
                  intro u
                  rw [hgu u, ← Finset.sum_neg_distrib, hw]
                  exact Finset.sum_congr rfl fun y _ => by ring
                have hlt : ∀ p ∈ convexHull ℝ T, ∑ y : Y, w y * (f y.1 - fs) < ∑ y : Y, w y * ev y.1 p := by
                  intro p hp
                  have h1 := hga (A p) ⟨p, hp, rfl⟩
                  rw [hgw] at h1
                  rw [hgw, hu0] at hgu0
                  have h2 : ∑ y : Y, w y * (A p) y = ∑ y : Y, w y * ev y.1 p := rfl
                  rw [h2] at h1
                  linarith
                have hWp : 0 < ∑ y, w y := by
                  rcases (Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => hw0 y).lt_or_eq with h | h
                  · exact h
                  · exfalso
                    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y (_ : y ∈ Finset.univ) => hw0 y).1 h.symm
                    have := hlt 0 h0D
                    rw [Finset.sum_eq_zero fun y hy => by rw [hz y hy, zero_mul],
                      Finset.sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]] at this
                    exact lt_irrefl _ this
                obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ y, w y := ⟨_, rfl⟩
                rw [← hW] at hWp
                have hv0 : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ w y / W := fun y _ => div_nonneg (hw0 y) hWp.le
                have hv1 : ∑ y, w y / W = 1 := by rw [← Finset.sum_div, ← hW, div_self hWp.ne']
                obtain ⟨p, hp, hpy⟩ := hpen (∑ y : Y, (w y / W) • y.1)
                have e1 := hf.map_sum_le hv0 hv1 (p := fun y : Y => y.1) (fun _ _ => Set.mem_univ _)
                have e2 := (hDc p hp).le_map_sum hv0 hv1 (p := fun y : Y => y.1) (fun _ _ => Set.mem_univ _)
                simp only [smul_eq_mul] at e1 e2
                have e3 : fs + ∑ y : Y, w y / W * ev y.1 p ≤ ∑ y : Y, w y / W * f y.1 := by linarith
                have e4 := mul_le_mul_of_nonneg_left e3 hWp.le
                rw [mul_add, Finset.mul_sum, Finset.mul_sum] at e4
                have c1 : ∀ c : Y → ℝ, ∑ y : Y, W * (w y / W * c y) = ∑ y : Y, w y * c y := fun c =>
                  Finset.sum_congr rfl fun y _ => by field_simp
                rw [c1, c1] at e4
                have e5 := hlt p hp
                simp only [mul_sub, Finset.sum_sub_distrib] at e5
                rw [← Finset.sum_mul, ← hW] at e5
                linarith
              -- FIP
              obtain ⟨p, hp, hpY⟩ := hD.inter_iInter_nonempty (fun y : Fin ℓ → ℝ => {p | fs ≤ f y - ev y p})
                (fun y => isClosed_le continuous_const (continuous_const.sub (hcont y)))
                (fun Y => by
                  obtain ⟨p, hp, h⟩ := hfin Y
                  exact ⟨p, hp, by simpa using h⟩)
              exact ⟨p, hp, fun y => by simpa using (Set.mem_iInter.1 hpY y)⟩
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
            have moments_mm : ∀ {n m q : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (hG : G.IsSymm) (k : ℕ) (x : Fin n → ℝ) (hx : x ∈ Xset G) (v : Fin m → ℝ), (fun α => eval x (monomial α (1:ℝ)) • Matrix.vecMulVec v v : MatSeq (Fin n) (Fin m)) ∈ MM k G := by
              intro n m q G hG k x hx v
              classical
              have hx' : (G.map (eval x)).PosSemidef := hx
              have hmon : ∀ α β : Fin n →₀ ℕ, eval x (monomial (α + β) (1:ℝ)) =
                  eval x (monomial α (1:ℝ)) * eval x (monomial β (1:ℝ)) := by
                intro α β
                rw [← map_mul, monomial_mul, one_mul]
              have hGe : ∀ a b, eval x (G a b) =
                  ∑ γ ∈ suppMat G, eval x (monomial γ (1:ℝ)) * coeff γ (G a b) := by
                intro a b
                conv_lhs => rw [MvPolynomial.as_sum (G a b), map_sum]
                rw [← Finset.sum_subset (s₁ := (G a b).support) (s₂ := suppMat G)]
                · refine Finset.sum_congr rfl fun γ _ => ?_
                  rw [eval_monomial, eval_monomial]; ring
                · intro γ hγ
                  exact Finset.mem_biUnion (t := fun p : Fin q × Fin q => (G p.1 p.2).support).2 ⟨(a, b), Finset.mem_univ _, hγ⟩
                · intro γ _ hγ
                  rw [notMem_support_iff.1 hγ, mul_zero]
              refine ⟨?_, ?_, ?_⟩
              · intro α _
                ext i j
                simp [Matrix.vecMulVec_apply, mul_comm]
              · have : momentMat k (fun α => eval x (monomial α (1:ℝ)) • Matrix.vecMulVec v v : MatSeq (Fin n) (Fin m)) =
                    Matrix.vecMulVec (fun p => eval x (monomial p.1.1 (1:ℝ)) * v p.2)
                      (star (fun p => eval x (monomial p.1.1 (1:ℝ)) * v p.2)) := by
                  ext p p'
                  simp only [momentMat, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hmon,
                    smul_eq_mul, Pi.star_apply, star_trivial]
                  ring
                rw [this]
                exact Matrix.posSemidef_vecMulVec_self_star _
              · obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin q) ((monos (σ := Fin n) (k - dG G)) × (Fin m × Fin q)) ℝ,
                    B = fun c p => eval x (monomial p.1.1 (1:ℝ)) * v p.2.1 * (if c = p.2.2 then 1 else 0) :=
                  ⟨_, rfl⟩
                have : locMat (k - dG G) G (fun α => eval x (monomial α (1:ℝ)) • Matrix.vecMulVec v v : MatSeq (Fin n) (Fin m)) =
                    Bᴴ * G.map (eval x) * B := by
                  ext p p'
                  have r : (Bᴴ * G.map (eval x) * B) p p' =
                      eval x (monomial p.1.1 (1:ℝ)) * v p.2.1 * (eval x (G p.2.2 p'.2.2)) *
                        (eval x (monomial p'.1.1 (1:ℝ)) * v p'.2.1) := by
                    rw [Matrix.mul_apply]
                    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply]
                    rw [Finset.sum_eq_single p'.2.2, Finset.sum_eq_single p.2.2] <;> simp +contextual [hB]
                  rw [r, hGe]
                  simp only [locMat, Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hmon,
                    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun γ _ => by ring
                rw [this]
                exact hx'.conjTranspose_mul_mul_same B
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
            have qthetaMem : ∀ {ℓ s d : ℕ} (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (h : MvPolynomial (Fin ℓ) ℝ) (hh : IsSOSPoly h) (hd : h.totalDegree ≤ 2 * d) (hθ : ∀ j, (θ j).totalDegree ≤ 2 * d) (lam : Fin s → ℝ) (hl : ∀ j, 0 ≤ lam j), h + ∑ j, C (lam j) * θ j ∈ QTheta d θ := by
              intro ℓ s d θ h hh hd hθ lam hl
              obtain ⟨t, g, hg⟩ := hh
              have key : pairM (Matrix.diagonal (fun p : Fin 1 × Fin s => C (lam p.2))) (Matrix.diagonal θ) = (Matrix.of fun _ _ => ∑ j, C (lam j) * θ j : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin ℓ) ℝ)) := by
                ext1 i j
                have hi : i = 0 := Subsingleton.elim _ _
                have hj : j = 0 := Subsingleton.elim _ _
                subst hi; subst hj
                simp [pairM, trBlocks, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.kroneckerMap_apply]
              refine ⟨Matrix.of fun _ _ => h, Matrix.diagonal (fun p => C (lam p.2)), ⟨t, Matrix.of fun i _ => g i, ?_⟩, ?_, ?_, ?_, ?_⟩
              · ext1 i j
                simp [Matrix.mul_apply, hg, sq]
              · refine ⟨s, Matrix.of fun i p => if i = p.2 then C (Real.sqrt (lam i)) else 0, ?_⟩
                ext1 p p'
                obtain ⟨a, i⟩ := p
                obtain ⟨b, j⟩ := p'
                have ha : a = 0 := Subsingleton.elim _ _
                have hb : b = 0 := Subsingleton.elim _ _
                subst ha; subst hb
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.diagonal_apply, Prod.mk.injEq, true_and, mul_ite, mul_zero]
                by_cases hij : i = j
                · subst hij
                  simp [← C_mul, Real.mul_self_sqrt (hl _)]
                · have hji : ¬ j = i := fun h => hij h.symm
                  simp [hij, hji]
              · simp [degMat, hd]
              · rw [key]
                simp only [degMat, Matrix.of_apply]
                refine Finset.sup_le fun _ _ => ?_
                refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
                exact (totalDegree_mul _ _).trans (by simpa using hθ j)
              · rw [key]; rfl
            have HsSq : ∀ {ℓ s d : ℕ} (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (v : (Fin ℓ →₀ ℕ) → ℝ) (hv : v ∈ MTheta d θ) (r : MvPolynomial (Fin ℓ) ℝ) (hr : r.totalDegree ≤ d), 0 ≤ Hs v (r ^ 2) := by
              intro ℓ s d θ v hv r hr
              obtain ⟨L, hL, hL2⟩ := HsL v
              obtain ⟨-, hM, -⟩ := hv
              have := hM.dotProduct_mulVec_nonneg (fun p => coeff p.1.1 r)
              have hmem : ∀ α : Fin ℓ →₀ ℕ, α ∈ monos (σ := Fin ℓ) d ↔ α.degree ≤ d := by
                intro α
                simp only [monos, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
                intro h i
                simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                exact (Finsupp.le_degree i α).trans h
              have hr' : r = ∑ α : monos (σ := Fin ℓ) d, monomial α.1 (coeff α.1 r) := by
                conv_lhs => rw [MvPolynomial.as_sum r]
                rw [Finset.sum_coe_sort (monos (σ := Fin ℓ) d) (fun α => monomial α (coeff α r))]
                apply Finset.sum_subset
                · intro α hα
                  rw [hmem]
                  refine le_trans ?_ hr
                  exact MvPolynomial.le_totalDegree hα
                · intro α _ hα
                  simp [MvPolynomial.notMem_support_iff.mp hα]
              rw [← hL, hr', sq, Finset.sum_mul_sum, map_sum]
              simp only [map_sum, monomial_mul, hL2]
              refine le_of_le_of_eq this ?_
              simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, momentMat, scalarSeq, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, star_trivial]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have HsTheta : ∀ {ℓ s d : ℕ} (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (v : (Fin ℓ →₀ ℕ) → ℝ) (hv : v ∈ MTheta d θ) (j : Fin s), 0 ≤ Hs v (θ j) := by
              intro ℓ s d θ v hv j
              obtain ⟨-, -, hM⟩ := hv
              have h0 : (0 : Fin ℓ →₀ ℕ) ∈ monos (σ := Fin ℓ) (d - dG (Matrix.diagonal θ)) := by
                simp [monos]
              have := hM.diag_nonneg (i := (⟨0, h0⟩, (0, j)))
              refine le_of_le_of_eq this ?_
              simp only [locMat, Matrix.of_apply, scalarSeq, Matrix.diagonal_apply_eq, zero_add, Hs]
              symm
              simp only [mul_comm]
              apply Finset.sum_subset
              · intro x hx
                simp only [suppMat, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨(j,j), by simpa using hx⟩
              · intro x _ hx
                rw [MvPolynomial.notMem_support_iff.mp hx, mul_zero]
            have jensen : ∀ {ℓ s d : ℕ} (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (v : (Fin ℓ →₀ ℕ) → ℝ) (hv : v ∈ MTheta d θ) (h1 : Hs v 1 = 1) (h : MvPolynomial (Fin ℓ) ℝ) (hh : IsSOSConvex h) (hd : (h.totalDegree + 1) / 2 ≤ d), eval (sE v) h ≤ Hs v h := by
              intro ℓ s d θ v hv h1 h hh hd
              obtain ⟨L, hL, hL2⟩ := HsL v
              obtain ⟨g, N, r, hr⟩ := sosA h hh (sE v)
              have hv0 : v 0 = 1 := by
                rw [← hL, show (1 : MvPolynomial (Fin ℓ) ℝ) = monomial 0 1 from rfl, hL2] at h1
                simpa using h1
              have hLC : ∀ a, L (C a) = a := by
                intro a
                rw [show (C a : MvPolynomial (Fin ℓ) ℝ) = monomial 0 a from rfl, hL2, hv0, mul_one]
              have hLX : ∀ i, L (X i) = sE v i := by
                intro i
                rw [show (X i : MvPolynomial (Fin ℓ) ℝ) = monomial (Finsupp.single i 1) 1 from rfl, hL2, one_mul, sE]
              have hLCm : ∀ a p, L (C a * p) = a * L p := by
                intro a p
                rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
              have hdeg : (∑ j, r j ^ 2).totalDegree ≤ max h.totalDegree 1 := by
                rw [← hr]
                refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
                · refine (totalDegree_sub _ _).trans (max_le (le_max_left _ _) ?_)
                  simp
                · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
                  refine (totalDegree_mul _ _).trans ?_
                  rw [totalDegree_C, zero_add]
                  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
                  · simp
                  · simp
              have hnn : 0 ≤ L (∑ j, r j ^ 2) := by
                rw [map_sum]
                refine Finset.sum_nonneg fun j _ => ?_
                rw [hL]
                refine HsSq θ v hv _ ?_
                have := sosDeg r j
                rcases le_total h.totalDegree 1 with h' | h'
                · rw [max_eq_right h'] at hdeg
                  omega
                · rw [max_eq_left h'] at hdeg
                  omega
              rw [← hr, map_sub, map_sub, map_sum, hLC] at hnn
              have : ∑ i, L (C (g i) * (X i - C (sE v i))) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                rw [hLCm, map_sub, hLC, hLX, sub_self, mul_zero]
              rw [this, hL] at hnn
              linarith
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
            have mmCone : ∀ {n m q : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (k : ℕ) (S T : MatSeq (Fin n) (Fin m)) (hS : S ∈ MM k G) (hT : T ∈ MM k G) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), a • S + b • T ∈ MM k G := by
              intro n m q G k S T hS hT a b ha hb
              obtain ⟨s1, s2, s3⟩ := hS
              obtain ⟨t1, t2, t3⟩ := hT
              refine ⟨fun α hα => ?_, ?_, ?_⟩
              · exact ((s1 α hα).smul a).add ((t1 α hα).smul b)
              · convert (s2.smul ha).add (t2.smul hb) using 1
                ext p p'
                simp [momentMat]
              · convert (s3.smul ha).add (t3.smul hb) using 1
                ext p p'
                simp only [locMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
            have mmZero : ∀ {n m q : ℕ} (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (k : ℕ), (0 : MatSeq (Fin n) (Fin m)) ∈ MM k G := by
              intro n m q G k
              refine ⟨fun α hα => by simp [Matrix.IsSymm], ?_, ?_⟩
              · convert Matrix.PosSemidef.zero using 1
                ext p p'
                simp [momentMat]
              · convert Matrix.PosSemidef.zero using 1
                ext p p'
                simp [locMat]
            have lower : ∀ {ℓ n m q s : ℕ} (f : MvPolynomial (Fin ℓ) ℝ) (θ : Fin s → MvPolynomial (Fin ℓ) ℝ) (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ℓ ⊕ Fin n) ℝ)) (G : Matrix (Fin q) (Fin q) (MvPolynomial (Fin n) ℝ)) (hP : P.IsSymm) (hG : G.IsSymm) (ys : Fin ℓ → ℝ) (hmin : IsGlobalMin f θ P G ys) (k : ℕ) (hA1 : Assumption1 f θ P G) (hA3 : Assumption3 θ P G), ∃ S : MatSeq (Fin n) (Fin m), S ∈ MM k G ∧ f - C (eval ys f) - rieszP S P ∈ QTheta ((ky f θ P + 1) / 2) θ := by
              intro ℓ n m q s f θ P G hP hG ys hmin k hA1 hA3
              obtain ⟨Cvx, hCvx⟩ : ∃ Cvx : MvPolynomial (Fin ℓ) ℝ → Prop, ∀ h, Cvx h ↔ ∀ y0 : Fin ℓ → ℝ, ∃ g : Fin ℓ → ℝ, IsSOSPoly (h - C (eval y0 h) - ∑ i, C (g i) * (X i - C (y0 i))) := ⟨_, fun _ => Iff.rfl⟩
              obtain ⟨hf, hθ, hPc, hX⟩ := hA1
              obtain ⟨yb, hyb, hyθ, hyP⟩ := hA3
              have cvxS : ∀ h, IsSOSConvex h → Cvx h := fun h hh => (hCvx h).2 (sosA h hh)
              have sosAdd : ∀ p q : MvPolynomial (Fin ℓ) ℝ, IsSOSPoly p → IsSOSPoly q → IsSOSPoly (p + q) := by
                rintro p q ⟨a, u, hu⟩ ⟨b, w, hw⟩
                refine ⟨a + b, Fin.append u w, ?_⟩
                rw [Fin.sum_univ_add, hu, hw]
                simp
              have sosMul : ∀ (c : ℝ) (p : MvPolynomial (Fin ℓ) ℝ), 0 ≤ c → IsSOSPoly p → IsSOSPoly (C c * p) := by
                rintro c p hc ⟨a, u, hu⟩
                refine ⟨a, fun i => C (Real.sqrt c) * u i, ?_⟩
                rw [hu, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [mul_pow, ← C_pow, Real.sq_sqrt hc]
              have cvxAdd : ∀ (a b : ℝ) p q, 0 ≤ a → 0 ≤ b → Cvx p → Cvx q → Cvx (C a * p + C b * q) := by
                intro a b p q ha hb hp hq
                rw [hCvx] at *
                intro y0
                obtain ⟨g, hg⟩ := hp y0
                obtain ⟨g', hg'⟩ := hq y0
                refine ⟨fun i => a * g i + b * g' i, ?_⟩
                convert sosAdd _ _ (sosMul a _ ha hg) (sosMul b _ hb hg') using 1
                have : ∑ i, C (a * g i + b * g' i) * (X i - C (y0 i)) = C a * ∑ i, C (g i) * (X i - C (y0 i)) + C b * ∑ i, C (g' i) * (X i - C (y0 i)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [C_add, C_mul, C_mul]; ring
                rw [this]
                simp only [map_add, map_mul, eval_C]
                ring
              have cvxC : ∀ c : ℝ, Cvx (C c) := by
                intro c
                rw [hCvx]
                intro y0
                exact ⟨0, 0, Fin.elim0, by simp⟩
              have cvxFun : ∀ h, Cvx h → ConvexOn ℝ Set.univ (fun y => eval y h) := by
                intro h hh
                rw [hCvx] at hh
                refine ⟨convex_univ, fun y1 _ y2 _ a b ha hb hab => ?_⟩
                obtain ⟨g, N, r, hr⟩ := hh (a • y1 + b • y2)
                have key : ∀ y, eval (a • y1 + b • y2) h + ∑ i, g i * (y i - (a • y1 + b • y2) i) ≤ eval y h := by
                  intro y
                  have := congrArg (eval y) hr
                  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, map_pow] at this
                  have h2 : 0 ≤ ∑ i, (eval y (r i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                  linarith
                have k1 := mul_le_mul_of_nonneg_left (key y1) ha
                have k2 := mul_le_mul_of_nonneg_left (key y2) hb
                have hz : a * ∑ i, g i * (y1 i - (a • y1 + b • y2) i) + b * ∑ i, g i * (y2 i - (a • y1 + b • y2) i) = 0 := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_eq_zero fun i _ => ?_
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  have : b = 1 - a := by linarith
                  subst this
                  ring
                simp only [smul_eq_mul]
                have : eval (a • y1 + b • y2) h = a * eval (a • y1 + b • y2) h + b * eval (a • y1 + b • y2) h := by
                  rw [← add_mul, hab, one_mul]
                rw [this]
                rw [mul_add] at k1 k2
                linarith
              obtain ⟨LP, hLP⟩ := rieszPL (ℓ := ℓ) (n := n) (m := m) P
              set B : Finset (Fin ℓ →₀ ℕ) := suppMat (Py P) ∪ Finset.univ.biUnion (fun j => (θ j).support) with hB
              obtain ⟨poly, hpoly⟩ : ∃ poly : ({β // β ∈ B} → ℝ) →ₗ[ℝ] MvPolynomial (Fin ℓ) ℝ, ∀ c, poly c = ∑ β, monomial β.1 (c β) :=
                ⟨∑ β, (monomial β.1) ∘ₗ LinearMap.proj β, fun c => by simp⟩
              have polyVec : ∀ p : MvPolynomial (Fin ℓ) ℝ, p.support ⊆ B → poly (fun β => coeff β.1 p) = p := by
                intro p hp
                rw [hpoly, Finset.sum_coe_sort B (fun β => monomial β (coeff β p))]
                conv_rhs => rw [MvPolynomial.as_sum p]
                symm
                apply Finset.sum_subset hp
                intro x _ hx
                simp [MvPolynomial.notMem_support_iff.mp hx]
              have cR : ∀ (S : MatSeq (Fin n) (Fin m)) β, coeff β (rieszP S P) = if β ∈ suppMat (Py P) then riesz S (Pbeta P β) else 0 := by
                intro S β
                simp only [rieszP, coeff_sum, coeff_monomial]
                rw [Finset.sum_ite_eq']
              have sR : ∀ (S : MatSeq (Fin n) (Fin m)), (rieszP S P).support ⊆ B := by
                intro S β hβ
                rw [MvPolynomial.mem_support_iff, cR] at hβ
                apply Finset.mem_union_left
                by_contra h
                simp [h] at hβ
              have sθ : ∀ j, (θ j).support ⊆ B := by
                intro j
                apply subset_trans _ Finset.subset_union_right
                exact Finset.subset_biUnion_of_mem (fun j => (θ j).support) (Finset.mem_univ j)
              set at' : (Fin n → ℝ) → (Fin m → ℝ) → MatSeq (Fin n) (Fin m) := fun x v => fun α => eval x (monomial α (1:ℝ)) • Matrix.vecMulVec v v with hat'
              have evR : ∀ x v y, eval y (rieszP (at' x v) P) = v ⬝ᵥ (evalP P y x) *ᵥ v := by
                intro x v y
                rw [hat', rieszPAtom, trVec]
              set Sph : Set (Fin m → ℝ) := {v | v ⬝ᵥ v = 1} with hSph
              have hSphC : IsCompact Sph := by
                apply Metric.isCompact_of_isClosed_isBounded
                · apply isClosed_eq
                  · simp only [dotProduct]; fun_prop
                  · fun_prop
                · apply (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset
                  intro v hv
                  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
                  intro i
                  have h1 : v i * v i ≤ 1 := by
                    rw [← (show v ⬝ᵥ v = 1 from hv)]
                    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
                  rw [Real.norm_eq_abs]
                  apply abs_le_of_sq_le_sq _ zero_le_one
                  nlinarith
              set K : Set ({β // β ∈ B} → ℝ) := ((fun z : (Fin n → ℝ) × (Fin m → ℝ) => fun β : {β // β ∈ B} => coeff β.1 (rieszP (at' z.1 z.2) P)) '' (Xset G ×ˢ Sph)) ∪ Set.range (fun j => fun β : {β // β ∈ B} => coeff β.1 (θ j)) with hK
              have hKc : IsCompact K := by
                apply IsCompact.union
                · apply (hX.prod hSphC).image
                  apply continuous_pi
                  intro β
                  simp only [cR, hat', rieszAtom, trVec]
                  split_ifs
                  · simp only [dotProduct, mulVec, Matrix.map_apply]
                    refine continuous_finsetSum _ fun i _ => ?_
                    refine Continuous.mul (by fun_prop) ?_
                    refine continuous_finsetSum _ fun j _ => ?_
                    refine Continuous.mul ?_ (by fun_prop)
                    exact (MvPolynomial.continuous_eval _).comp continuous_fst
                  · exact continuous_const
                · exact (Set.finite_range _).isCompact
              set ev : (Fin ℓ → ℝ) → ({β // β ∈ B} → ℝ) →ₗ[ℝ] ℝ := fun y => (aeval y : MvPolynomial (Fin ℓ) ℝ →ₐ[ℝ] ℝ).toLinearMap ∘ₗ poly with hev
              have evE : ∀ y c, ev y c = eval y (poly c) := by
                intro y c
                simp [hev, aeval_eq_eval]
              -- description of K
              have hKdesc : ∀ c ∈ K, (∃ x ∈ Xset G, ∃ v ∈ Sph, poly c = rieszP (at' x v) P) ∨ ∃ j, poly c = θ j := by
                rintro c (⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ | ⟨j, rfl⟩)
                · exact Or.inl ⟨x, hx, v, hv, polyVec _ (sR _)⟩
                · exact Or.inr ⟨j, polyVec _ (sθ j)⟩
              have hKcvx : ∀ c ∈ K, Cvx (-poly c) := by
                intro c hc
                rcases hKdesc c hc with ⟨x, hx, v, hv, h⟩ | ⟨j, h⟩
                · rw [h]
                  apply cvxS
                  have := hPc x hx v
                  rw [quadRiesz] at this
                  exact this
                · rw [h]
                  exact cvxS _ (hθ j)
              have hfeas : ∀ y, (∀ c ∈ K, 0 ≤ ev y c) → y ∈ Feasible θ P G := by
                intro y hy
                refine ⟨fun j => ?_, fun x hx => ?_⟩
                · have := hy _ (Or.inr ⟨j, rfl⟩)
                  rwa [evE, polyVec _ (sθ j)] at this
                · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                  · ext i j
                    simp only [Matrix.conjTranspose_apply, evalP, Matrix.map_apply, star_trivial]
                    rw [← hP.apply i j]
                  · intro v
                    rw [star_trivial]
                    by_cases hv : v = 0
                    · simp [hv]
                    · have hvv : 0 < v ⬝ᵥ v := by
                        have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
                        rcases h0.lt_or_eq with h | h
                        · exact h
                        · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv
                      have hr := Real.sqrt_pos.2 hvv
                      have hrr := Real.mul_self_sqrt hvv.le
                      set r := Real.sqrt (v ⬝ᵥ v)
                      have hu : (r⁻¹ • v) ∈ Sph := by
                        show (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1
                        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hrr]
                        field_simp
                      have := hy _ (Or.inl ⟨(x, r⁻¹ • v), ⟨hx, hu⟩, rfl⟩)
                      rw [evE, polyVec _ (sR _), evR] at this
                      simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
                      have hi : 0 < r⁻¹ := inv_pos.2 hr
                      rw [mul_nonneg_iff_of_pos_left hi, mul_nonneg_iff_of_pos_left hi] at this
                      exact this
              have hbar : ∀ c ∈ K, 0 < ev yb c := by
                intro c hc
                rw [evE]
                rcases hKdesc c hc with ⟨x, hx, v, hv, h⟩ | ⟨j, h⟩
                · rw [h, evR]
                  have hv0 : v ≠ 0 := by
                    rintro rfl
                    simp [hSph] at hv
                  simpa using (hyP x hx).dotProduct_mulVec_pos hv0
                · rw [h]; exact hyθ j
              have hKfeas : ∀ c ∈ K, ∀ y ∈ Feasible θ P G, 0 ≤ eval y (poly c) := by
                intro c hc y hy
                rcases hKdesc c hc with ⟨x, hx, v, hv, h⟩ | ⟨j, h⟩
                · rw [h, evR]
                  simpa using (hy.2 x hx).dotProduct_mulVec_nonneg v
                · rw [h]; exact hy.1 j
              obtain ⟨Λ, hΛ, p, hp, hpy⟩ := kkt_abs K hKc ev (fun y => eval y f) (cvxFun f (cvxS f hf)) (by
                  intro c hc
                  have := (cvxFun _ (hKcvx c hc)).neg
                  have e : (fun y => ev y c) = -fun y => eval y (-poly c) := by
                    funext y
                    simp [evE]
                  rw [e]
                  exact this) yb hbar (eval ys f) (fun y hy => hmin.2 y (hfeas y hy))
              have hgood : convexHull ℝ (insert (0 : {β // β ∈ B} → ℝ) ((fun c => Λ • c) '' K)) ⊆ {c | (∃ S : MatSeq (Fin n) (Fin m), S ∈ MM k G ∧ ∃ lam : Fin s → ℝ, (∀ j, 0 ≤ lam j) ∧ poly c = rieszP S P + ∑ j, C (lam j) * θ j) ∧ Cvx (-poly c) ∧ ∀ y ∈ Feasible θ P G, 0 ≤ eval y (poly c)} := by
                apply convexHull_min
                · rintro c (rfl | ⟨c, hc, rfl⟩)
                  · refine ⟨⟨0, mmZero G k, 0, fun _ => le_rfl, ?_⟩, ?_, ?_⟩
                    · rw [← hLP]; simp
                    · simpa using cvxC 0
                    · simp
                  · refine ⟨?_, ?_, ?_⟩
                    · rcases hKdesc c hc with ⟨x, hx, v, hv, h⟩ | ⟨j, h⟩
                      · refine ⟨Λ • at' x v, ?_, 0, fun _ => le_rfl, ?_⟩
                        · have := mmCone G k _ _ (moments_mm G hG k x hx v) (mmZero G k) Λ 0 hΛ le_rfl
                          simpa using this
                        · simp only [map_smul, h, ← hLP]
                          simp
                      · refine ⟨0, mmZero G k, Pi.single j Λ, ?_, ?_⟩
                        · intro i
                          by_cases hij : i = j
                          · subst hij; simpa using hΛ
                          · simp [hij]
                        · simp only [map_smul, h, ← hLP, map_zero, zero_add]
                          rw [Finset.sum_eq_single j]
                          · simp [smul_eq_C_mul]
                          · intro b _ hb; simp [hb]
                          · simp
                    · have := cvxAdd Λ 0 _ _ hΛ le_rfl (hKcvx c hc) (cvxC 0)
                      simpa [smul_eq_C_mul] using this
                    · intro y hy
                      simp only [map_smul, smul_eval]
                      exact mul_nonneg hΛ (hKfeas c hc y hy)
                · rintro c ⟨⟨S, hS, lam, hlam, e1⟩, c1, p1⟩ d ⟨⟨T, hT, lam', hlam', e2⟩, c2, p2⟩ a b ha hb hab
                  refine ⟨⟨a • S + b • T, mmCone G k _ _ hS hT a b ha hb, fun j => a * lam j + b * lam' j, fun j => add_nonneg (mul_nonneg ha (hlam j)) (mul_nonneg hb (hlam' j)), ?_⟩, ?_, ?_⟩
                  · rw [map_add, map_smul, map_smul, e1, e2, ← hLP, ← hLP, ← hLP, map_add, map_smul, map_smul]
                    have : ∑ j, C (a * lam j + b * lam' j) * θ j = a • ∑ j, C (lam j) * θ j + b • ∑ j, C (lam' j) * θ j := by
                      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [C_add, C_mul, C_mul, smul_eq_C_mul, smul_eq_C_mul]; ring
                    rw [this, smul_add, smul_add]
                    abel
                  · have := cvxAdd a b _ _ ha hb c1 c2
                    convert this using 1
                    simp only [map_add, map_smul, smul_eq_C_mul]
                    ring
                  · intro y hy
                    simp only [map_add, map_smul, smul_eval]
                    exact add_nonneg (mul_nonneg ha (p1 y hy)) (mul_nonneg hb (p2 y hy))
              obtain ⟨⟨S, hS, lam, hlam, e1⟩, c1, p1⟩ := hgood hp
              refine ⟨S, hS, ?_⟩
              have hsos : IsSOSPoly (f - C (eval ys f) - poly p) := by
                have hnn : ∀ y, 0 ≤ eval y (f - C (eval ys f) - poly p) := by
                  intro y
                  have := hpy y
                  rw [evE] at this
                  simp only [map_sub, eval_C]
                  linarith
                apply sosZero _ ys _ hnn
                · have h1 := hnn ys
                  have h2 := p1 ys hmin.1
                  simp only [map_sub, eval_C] at h1 ⊢
                  linarith
                · have h3 := cvxAdd 1 1 _ _ zero_le_one zero_le_one (cvxAdd 1 1 _ _ zero_le_one zero_le_one (cvxS f hf) (cvxC (-eval ys f))) c1
                  have h4 := (hCvx _).1 h3 ys
                  convert h4 using 3
                  all_goals simp [sub_eq_add_neg]
              have hdθ : ∀ j, (θ j).totalDegree ≤ ky f θ P := fun j => le_trans (Finset.le_sup (f := fun j => (θ j).totalDegree) (Finset.mem_univ j)) (le_trans (le_max_left _ _) (le_max_right _ _))
              have hd : (f - C (eval ys f) - poly p).totalDegree ≤ ky f θ P := by
                rw [e1]
                refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
                · refine (totalDegree_sub _ _).trans (max_le (le_max_left _ _) ?_)
                  simp
                · refine (totalDegree_add _ _).trans (max_le (rieszDeg f θ P S).1 ?_)
                  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
                  refine (totalDegree_mul _ _).trans ?_
                  rw [totalDegree_C, zero_add]
                  exact hdθ j
              have hfin := qthetaMem (d := (ky f θ P + 1) / 2) θ _ hsos (by omega) (fun j => (hdθ j).trans (by omega)) lam hlam
              convert hfin using 1
              rw [e1]
              ring
            obtain ⟨ys, hys⟩ := hmin
            obtain ⟨ht1, htk, hrank⟩ := hFEC
            have hfs : fstar f θ P G = eval ys f := by
              apply IsLeast.csInf_eq
              exact ⟨⟨ys, hys.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hys.2 y hy⟩
            have hdt : dG G ≤ t := by
              have : degMat G ≤ kx P G := le_max_right _ _
              unfold dG
              omega
            obtain ⟨hS1, hS2, hS3⟩ := hS
            obtain ⟨μ0, hμ0⟩ := flat G hG k t S hS1 hdG hdt htk hrank
            have trnn : ∀ y ∈ Feasible θ P G, ∀ x ∈ Xset G, ∀ W : Matrix (Fin m) (Fin m) ℝ, W.PosSemidef → 0 ≤ trace (evalP P y x * W) := by
              intro y hy x hx W hW
              obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin m) (Fin m) ℝ, W = Rᴴ * R := by
                open scoped MatrixOrder in
                exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
              rw [hR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
              exact ((hy.2 x hx).mul_mul_conjTranspose_same R).trace_nonneg
            have hle : ρ ≤ eval ys f := by
              have h1 := qthetaNonneg θ _ hS2 ys hys.1.1
              simp only [map_sub, eval_C] at h1
              rw [rieszRep P G t ht1 S μ0 hμ0] at h1
              have h2 : 0 ≤ ∑ i, trace (evalP P ys (μ0.pts i) * μ0.W i) := Finset.sum_nonneg fun i _ => trnn ys hys.1 _ (μ0.mem i) _ (μ0.psd i)
              linarith
            have hge : Assumption1 f θ P G → Assumption3 θ P G → eval ys f ≤ ρ := by
              intro hA1 hA3
              obtain ⟨S', hS', hQ⟩ := lower f θ P G hP hG ys hys k hA1 hA3
              have : ((eval ys f : ℝ) : EReal) ≤ fprimal f θ P G k := le_sSup ⟨eval ys f, S', hS', hQ, rfl⟩
              rw [hS3] at this
              exact EReal.coe_le_coe_iff.1 this
            refine ⟨⟨μ0, hμ0⟩, ⟨?_, ?_⟩, ?_⟩
            · rw [hS3, hfs]; exact EReal.coe_le_coe_iff.2 hle
            · intro hA1 hA3
              rw [hS3, hfs, le_antisymm hle (hge hA1 hA3)]
            · intro hA1 hA3 hpd
              have hρ : ρ = eval ys f := le_antisymm hle (hge hA1 hA3)
              have hfd : fdual f θ P G k = (Hs sv f : EReal) := by
                apply IsLeast.csInf_eq
                refine ⟨⟨sv, hs.1, rfl⟩, ?_⟩
                rintro _ ⟨v, hv, rfl⟩
                exact EReal.coe_le_coe_iff.2 (hs.2 v hv)
              have hHs : Hs sv f = eval ys f := by
                rw [hfd, hS3, hρ] at hpd
                exact (EReal.coe_eq_coe_iff.1 hpd).symm
              obtain ⟨⟨hv1, hv2, hv3⟩, -⟩ := hs
              obtain ⟨hf, hθ, hPc, hX⟩ := hA1
              have hdθ : ∀ j, (θ j).totalDegree ≤ ky f θ P := fun j => le_trans (Finset.le_sup (f := fun j => (θ j).totalDegree) (Finset.mem_univ j)) (le_trans (le_max_left _ _) (le_max_right _ _))
              have hdf : f.totalDegree ≤ ky f θ P := le_max_left _ _
              have hneg : ∀ p, Hs sv (-p) = - Hs sv p := by
                obtain ⟨L, hL, -⟩ := HsL sv
                intro p
                rw [← hL, ← hL, map_neg]
              have hfeas : sE sv ∈ Feasible θ P G := by
                refine ⟨fun j => ?_, fun x hx => ?_⟩
                · have h1 := jensen θ sv hv1 hv2 (-θ j) (hθ j) (by rw [totalDegree_neg]; have := hdθ j; omega)
                  rw [hneg, map_neg] at h1
                  have h2 := HsTheta θ sv hv1 j
                  linarith
                · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
                  · ext i j
                    simp only [Matrix.conjTranspose_apply, evalP, Matrix.map_apply, star_trivial]
                    rw [← hP.apply i j]
                  · intro v
                    rw [star_trivial]
                    have h0 := hPc x hx v
                    rw [quadRiesz] at h0
                    have h1 := jensen θ sv hv1 hv2 _ h0 (by rw [totalDegree_neg]; have := (rieszDeg f θ P (fun α => eval x (monomial α (1:ℝ)) • vecMulVec v v)).1; omega)
                    rw [hneg, map_neg, HsRiesz, rieszPAtom, trVec, trVec] at h1
                    have h2 := qm_psd G _ hv3 x hx v
                    linarith
              have hfle : eval (sE sv) f ≤ eval ys f := by
                rw [← hHs]
                exact jensen θ sv hv1 hv2 f hf (by omega)
              have hglob : IsGlobalMin f θ P G (sE sv) := ⟨hfeas, fun y hy => hfle.trans (hys.2 y hy)⟩
              refine ⟨by rw [hS3, hfs, hρ], by rw [hfd, hfs, hHs], hglob, ?_⟩
              intro μ hμ i mi v hv l
              have h1 := qthetaNonneg θ _ hS2 (sE sv) hfeas.1
              simp only [map_sub, eval_C] at h1
              rw [rieszRep P G t ht1 S μ hμ] at h1
              have hnn : ∀ i ∈ Finset.univ, 0 ≤ trace (evalP P (sE sv) (μ.pts i) * μ.W i) := fun i _ => trnn _ hfeas _ (μ.mem i) _ (μ.psd i)
              have h2 : ∑ i, trace (evalP P (sE sv) (μ.pts i) * μ.W i) = 0 := le_antisymm (by linarith) (Finset.sum_nonneg hnn)
              have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h2 i (Finset.mem_univ i)
              have hv' : μ.W i = ∑ l, Matrix.vecMulVec (v l) (v l) := hv
              rw [hv', Finset.mul_sum, Matrix.trace_sum] at h3
              simp only [trVec] at h3
              have hpsd := hfeas.2 _ (μ.mem i)
              have hnn' : ∀ l ∈ Finset.univ, 0 ≤ v l ⬝ᵥ evalP P (sE sv) (μ.pts i) *ᵥ v l := fun l _ => by simpa using hpsd.dotProduct_mulVec_nonneg (v l)
              have h4 := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 h3 l (Finset.mem_univ l)
              exact (hpsd.dotProduct_mulVec_zero_iff (v l)).1 (by simpa using h4)
