-- Prove2me | solution 1 for IllCondRegMem.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:38:49.774417+00:00
-- url     : https://prove2.me/submissions/04dae7ed-b527-449a-aaf1-918564004c21

import Mathlib
import Definitions.hex_a7.hex_b8.Def_IllCondRegMem_projMat

open MeasureTheory

open IllCondRegMem

namespace P2M_604d289d

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection onto the span of a finite orthonormal family. -/
lemma starProjection_span_orthonormal {ι : Type*} [Fintype ι] {f : ι → E}
    (hf : Orthonormal ℝ f) (y : E) :
    (Submodule.span ℝ (Set.range f)).starProjection y = ∑ t, inner ℝ (f t) y • f t := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [inner_sub_left, hf.inner_left_fintype, real_inner_comm]
      simp
    | zero => simp
    | add x z _ _ hx hz => rw [inner_add_right, hx, hz, add_zero]
    | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]

end P2M_604d289d

open P2M_604d289d in
theorem solution (d q : ℕ) (hd : d = 2 * q) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (G : Submodule ℝ (Vec d))
    (hG : Module.finrank ℝ G ≤ q) (SG : Vec d →L[ℝ] Vec d)
    (hsym : (SG : Vec d →ₗ[ℝ] Vec d).IsSymmetric)
    (hSG : G.starProjection ∘L SG ∘L G.starProjection = SG)
    (hlow : ∀ x, ρ * inner ℝ x (G.starProjection x) ≤ inner ℝ x (SG x))
    (hup : ∀ x, inner ℝ x (SG x) ≤ inner ℝ x (G.starProjection x)) :
    ∃ F₁ : Submodule ℝ (Vec d), Module.finrank ℝ F₁ = q ∧
      G.starProjection ∘L (F₁.starProjection + ρ • F₁ᗮ.starProjection) ∘L G.starProjection
        = SG := by
  classical
  set k := Module.finrank ℝ G with hk
  -- `SG` maps into `G`
  have hSGx : ∀ x, SG x = G.starProjection (SG (G.starProjection x)) := fun x => by
    conv_lhs => rw [← hSG]
    rfl
  have hSGmem : ∀ x, SG x ∈ G := fun x => by
    rw [hSGx]; exact G.starProjection_apply_mem _
  -- the restriction of `SG` to `G`
  let S' : G →ₗ[ℝ] G := (SG : Vec d →ₗ[ℝ] Vec d).restrict (fun x _ => hSGmem x)
  have hS'apply : ∀ x : G, (S' x : Vec d) = SG x := fun x => rfl
  have hS'sym : S'.IsSymmetric := by
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hS'apply, hS'apply]
    exact hsym x y
  let b := hS'sym.eigenvectorBasis hk.symm
  let lam := hS'sym.eigenvalues hk.symm
  have hb : ∀ i, SG (b i : Vec d) = lam i • (b i : Vec d) := by
    intro i
    have h := hS'sym.apply_eigenvectorBasis hk.symm i
    rw [← hS'apply, h]
    simp [lam, b]
  have hb_on : Orthonormal ℝ (fun i => (b i : Vec d)) :=
    b.orthonormal.comp_linearIsometry G.subtypeₗᵢ
  have hnorm : ∀ i, inner ℝ (b i : Vec d) (b i : Vec d) = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hb_on.1 i, one_pow]
  have hPb : ∀ i, G.starProjection (b i : Vec d) = b i := fun i =>
    G.starProjection_mem_subspace_eq_self (b i)
  have hlam_eq : ∀ i, inner ℝ (b i : Vec d) (SG (b i)) = lam i := by
    intro i; rw [hb, inner_smul_right, hnorm, mul_one]
  have hlo : ∀ i, ρ ≤ lam i := by
    intro i
    have h := hlow (b i)
    rwa [hPb, hnorm, mul_one, hlam_eq] at h
  have hhi : ∀ i, lam i ≤ 1 := by
    intro i
    have h := hup (b i)
    rwa [hPb, hnorm, hlam_eq] at h
  -- an orthonormal family in `Gᗮ`
  have hfin : k + Module.finrank ℝ Gᗮ = d := by
    rw [hk, Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hle : k + (q - k) ≤ Module.finrank ℝ Gᗮ := by omega
  let ob := stdOrthonormalBasis ℝ Gᗮ
  let e : Fin k ⊕ Fin (q - k) → Fin (Module.finrank ℝ Gᗮ) :=
    fun t => Fin.castLE hle (finSumFinEquiv t)
  have he : Function.Injective e := (Fin.castLE_injective hle).comp finSumFinEquiv.injective
  let c : Fin k ⊕ Fin (q - k) → Vec d := fun t => (ob (e t) : Vec d)
  have hc_on : Orthonormal ℝ c :=
    (ob.orthonormal.comp e he).comp_linearIsometry Gᗮ.subtypeₗᵢ
  have hcG : ∀ t, c t ∈ Gᗮ := fun t => (ob (e t)).2
  have hbc : ∀ i t, inner ℝ (b i : Vec d) (c t) = 0 := fun i t =>
    Submodule.inner_right_of_mem_orthogonal (b i).2 (hcG t)
  have hcb : ∀ t i, inner ℝ (c t) (b i : Vec d) = 0 := fun t i => by
    rw [real_inner_comm]; exact hbc i t
  have hPc : ∀ t, G.starProjection (c t) = 0 := fun t =>
    (Submodule.starProjection_apply_eq_zero_iff G).2 (hcG t)
  -- the angles
  let cs : Fin k → ℝ := fun i => Real.sqrt ((lam i - ρ) / (1 - ρ))
  let sn : Fin k → ℝ := fun i => Real.sqrt ((1 - lam i) / (1 - ρ))
  have h1ρ : 0 < 1 - ρ := by linarith
  have hcs2 : ∀ i, cs i * cs i = (lam i - ρ) / (1 - ρ) := fun i =>
    Real.mul_self_sqrt (div_nonneg (by linarith [hlo i]) h1ρ.le)
  have hsn2 : ∀ i, sn i * sn i = (1 - lam i) / (1 - ρ) := fun i =>
    Real.mul_self_sqrt (div_nonneg (by linarith [hhi i]) h1ρ.le)
  have hcssn : ∀ i, cs i * cs i + sn i * sn i = 1 := by
    intro i
    rw [hcs2, hsn2, ← add_div]
    field_simp
    ring
  -- the orthonormal family spanning `F₁`
  let f : Fin k ⊕ Fin (q - k) → Vec d :=
    Sum.elim (fun i => cs i • (b i : Vec d) + sn i • c (Sum.inl i)) (fun j => c (Sum.inr j))
  have hf_on : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    have hb' := (orthonormal_iff_ite.1 hb_on)
    have hc' := (orthonormal_iff_ite.1 hc_on)
    rintro (i | j) (i' | j')
    · simp only [f, Sum.elim_inl, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hb', hc', hbc, hcb, Sum.inl.injEq, conj_trivial]
      by_cases h : i = i'
      · subst h; simp only [if_true]; linarith [hcssn i]
      · simp [h]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, inner_add_left, inner_smul_left, hc', hcb,
        conj_trivial, reduceCtorEq, if_false]
      simp [hbc, hcb]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, inner_add_right, inner_smul_right, hc', hbc,
        reduceCtorEq, if_false]
      simp [hbc, hcb]
    · simp only [f, Sum.elim_inr, hc', Sum.inr.injEq]
  refine ⟨Submodule.span ℝ (Set.range f), ?_, ?_⟩
  · rw [finrank_span_eq_card hf_on.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    omega
  · ext1 x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, Submodule.starProjection_orthogonal_val]
    set y := G.starProjection x with hy
    have hyG : y ∈ G := G.starProjection_apply_mem x
    have hPy : G.starProjection y = y := Submodule.starProjection_eq_self_iff.2 hyG
    have hcy : ∀ t, inner ℝ (c t) y = 0 := fun t =>
      Submodule.inner_left_of_mem_orthogonal hyG (hcG t)
    -- expansion of `y` in the eigenbasis
    have hyexp : y = ∑ i, inner ℝ (b i : Vec d) y • (b i : Vec d) := by
      have h := b.sum_repr' ⟨y, hyG⟩
      have h2 := congrArg (fun z : G => (z : Vec d)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner,
        Submodule.coe_mk] at h2
      exact h2.symm
    have hSy : SG y = ∑ i, (lam i * inner ℝ (b i : Vec d) y) • (b i : Vec d) := by
      conv_lhs => rw [hyexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb, smul_smul, mul_comm]
    have hRHS : SG x = SG y := by
      rw [hSGx x, ← hy, Submodule.starProjection_eq_self_iff.2 (hSGmem y)]
    rw [hRHS, hSy, starProjection_span_orthonormal hf_on y]
    -- compute the left-hand side
    have hQ : G.starProjection (∑ t, inner ℝ (f t) y • f t) =
        ∑ i, (cs i * cs i * inner ℝ (b i : Vec d) y) • (b i : Vec d) := by
      rw [map_sum, Fintype.sum_sum_type]
      simp only [f, Sum.elim_inl, Sum.elim_inr, map_smul, map_add, hPb, hPc, smul_zero,
        add_zero, inner_add_left, inner_smul_left, hcy, conj_trivial, mul_zero, zero_smul,
        map_zero, Finset.sum_const_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      ring_nf
    have hy' : ρ • y = ∑ i, (ρ * inner ℝ (b i : Vec d) y) • (b i : Vec d) := by
      conv_lhs => rw [hyexp]
      rw [Finset.smul_sum]
      simp only [smul_smul]
    rw [map_add, map_smul, map_sub, hPy, hQ, smul_sub, hy', Finset.smul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← sub_smul, ← add_smul]
    congr 1
    rw [hcs2]
    field_simp
    ring
