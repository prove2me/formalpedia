-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.rank_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:47.28953+00:00
-- url     : https://prove2.me/submissions/715913bd-3776-4026-9dad-007c774f5030

import Definitions.hex_c9.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitC
import Definitions.hex_2a.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitR
import Theorems.hex_9e.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_rk_act_apply
import Theorems.hex_e0.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_I2_rk_act_sum
import Theorems.hex_7a.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_I2_rk_act_natCast
import Theorems.hex_e7.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_I2_rkFam_span_stable
import Theorems.hex_b6.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_I2_rkQP_apply
import Theorems.hex_92.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_I2_rk_li_real
import Theorems.hex_cd.hex_75.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_act_mul__84e45c71f726
import Theorems.hex_1f.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_im_eq
import Theorems.hex_6b.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_im_span_iso
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] (X : PT E) (I : Submodule ℤ (Vsp X.dim)) (hle : I ≤ X.L)
    (hst : ∀ (α : 𝓞 E) x, x ∈ I → act α x ∈ I) (hiso : ∀ x ∈ I, ∀ y ∈ I, (Hf x y).im = 0) :
    ∃ ρ, (∀ τ, ρ ≤ X.dim τ) ∧ Module.finrank ℝ (IR I) = 2 * PT.f E * ρ := by
  classical
  let J := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  have hJ : Fintype.card J = Module.finrank ℚ E := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  have hdeg : Module.finrank ℚ E = 2 * PT.f E := by
    have := IsTotallyComplex.finrank (K := E)
    unfold PT.f; omega
  have hJpos : 0 < Fintype.card J := by rw [hJ]; exact Module.finrank_pos
  have hfam_mem : ∀ {ρ : ℕ} (e : Fin ρ → Vsp X.dim), (∀ k, e k ∈ I) → ∀ p, rkFam e p ∈ I :=
    fun e he p => hst _ _ (he p.2)
  let P : ℕ → Prop := fun ρ =>
    ∃ e : Fin ρ → Vsp X.dim, (∀ k, e k ∈ I) ∧ LinearIndependent ℤ (rkFam e)
  have hbound : ∀ ρ, P ρ → Fintype.card J * ρ ≤ Module.finrank ℝ (Vsp X.dim) := by
    rintro ρ ⟨e, he, hli⟩
    have h := (rk_li_real X (rkFam e) (fun p => hle (hfam_mem e he p)) hli).fintype_card_le_finrank
    simpa [Fintype.card_prod] using h
  have hP0 : P 0 := ⟨Fin.elim0, fun k => k.elim0, linearIndependent_empty_type⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Nat.findGreatest P (Module.finrank ℝ (Vsp X.dim)) := ⟨_, rfl⟩
  have hPρ : P ρ := hρ ▸ Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hnot : ¬ P (ρ + 1) := by
    by_cases h : ρ + 1 ≤ Module.finrank ℝ (Vsp X.dim)
    · rw [hρ] at h ⊢
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
    · intro hP
      have h1 := hbound _ hP
      have h2 : ρ + 1 ≤ Fintype.card J * (ρ + 1) := Nat.le_mul_of_pos_left _ hJpos
      omega
  obtain ⟨e, he, hli⟩ := hPρ

  have key : ∀ x ∈ I, x ∈ Submodule.span ℝ (Set.range (rkFam e)) := by
    intro x hx
    let e' : Fin (ρ + 1) → Vsp X.dim := Fin.cons x e
    have he' : ∀ k, e' k ∈ I := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa [e'] using hx
      · simpa [e'] using he k
    have hdep : ¬ LinearIndependent ℤ (rkFam e') := fun h => hnot ⟨e', he', h⟩
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    have hsplit : ∑ p, g p • rkFam e' p = ∑ j, g (j, 0) • act (RingOfIntegers.basis E j) x +
        ∑ p : J × Fin ρ, g (p.1, p.2.succ) • rkFam e p := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_succ]
      rw [Finset.sum_add_distrib]
      simp only [rkFam, e', Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hsplit] at hg
    by_cases hβ : ∀ j, g (j, 0) = 0
    · have h0 : ∑ p : J × Fin ρ, g (p.1, p.2.succ) • rkFam e p = 0 := by
        simpa [hβ] using hg
      have h1 := Fintype.linearIndependent_iff.1 hli _ h0
      obtain ⟨j, k⟩ := i0
      exfalso
      apply hi0
      induction k using Fin.cases with
      | zero => exact hβ j
      | succ k => exact h1 (j, k)
    · simp only [not_forall] at hβ
      obtain ⟨j0, hj0⟩ := hβ
      obtain ⟨β, hβdef⟩ : ∃ β : 𝓞 E, β = ∑ j, g (j, 0) • RingOfIntegers.basis E j := ⟨_, rfl⟩
      have hβ0 : β ≠ 0 := fun h => hj0 (Fintype.linearIndependent_iff.1
        (RingOfIntegers.basis E).linearIndependent _ (hβdef ▸ h) j0)
      have hact : act β x = -∑ p : J × Fin ρ, g (p.1, p.2.succ) • rkFam e p := by
        rw [hβdef, rk_act_sum]; exact eq_neg_of_add_eq_zero_left hg
      have hβS : act β x ∈ Submodule.span ℤ (Set.range (rkFam e)) := by
        rw [hact]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun p _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
      obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {β}))
      have hN : Ideal.absNorm (Ideal.span {β}) ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hβ0
      have hNx : ((Ideal.absNorm (Ideal.span {β}) : ℤ) • x) ∈
          Submodule.span ℤ (Set.range (rkFam e)) := by
        have := rkFam_span_stable e γ _ hβS
        rwa [← act_mul', hγ, rk_act_natCast] at this
      have h2 : (((Ideal.absNorm (Ideal.span {β}) : ℤ) : ℝ) • x) ∈
          Submodule.span ℝ (Set.range (rkFam e)) := by
        rw [Int.cast_smul_eq_zsmul]
        exact Submodule.span_le_restrictScalars ℤ ℝ _ hNx
      have h3 := (Submodule.span ℝ (Set.range (rkFam e))).smul_mem
        (((Ideal.absNorm (Ideal.span {β}) : ℤ) : ℝ))⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN), one_smul] at h3
  have hIR : IR I = Submodule.span ℝ (Set.range (rkFam e)) := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun x hx => key x hx
    · exact Submodule.span_le.2
        (by rintro _ ⟨p, rfl⟩; exact Submodule.subset_span (hfam_mem e he p))
  have hR := rk_li_real X (rkFam e) (fun p => hle (hfam_mem e he p)) hli
  have hcard : Fintype.card (J × Fin ρ) = 2 * PT.f E * ρ := by
    rw [Fintype.card_prod, Fintype.card_fin, hJ, hdeg]

  have hC : LinearIndependent ℂ (rkFam e) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hmem : ∀ q, rkFam e q ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) :=
      fun q => Submodule.subset_span (hfam_mem e he q)
    obtain ⟨A, hAdef⟩ : ∃ A : Vsp X.dim, A = ∑ q, (g q).re • rkFam e q := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B : Vsp X.dim, B = ∑ q, (g q).im • rkFam e q := ⟨_, rfl⟩
    have hA : A ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) :=
      hAdef ▸ Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hmem q)
    have hB : B ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) :=
      hBdef ▸ Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hmem q)
    have hAB : A + Complex.I • B = 0 := by
      rw [hAdef, hBdef, ← hg, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
      congr 1
      rw [mul_comm]
      exact Complex.re_add_im _
    have hA' : A = -(Complex.I • B) := eq_neg_of_add_eq_zero_left hAB
    have him := Hf_im_span_iso (I : Set (Vsp X.dim)) (fun v hv w hw => hiso v hv w hw) B hB A hA
    rw [Hf_im_eq, hA', smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      real_inner_self_eq_norm_sq] at him
    have hB0 : B = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 him)
    have hA0 : A = 0 := by rw [hA', hB0, smul_zero, neg_zero]
    have hre := Fintype.linearIndependent_iff.1 hR _ (hAdef ▸ hA0) p
    have him' := Fintype.linearIndependent_iff.1 hR _ (hBdef ▸ hB0) p
    exact Complex.ext hre him'

  let W : (E →+* ℂ) × Fin ρ → Vsp X.dim := fun q => rkQ q.1 (rkP q.1 (e q.2))
  have hfamW : ∀ p : J × Fin ρ,
      rkFam e p = ∑ σ : E →+* ℂ, σ (RingOfIntegers.basis E p.1 : E) • W (σ, p.2) := by
    intro p
    ext i
    simp [W, rkFam, rk_act_apply, rkQP_apply, mul_ite, Finset.sum_ite_eq]
  have hspan : Submodule.span ℂ (Set.range (rkFam e)) ≤ Submodule.span ℂ (Set.range W) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    rw [hfamW p]
    exact Submodule.sum_mem _ fun σ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(σ, p.2), rfl⟩)
  have hEmb : Fintype.card (E →+* ℂ) = Module.finrank ℚ E := NumberField.Embeddings.card E ℂ
  have hW : LinearIndependent ℂ W := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    apply le_antisymm
    · calc Fintype.card ((E →+* ℂ) × Fin ρ) = Fintype.card (J × Fin ρ) := by
            simp only [Fintype.card_prod, hEmb, hJ]
        _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (rkFam e))) :=
            (finrank_span_eq_card hC).symm
        _ ≤ (Set.range W).finrank ℂ := Submodule.finrank_mono hspan
    · exact finrank_range_le_card W
  refine ⟨ρ, fun τ => ?_, by rw [hIR, finrank_span_eq_card hR, hcard]⟩
  have hWτ : LinearIndependent ℂ (fun k => W (τ, k)) :=
    hW.comp _ (fun a b h => by simpa using h)
  have hPτ : LinearIndependent ℂ (fun k => rkP τ (e k)) := by
    have h1 : (fun k => W (τ, k)) = rkQ τ ∘ fun k => rkP τ (e k) := rfl
    rw [h1] at hWτ
    exact hWτ.of_comp
  simpa using hPτ.fintype_card_le_finrank
end ReciprocityTheory.ChartRestriction.G.I2
