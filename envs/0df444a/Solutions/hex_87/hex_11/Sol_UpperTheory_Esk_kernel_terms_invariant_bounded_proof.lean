-- Prove2me | solution 1 for UpperTheory.Esk.kernel_terms_invariant_bounded_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:41:15.56316+00:00
-- url     : https://prove2.me/submissions/b2538f35-d8e4-4995-b806-c6a096e87683

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
import Theorems.hex_bb.hex_99.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kt_conj
import Theorems.hex_96.hex_3b.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_norm_kt
import Theorems.hex_66.hex_d0.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_cont_qJ
import Theorems.hex_f6.hex_cb.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kk_mk
import Theorems.hex_7e.hex_c9.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_smul_eq
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO
import Theorems.hex_b8.hex_98.Thm_UpperTheory_Esk_Dat_mk_smulX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk
namespace KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
end KernelTermsInvariantLemmas
end UpperTheory.Esk
private theorem UpperTheory.Esk.kk_conj_smul_eq {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
    (D : UpperTheory.Esk.Dat F I Gf) (hB : UpperTheory.Esk.B1b) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a)
    (δ γ : UpperTheory.Esk.PG F) (y : D.Y) :
    D.kk k a (δ * γ * δ⁻¹) (δ • y) = D.kk k a γ y := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨x, rfl⟩ : ∃ x : Gf, ((x : Gf ⧸ D.H) : D.Om) = y1 := QuotientGroup.mk_surjective y1
  have e1 : (d : UpperTheory.Esk.PG F) * (g : UpperTheory.Esk.PG F) * (d : UpperTheory.Esk.PG F)⁻¹ =
      ((d * g * d⁻¹ : GL (Fin 2) F) : UpperTheory.Esk.PG F) := by
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have e2 : (d : UpperTheory.Esk.PG F) • ((((x : Gf ⧸ D.H) : D.Om), y2) : D.Y) =
      ((((D.j d * x : Gf) : Gf ⧸ D.H) : D.Om), D.act d y2) :=
    Prod.ext (D.mk_smulO d x) (D.mk_smulX d y2)
  rw [e1, e2]
  calc _ = D.kt k a (d * g * d⁻¹) (D.act d y2) (D.j d * x) := UpperTheory.Esk.KernelTermsInvariantLemmas.kk_mk D hB k a hH _ _ _
    _ = D.kt k a g y2 x := UpperTheory.Esk.KernelTermsInvariantLemmas.kt_conj D hB k a d g y2 x
    _ = D.kk k a (g : UpperTheory.Esk.PG F) (((x : Gf ⧸ D.H) : D.Om), y2) := (UpperTheory.Esk.KernelTermsInvariantLemmas.kk_mk D hB k a hH _ _ _).symm
private theorem UpperTheory.Esk.measurable_kk {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
    (D : UpperTheory.Esk.Dat F I Gf) (hA : UpperTheory.Esk.B1a) (hB : UpperTheory.Esk.B1b) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a)
    (γ : UpperTheory.Esk.PG F) : Measurable (D.kk k a γ) := by
  have : Countable D.Om := hH.ax.cO
  have : MeasurableSingletonClass D.Om := ⟨fun _ => trivial⟩
  have hm : ∀ ω : D.Om, Measurable fun z : D.Xs => D.kk k a γ (ω, z) := by
    intro ω
    have hc := (UpperTheory.Esk.KernelTermsInvariantLemmas.cont_qJ D hA hB k γ.out).measurable
    show Measurable fun z : D.Xs => D.Te a γ.out (D.rep ω) * (UpperTheory.Esk.qq k z (D.act γ.out z) * D.J k γ.out z)
    exact measurable_const.mul hc
  have h1 : Measurable (fun p : D.Xs × D.Om => D.kk k a γ (p.2, p.1)) :=
    measurable_from_prod_countable_left hm
  have h3 : D.kk k a γ = (fun p : D.Xs × D.Om => D.kk k a γ (p.2, p.1)) ∘ Prod.swap := by
    funext p
    rfl
  rw [h3]
  exact h1.comp measurable_swap
private theorem UpperTheory.Esk.exists_norm_kk_le_mul_kap {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
    (D : UpperTheory.Esk.Dat F I Gf) (hB : UpperTheory.Esk.B1b) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a) :
    ∃ C : ℝ, ∀ (γ : UpperTheory.Esk.PG F) (y : D.Y), ‖D.kk k a γ y‖ ≤ C * UpperTheory.Esk.Kap k y.2 (γ • y.2 : D.Xs) := by
  refine ⟨Fintype.card ι * ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi), fun γ y => ?_⟩
  have e : (γ • y.2 : D.Xs) = D.act γ.out y.2 := by
    have h2 := D.mk_smulX γ.out y.2
    rwa [QuotientGroup.out_eq'] at h2
  rw [e]
  exact UpperTheory.Esk.KernelTermsInvariantLemmas.norm_kt D hH.ax hB k (fun v => le_trans (by norm_num) (hH.four v)) a γ.out y.2 (D.rep y.1)
private theorem UpperTheory.Esk.exists_smul_eq_rep_mul_of_te_ne_zero {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
    (D : UpperTheory.Esk.Dat F I Gf) (a : ι → Gf) (γ : UpperTheory.Esk.PG F) (y : D.Om)
    (hT : D.Te a γ.out (D.rep y) ≠ 0) : ∃ i, γ • y = ((D.rep y * a i : Gf) : Gf ⧸ D.H) := by
  unfold UpperTheory.Esk.Dat.Te at hT
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  have hm : (D.rep y)⁻¹ * (D.j γ.out)⁻¹ * D.rep y * a i ∈ D.H := by
    by_contra hn
    apply hi
    simp [UpperTheory.Esk.Dat.ee, hn]
  refine ⟨i, ?_⟩
  rw [UpperTheory.Esk.KernelTermsInvariantLemmas.smul_eq D γ y]
  apply QuotientGroup.eq.2
  have e : (D.j γ.out * D.rep y)⁻¹ * (D.rep y * a i) = (D.rep y)⁻¹ * (D.j γ.out)⁻¹ * D.rep y * a i := by
    group
  rw [e]
  exact hm
private theorem UpperTheory.Esk.trace_ne_zero_and_sq_ne_four_det_of_smul {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
    (D : UpperTheory.Esk.Dat F I Gf) (k : I → ℕ) (a : ι → Gf) (hH : D.Hyp k a) (γ : UpperTheory.Esk.PG F) (y : D.Om) (i : ι)
    (hγ : γ • y = ((D.rep y * a i : Gf) : Gf ⧸ D.H)) :
    γ.out.val.trace ≠ 0 ∧ γ.out.val.trace ^ 2 ≠ 4 * γ.out.val.det := by
  rw [UpperTheory.Esk.KernelTermsInvariantLemmas.smul_eq D γ y] at hγ
  have hm := QuotientGroup.eq.1 hγ
  apply hH.reg γ.out (D.rep y) i
  have e : (a i)⁻¹ * ((D.rep y)⁻¹ * D.j γ.out * D.rep y) = ((D.j γ.out * D.rep y)⁻¹ * (D.rep y * a i))⁻¹ := by
    group
  rw [e]
  exact D.H.inv_mem hm
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory.Esk UpperTheory.Esk.KernelTermsInvariantLemmas
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1a → UpperTheory.Esk.B1b → UpperTheory.Esk.KernelTermsInvariantBounded := by
  intro hA hB
  unfold KernelTermsInvariantBounded AllH
  intro F I Gf ι _ _ _ _ D k a hH
  exact ⟨fun γ z x => kk_mk D hB k a hH γ x z, fun δ γ y => kk_conj_smul_eq D hB k a hH δ γ y,
    fun γ => measurable_kk D hA hB k a hH γ, exists_norm_kk_le_mul_kap D hB k a hH,
    fun γ y hT => exists_smul_eq_rep_mul_of_te_ne_zero D a γ y hT, fun γ y i hγ => trace_ne_zero_and_sq_ne_four_det_of_smul D k a hH γ y i hγ⟩
end UpperTheory.Esk
