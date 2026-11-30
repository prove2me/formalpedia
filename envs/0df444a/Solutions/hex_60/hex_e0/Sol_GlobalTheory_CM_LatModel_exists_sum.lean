-- Prove2me | solution 1 for GlobalTheory.CM.LatModel.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:53:34.151582+00:00
-- url     : https://prove2.me/submissions/11c58a01-152e-46a8-9eee-6adad85b4f6a

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_CM_LatModel_exists_datum
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_CM_CyclotomicTwentyEight_exists_datum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_1e.hex_58.Thm_GlobalTheory_PeriodDatum_exists_datum
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LatModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.LatModel
theorem _root_.solution (D₁ D₂ : Datum H) {g₁ g₂ : ℕ} {t₁ : Fin g₁ → (E →+* ℂ)} {t₂ : Fin g₂ → (E →+* ℂ)}
    {P₁ : D₁.La →+ (Fin g₁ → ℂ)} {P₂ : D₂.La →+ (Fin g₂ → ℂ)} (h₁ : IsPeriod D₁ t₁ P₁) (h₂ : IsPeriod D₂ t₂ P₂)
    (y₁ : IsTypeFn H D₁.p D₁.q t₁) (y₂ : IsTypeFn H D₂.p D₂.q t₂) :
    ∃ (D : Datum H) (e : D.La ≃ₗ[𝓞 E] D₁.La × D₂.La) (P : D.La →+ (Fin (g₁ + g₂) → ℂ)),
      D.p = D₁.p + D₂.p ∧ D.q = D₁.q + D₂.q ∧ (∀ x y, D.EF x y = D₁.EF (e x).1 (e y).1 + D₂.EF (e x).2 (e y).2) ∧
      IsTypeFn H D.p D.q (Fin.append t₁ t₂) ∧ IsPeriod D (Fin.append t₁ t₂) P ∧
      ∀ x, P x = Fin.append (P₁ (e x).1) (P₂ (e x).2) := by
  obtain ⟨l₁, i₁, d₁, s₁, M₁, m₁, p₁, e₁⟩ := h₁
  obtain ⟨l₂, i₂, d₂, s₂, M₂, m₂, p₂, e₂⟩ := h₂
  let EF : LinearMap.BilinForm ℤ (D₁.La × D₂.La) :=
    D₁.EF.compl₁₂ (LinearMap.fst ℤ _ _) (LinearMap.fst ℤ _ _) + D₂.EF.compl₁₂ (LinearMap.snd ℤ _ _) (LinearMap.snd ℤ _ _)
  have hEF : ∀ x y, EF x y = D₁.EF x.1 y.1 + D₂.EF x.2 y.2 := fun _ _ => rfl
  let Q : D₁.La × D₂.La →+ (Fin (g₁ + g₂) → ℂ) := AddMonoidHom.mk' (fun x => Fin.append (P₁ x.1) (P₂ x.2))
    fun x y => funext fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hQ : ∀ x, Q x = Fin.append (P₁ x.1) (P₂ x.2) := fun _ => rfl
  let M : Matrix (Fin (g₁ + g₂)) (Fin (g₁ + g₂)) ℂ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₁ 0 0 M₂)
  have hM : ∀ z w, hermForm M z w = hermForm M₁ (fun i => z (Fin.castAdd _ i)) (fun i => w (Fin.castAdd _ i)) +
      hermForm M₂ (fun i => z (Fin.natAdd _ i)) (fun i => w (Fin.natAdd _ i)) := fun z w => by
    simp [hermForm, M, dotProduct, Matrix.mulVec, Fin.sum_univ_add]
  have card : ∀ τ, Nat.card {i // Fin.append t₁ t₂ i = τ} = Nat.card {i // t₁ i = τ} + Nat.card {i // t₂ i = τ} :=
    fun τ => by
      rw [← Nat.card_sum]
      exact Nat.card_congr ((finSumFinEquiv.subtypeEquiv (p := fun s => Sum.elim t₁ t₂ s = τ) (by
        rintro (i | i) <;> simp)).symm.trans Equiv.subtypeSum)
  have hty : IsTypeFn H (D₁.p + D₂.p) (D₁.q + D₂.q) (Fin.append t₁ t₂) := fun τ =>
    ⟨fun h => by rw [card, (y₁ τ).1 h, (y₂ τ).1 h], fun h => by rw [card, (y₁ τ).2 h, (y₂ τ).2 h]⟩
  have hl : ∀ (a : 𝓞 E) x i, Q (a • x) i = Fin.append t₁ t₂ i (a : E) * Q x i := fun a x i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hQ, l₁, l₂]
  have hi : Function.Injective Q := fun x y h => Prod.ext
    (i₁ (funext fun i => by simpa [hQ] using congrFun h (Fin.castAdd _ i)))
    (i₂ (funext fun i => by simpa [hQ] using congrFun h (Fin.natAdd _ i)))
  have hd : DiscreteTopology Q.range := by
    have c₁ : ∀ z : Q.range, (fun i => z.1 (Fin.castAdd g₂ i)) ∈ P₁.range := by
      rintro ⟨_, x, rfl⟩; exact ⟨x.1, by simp [hQ]⟩
    have c₂ : ∀ z : Q.range, (fun i => z.1 (Fin.natAdd g₁ i)) ∈ P₂.range := by
      rintro ⟨_, x, rfl⟩; exact ⟨x.2, by simp [hQ]⟩
    have k : ∀ j, Continuous fun z : Q.range => z.1 j := fun j => (continuous_apply j).comp continuous_subtype_val
    refine DiscreteTopology.of_continuous_injective (β := P₁.range × P₂.range)
      (((continuous_pi fun i => k _).subtype_mk c₁).prodMk ((continuous_pi fun i => k _).subtype_mk c₂)) ?_
    intro z w h
    have a := congrArg (fun u => u.1.1) h
    have b := congrArg (fun u => u.2.1) h
    exact Subtype.ext (funext fun i => Fin.addCases (fun i => congrFun a i) (fun i => congrFun b i) i)
  have hs : Submodule.span ℝ (Set.range Q) = ⊤ := by
    have A : ∀ z : Fin g₁ → ℂ, Fin.append z (0 : Fin g₂ → ℂ) ∈ Submodule.span ℝ (Set.range Q) := fun z => by
      have hz : z ∈ Submodule.span ℝ (Set.range P₁) := s₁ ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨(a, 0), by simp [hQ]⟩
      | zero => convert Submodule.zero_mem _; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      | add x y _ _ hx hy =>
        convert Submodule.add_mem _ hx hy; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      | smul r x _ hx =>
        convert Submodule.smul_mem _ r hx; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    have B : ∀ z : Fin g₂ → ℂ, Fin.append (0 : Fin g₁ → ℂ) z ∈ Submodule.span ℝ (Set.range Q) := fun z => by
      have hz : z ∈ Submodule.span ℝ (Set.range P₂) := s₂ ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨(0, a), by simp [hQ]⟩
      | zero => convert Submodule.zero_mem _; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      | add x y _ _ hx hy =>
        convert Submodule.add_mem _ hx hy; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      | smul r x _ hx =>
        convert Submodule.smul_mem _ r hx; funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    refine top_le_iff.1 fun z _ => ?_
    convert Submodule.add_mem _ (A fun i => z (Fin.castAdd _ i)) (B fun i => z (Fin.natAdd _ i))
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hH : M.IsHermitian := (Matrix.IsHermitian.fromBlocks m₁ (by simp) m₂).submatrix _
  have hp : ∀ z : Fin (g₁ + g₂) → ℂ, z ≠ 0 → 0 < (hermForm M z z).re := fun z hz => by
    rw [hM, Complex.add_re]
    by_cases a : (fun i => z (Fin.castAdd g₂ i)) = 0 <;> by_cases b : (fun i => z (Fin.natAdd g₁ i)) = 0
    · exact absurd (funext fun i => Fin.addCases (fun i => congrFun a i) (fun i => congrFun b i) i) hz
    · simpa [a, hermForm] using p₂ _ b
    · simpa [b, hermForm] using p₁ _ a
    · exact add_pos (p₁ _ a) (p₂ _ b)
  have he : ∀ x y, (hermForm M (Q x) (Q y)).im = EF x y := fun x y => by
    simp [hM, hQ, hEF, e₁, e₂]
  have hb : Function.Bijective EF := by
    refine ⟨(injective_iff_map_eq_zero EF).2 fun x h => Prod.ext (D₁.unimod.1 (LinearMap.ext fun y => ?_))
      (D₂.unimod.1 (LinearMap.ext fun y => ?_)), fun φ => ?_⟩
    · simpa [hEF] using LinearMap.congr_fun h (y, 0)
    · simpa [hEF] using LinearMap.congr_fun h (0, y)
    · obtain ⟨a, ha⟩ := D₁.unimod.2 (φ ∘ₗ LinearMap.inl ℤ _ _)
      obtain ⟨b, hb⟩ := D₂.unimod.2 (φ ∘ₗ LinearMap.inr ℤ _ _)
      refine ⟨(a, b), LinearMap.ext fun y => ?_⟩
      rw [hEF, ha, hb]
      simp [← map_add]
  obtain ⟨D, e, hp', hq', hD⟩ := PeriodDatum.exists_datum E H _ EF _ _ _ _ Q M hty hb
    (fun a x y => by simp [hEF, D₁.adj, D₂.adj]) hl hi hd hs hH hp he
  have hr : Set.range (Q.comp e.toLinearMap.toAddMonoidHom) = Set.range Q := e.surjective.range_comp Q
  refine ⟨D, e, Q.comp e.toLinearMap.toAddMonoidHom, hp', hq', hD, by rw [hp', hq']; exact hty,
    ⟨fun a x i => by simpa using hl a (e x) i, hi.comp e.injective, ?_, by rw [hr, hs], M, hH, hp,
      fun x y => by rw [hD]; exact he _ _⟩, fun _ => rfl⟩
  rwa [show (Q.comp e.toLinearMap.toAddMonoidHom).range = Q.range from SetLike.coe_injective hr]
end GlobalTheory.CM.LatModel
