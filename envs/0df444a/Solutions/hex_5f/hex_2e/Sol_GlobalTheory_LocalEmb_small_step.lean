-- Prove2me | solution 1 for GlobalTheory.LocalEmb.small_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:29:27.80929+00:00
-- url     : https://prove2.me/submissions/58720126-aa45-4561-be0c-db9dc6a49c44

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_0d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElement
import Definitions.hex_be.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbedding
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveOfFormalEmbedding
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_c8.hex_f8.Thm_GlobalTheory_ProjBaseChange_cst_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_19.hex_56.Thm_GlobalTheory_SectionKernel_exists_sec_of_vanishing
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_8f.hex_04.Thm_GlobalTheory_Unif_FormalEmb_mem_vanIdeal
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_6d.hex_c8.Thm_GlobalTheory_Unif_PolyStep_cst_comp
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_b4.hex_fc.Thm_GlobalTheory_Unif_PolyStep_gw_pwIso
import Theorems.hex_57.hex_cf.Thm_GlobalTheory_Unif_PolyStep_pgen_pwIso
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LocalEmb
open MvPolynomial GlobalTheory.Unif.PolyStep GlobalTheory.Unif.FormalEmb GlobalTheory.MorAlg
namespace GlobalTheory.LocalEmb
theorem _root_.solution {V A A₀ A' σ : Type} [CommRing V] [CommRing A] [CommRing A₀] [CommRing A'] (q : V →+* A)
    (g₀ : A →+* A₀) (g' : A →+* A') (a : V) (hq : Function.Surjective q) (hg₀ : Function.Surjective g₀)
    (hg' : Function.Surjective g') (hn : IsNilpotent (RingHom.ker g₀)) (hk : RingHom.ker g' = Ideal.span {q a})
    (ha₀ : q a ∈ RingHom.ker g₀) (ha : ∀ x, q a * x = 0 ↔ x ∈ RingHom.ker g₀) {X X₀ X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of A)} {f₀ : X₀ ⟶ Spec (CommRingCat.of A₀)} {f' : X' ⟶ Spec (CommRingCat.of A')}
    {j₀ : X₀ ⟶ X} {β : X' ⟶ X} (hf : Flat f) (P₀ : IsPullback j₀ f₀ f (Spec.map (CommRingCat.ofHom g₀)))
    (P' : IsPullback β f' f (Spec.map (CommRingCat.ofHom g'))) {H : LB X} {H₀ : LB X₀} {H' : LB X'}
    {s : σ → LB.Sec H} {s₀ : σ → LB.Sec H₀} {s' : σ → LB.Sec H'} (hH : H.IsLB) (hH₀ : H₀.IsLB) (hH' : H'.IsLB)
    (h₀ : IsPull j₀ s s₀) (h' : IsPull β s s') {t : ℕ}
    (ht : ∀ τ : LB.Sec (pw H₀ t), ∃ F : MvPolynomial σ A₀, F.IsHomogeneous t ∧
      ∀ k : H₀.ι, τ.f k = eval₂Hom (cst f₀ (H₀.U k)) (fun j => (s₀ j).f k) F)
    {F : MvPolynomial σ V} (hF : F.IsHomogeneous t)
    (hF0 : F ∈ vanIdeal (β ≫ f ≫ Spec.map (CommRingCat.ofHom q)) s') :
    ∃ G : MvPolynomial σ V, G.IsHomogeneous t ∧ F - C a * G ∈ vanIdeal (f ≫ Spec.map (CommRingCat.ofHom q)) s := by
  obtain ⟨w, hw, hr⟩ := h₀
  obtain ⟨v, -, hs⟩ := h'
  rw [mem_vanIdeal] at hF0
  have c₂ : j₀ ≫ f ≫ Spec.map (CommRingCat.ofHom q) = f₀ ≫ Spec.map (CommRingCat.ofHom (g₀.comp q)) := by
    rw [← Category.assoc, P₀.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨τ₀, hτ⟩ := GlobalTheory.SectionKernel.exists_sec_of_vanishing _ _ _ g₀ g' (q a) hg₀ hg' hn hk ha₀ ha _ _ _ _ _ _
    j₀ β hf P₀ P' (pw H t) (pw H₀ t) (pwIso w t) (isLB_pw hH _) (isLB_pw hH₀ _)
    ((isGen_iff _).2 (pgen_pwIso ((isGen_iff _).1 hw) t))
    (formSec (f ≫ Spec.map (CommRingCat.ofHom q)) s hF) (fun k =>
      fn_ext fun z hz => by
        obtain ⟨i, hi⟩ := exists_chart hH' z
        have h := Rel.form (w := v) hs (f ≫ Spec.map (CommRingCat.ofHom q)) hF z k i hz hi
        rw [hF0 i, ← gsHom_apply (𝟙 _) z _ hi, map_zero, mul_zero] at h
        refine (gs_pull (𝟙 _) β z _ hz _).trans ?_
        rw [Category.id_comp, ← gsHom_apply (𝟙 _) z _ hz, map_zero]
        exact h)
  obtain ⟨G₀, hG₀, hτ₀⟩ := ht τ₀
  obtain ⟨G, hG, rfl⟩ := exists_lift (g₀.comp q) (hg₀.comp hq) hG₀
  refine ⟨G, hG, (mem_vanIdeal _ _ _).2 fun k => ?_⟩
  have h := hτ (formSec (f ≫ Spec.map (CommRingCat.ofHom q)) s hG)
    (fun z k k' hk hk' => by
      have h := Rel.form (w := w) hr (f ≫ Spec.map (CommRingCat.ofHom q)) hG z k k' hk hk'
      rw [c₂, Unif.PolyStep.cst_comp f₀, ← MvPolynomial.eval₂Hom_map_hom] at h
      exact h.trans (congrArg₂ (· * ·) (congrArg Units.val (gw_pwIso w t (𝟙 _) z k k').symm)
        (congrArg (gs (𝟙 _) z _) (hτ₀ k').symm))) k
  rw [map_sub, map_mul, MvPolynomial.eval₂Hom_C, sub_eq_zero]
  exact h.trans (congrArg (· * _) (RingHom.congr_fun (Unif.PolyStep.cst_comp f _ _) _).symm)
end GlobalTheory.LocalEmb
