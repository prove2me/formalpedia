-- Prove2me | solution 1 for GlobalTheory.ProperLimit.hasCover_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:25.155309+00:00
-- url     : https://prove2.me/submissions/18f8a6b9-12b5-4620-b49e-a873c4d7254a

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_ef.hex_59.Thm_GlobalTheory_ProperLimit_universallyClosed_of_factor
import Theorems.hex_43.hex_d2.Thm_GlobalTheory_ProperLimit_HasCover_union
import Theorems.hex_1c.hex_4d.Thm_GlobalTheory_ProperLimit_isOpen_diff_range
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_powerSeriesPrimeX_asIdeal
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powerSeriesPrimeX_asIdeal



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {X U P S : Scheme.{0}} (p : X ⟶ S) [IsSeparated p] (i : U ⟶ X) [IsOpenImmersion i]
    (t : P ⟶ S) [IsProper t] (j : U ⟶ P) [IsOpenImmersion j] (w : i ≫ p = j ≫ t) (σ : S ⟶ P) (hσ : σ ≫ t = 𝟙 _)
    (hd : ∀ s, σ s ∉ Set.range j) : HasCover p (Set.range i) := by
  let a := pullback.fst p t
  let b := pullback.snd p t
  let δ : U ⟶ pullback p t := pullback.lift i j w
  have e₁ : δ ≫ a = i := pullback.lift_fst _ _ _
  have e₂ : δ ≫ b = j := pullback.lift_snd _ _ _
  have e₁' (u : U) : a (δ u) = i u := by rw [← Scheme.Hom.comp_apply, e₁]
  have e₂' (u : U) : b (δ u) = j u := by rw [← Scheme.Hom.comp_apply, e₂]
  have o₁ := isOpen_diff_range (.of_hasPullback p t) i δ e₁
  have o₂ := isOpen_diff_range (IsPullback.of_hasPullback p t).flip j δ e₂
  let Γ : TopologicalSpace.Closeds ↥(pullback p t) := ⟨_, (o₁.union o₂).isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Γ
  have hI : Set.range I.subschemeι = Γ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have mem (z : ↥(pullback p t)) : z ∈ Set.range I.subschemeι ↔
      (a z ∈ Set.range i → z ∈ Set.range δ) ∧ (b z ∈ Set.range j → z ∈ Set.range δ) := by
    rw [hI]
    change ¬ ((a z ∈ Set.range i ∧ z ∉ Set.range δ) ∨ (b z ∈ Set.range j ∧ z ∉ Set.range δ)) ↔ _
    tauto
  refine ⟨_, _, I.subschemeι ≫ a, I.subschemeι ≫ b, t, inferInstance, ⟨fun x => ?_⟩, ‹_›,
    by rw [Category.assoc, Category.assoc, pullback.condition], fun y hy => ?_⟩
  · by_cases hx : x ∈ Set.range i
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨y, hy⟩ := (mem (δ u)).2 ⟨fun _ => ⟨u, rfl⟩, fun _ => ⟨u, rfl⟩⟩
      exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, e₁']⟩
    · let s : X ⟶ pullback p t := pullback.lift (𝟙 _) (p ≫ σ) (by simp [hσ])
      have f₁ : a (s x) = x := by
        rw [← Scheme.Hom.comp_apply, show s ≫ a = 𝟙 _ from pullback.lift_fst _ _ _]
        rfl
      have f₂ : b (s x) = σ (p x) := by
        rw [← Scheme.Hom.comp_apply, show s ≫ b = p ≫ σ from pullback.lift_snd _ _ _, Scheme.Hom.comp_apply]
      obtain ⟨y, hy⟩ := (mem (s x)).2 ⟨fun h => (hx (f₁ ▸ h)).elim, fun h => (hd _ (f₂ ▸ h)).elim⟩
      exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, f₁]⟩
  · obtain ⟨u, hu⟩ := ((mem _).1 ⟨y, rfl⟩).1 hy
    refine ⟨j.opensRange, ⟨u, by rw [Scheme.Hom.comp_apply, ← hu, e₂']⟩, ?_⟩
    let c : pullback I.subschemeι δ ⟶ pullback (I.subschemeι ≫ b) j :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [pullback.condition_assoc, e₂])
    have g₁ : c ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have g₂ : c ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have : Surjective c := ⟨fun z => by
      obtain ⟨u, hu⟩ := ((mem _).1 ⟨pullback.fst (I.subschemeι ≫ b) j z, rfl⟩).2
        ⟨pullback.snd (I.subschemeι ≫ b) j z, by
          rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]⟩
      obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback I.subschemeι δ) _ _ hu.symm
      refine ⟨v, (pullback.fst (I.subschemeι ≫ b) j).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, g₁, hv]⟩
    have : UniversallyClosed (c ≫ pullback.snd (I.subschemeι ≫ b) j) := by
      rw [g₂]
      infer_instance
    have := UniversallyClosed.of_comp_surjective c (pullback.snd (I.subschemeι ≫ b) j)
    refine universallyClosed_of_factor (.of_hasPullback (I.subschemeι ≫ b) j) j.isoOpensRange.inv
      (v' := ((I.subschemeι ≫ b) ⁻¹ᵁ j.opensRange).ι) ?_
    rw [Scheme.Hom.isoOpensRange_inv_comp]
    exact (isPullback_morphismRestrict _ _).flip
end GlobalTheory.ProperLimit
