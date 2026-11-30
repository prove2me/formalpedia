-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericWt.exists_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:37:19.965999+00:00
-- url     : https://prove2.me/submissions/3fc90723-b400-4d45-bf3c-949820466e76

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusStableWeightsGenericFibre
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_ZJ_GenericWt_open_rep
import Theorems.hex_a1.hex_a5.Thm_GlobalTheory_ZJ_GenericWt_zero_rep
import Theorems.hex_52.hex_8e.Thm_GlobalTheory_ZJ_GenericWt_le_comp
import Theorems.hex_98.hex_0f.Thm_GlobalTheory_ZJ_GenericWt_ev_comp
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_ZJ_GenericWt_one_le
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ GlobalTheory.ZJ.SplitPull
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericWt
namespace GlobalTheory.ZJ.GenericWt
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (C : Charts G.left) (a a' : {i // C.wt i = C.c₀})
    (he : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) :
    ∃ (Z : Over (Sp R)) (k₀ g₀ : Z ⟶ G), LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧ C.InK a k₀ ∧
      ⊤ ≤ g₀.left ⁻¹ᵁ C.W a' ∧ ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ⊤ ≤ g.left ⁻¹ᵁ C.W a' →
        ∃ φ : Y ⟶ Z, k = φ ≫ k₀ ∧ g = φ ≫ g₀ := by
  have : LocallyOfFiniteType (G ⊗ G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.hom G.hom ≫ G.hom))
  have : QuasiCompact (G ⊗ G).hom := inferInstanceAs (QuasiCompact (pullback.fst G.hom G.hom ≫ G.hom))
  obtain ⟨Z₁, z₁, _, _, h₁, u₁⟩ := open_rep (G ⊗ G) ((fst G G).left ⁻¹ᵁ C.W a ⊓ (snd G G).left ⁻¹ᵁ C.W a')
  have hk : ⊤ ≤ (z₁ ≫ fst G G).left ⁻¹ᵁ C.W a := fun x hx => (h₁ hx).1
  have hg : ⊤ ≤ (z₁ ≫ snd G G).left ⁻¹ᵁ C.W a' := fun x hx => (h₁ hx).2
  obtain ⟨Z₂, z₂, _, _, h₂, u₂⟩ := zero_rep Z₁ (J := {j // C.wt j = C.c₀})
    (fun j => ((z₁ ≫ fst G G).left.appLE _ ⊤ hk).hom (C.r a j.1))
    (fun j => ((1 : Z₁ ⟶ G).left.appLE _ ⊤ (one_le he Z₁)).hom (C.r a j.1))
  refine ⟨Z₂, z₂ ≫ z₁ ≫ fst G G, z₂ ≫ z₁ ≫ snd G G, inferInstance, inferInstance,
    ⟨le_comp z₂ rfl hk, one_le he _, fun j hj => ?_⟩, le_comp z₂ rfl hg, ?_⟩
  · rw [← ev_comp z₂ rfl hk, ← ev_comp z₂ (MonObj.comp_one z₂).symm (one_le he Z₁)]
    exact h₂ ⟨j, hj⟩
  · rintro Y k g ⟨h, h', e⟩ hg'
    obtain ⟨φ, hφ⟩ := u₁ Y (lift k g) fun x hx => by
      constructor
      · exact (show ⊤ ≤ (lift k g ≫ fst G G).left ⁻¹ᵁ C.W a by rwa [lift_fst]) hx
      · exact (show ⊤ ≤ (lift k g ≫ snd G G).left ⁻¹ᵁ C.W a' by rwa [lift_snd]) hx
    have e₁ : k = φ ≫ z₁ ≫ fst G G := by rw [← Category.assoc, hφ, lift_fst]
    have e₂ : g = φ ≫ z₁ ≫ snd G G := by rw [← Category.assoc, hφ, lift_snd]
    obtain ⟨ψ, rfl⟩ := u₂ Y φ fun j => by
      rw [ev_comp φ e₁ hk h, ev_comp φ (MonObj.comp_one φ).symm (one_le he Z₁) h']
      exact e j.1 j.2
    exact ⟨ψ, by simpa using e₁, by simpa using e₂⟩
end GlobalTheory.ZJ.GenericWt
