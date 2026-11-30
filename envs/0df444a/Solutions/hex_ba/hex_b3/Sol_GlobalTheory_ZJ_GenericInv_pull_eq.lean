-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.pull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:38:42.563144+00:00
-- url     : https://prove2.me/submissions/536289f7-3a49-4d07-9778-55c924a408c6

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_76.hex_88.Thm_GlobalTheory_ZJ_GenericInv_le_comp
import Theorems.hex_fd.hex_16.Thm_GlobalTheory_ZJ_GenericInv_inK_comp
import Theorems.hex_8e.hex_4c.Thm_GlobalTheory_ZJ_GenericInv_inK_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ec.hex_09.Thm_GlobalTheory_ZJ_SplitPull_appLE_app
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
    {F : G'.left ⟶ G.left} [IsAffineHom F] (hF : IsGrpPullback G' G f F) (C : Charts G.left) {a}
    (V : G.left.Opens) (x : Γ(G.left, V))
    (H : ∀ (Y : Over S') (k g : Y ⟶ G'), (C.pull F).InK a k → ∀ h h',
      ((k * g).left.appLE (F ⁻¹ᵁ V) ⊤ h').hom ((F.app V).hom x) =
        (g.left.appLE (F ⁻¹ᵁ V) ⊤ h).hom ((F.app V).hom x))
    {E : Over S} {k₀ g₀ : E ⟶ G} (hk₀ : C.InK a k₀) (hg₀ : ⊤ ≤ g₀.left ⁻¹ᵁ V) (hm₀ : ⊤ ≤ (k₀ * g₀).left ⁻¹ᵁ V) :
    (pullback.fst E.hom f).appTop.hom (((k₀ * g₀).left.appLE V ⊤ hm₀).hom x) =
      (pullback.fst E.hom f).appTop.hom ((g₀.left.appLE V ⊤ hg₀).hom x) := by
  let Y : Over S' := Over.mk (pullback.snd E.hom f)
  let p : Over.mk (Y.hom ≫ f) ⟶ E := Over.homMk (pullback.fst E.hom f) pullback.condition
  have A : ∀ z : E ⟶ G, ∃ z' : Y ⟶ G', (p ≫ z).left = z'.left ≫ F := fun z =>
    ⟨Over.homMk (hF.1.lift _ _ (Over.w (p ≫ z))) (hF.1.lift_snd _ _ _), (hF.1.lift_fst _ _ _).symm⟩
  obtain ⟨k, Ak⟩ := A k₀
  obtain ⟨g, Ag⟩ := A g₀
  have hk : pushPt hF.1.w k = p ≫ k₀ := Over.OverMorphism.ext Ak.symm
  have hm := hF.2 Y _ _ _ _ Ak Ag
  rw [← MonObj.comp_mul] at hm
  have l₁ := le_comp p hg₀
  have l₂ := le_comp p hm₀
  have l₁' := l₁
  have l₂' := l₂
  rw [Ag] at l₁'
  rw [hm] at l₂'
  have h0 := H Y k g ((inK_push hF C a _).2 (hk ▸ inK_comp p hk₀)) l₁' l₂'
  exact (appTop_appLE p.left _ _ rfl V hm₀ l₂ x).trans <| (appLE_app _ _ _ hm V l₂' l₂ x).symm.trans <|
    h0.trans <| (appLE_app _ _ _ Ag V l₁' l₁ x).trans (appTop_appLE p.left _ _ rfl V hg₀ l₁ x).symm
end GlobalTheory.ZJ.GenericInv
