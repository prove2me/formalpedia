-- Prove2me | solution 1 for GlobalTheory.HeckePoint.iso_of_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:20:53.293821+00:00
-- url     : https://prove2.me/submissions/9d0c5ef7-e5ae-4735-9be7-b240a8dbf7c9

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckePoint
open TopologicalSpace
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.HeckePoint
theorem _root_.solution {S : Scheme.{0}} (t' t : SAB H S) (α : t'.G ⟶ t.G) [IsMonHom α]
    (hact : ∀ a, t'.act.act a ≫ α = α ≫ t.act.act a)
    (h : LBIso (abelian₂ t'.G (lbPow t'.PP.L 1)) (abelian₂ t'.G (t.PP.L.pull α.left))) :
    LBIso t'.PP.L (t.PP.L.pull α.left) := by
  let U : t'.G ⟶ G2 t'.G := lift (𝟙 _) (t'.act.act H.w0)
  have ps : ∀ I : Finset (Fin 2), U ≫ psum t'.G (x2 t'.G) I = psum t'.G ![𝟙 _, t'.act.act H.w0] I := fun I =>
    (psum_hom (preHom U) (x2 t'.G) I).trans (congrArg (fun q => psum t'.G q I) (funext fun i => by
      fin_cases i <;> simp [preHom, U, x2]))
  have pa : ∀ I : Finset (Fin 2), psum t'.G ![𝟙 _, t'.act.act H.w0] I ≫ α = α ≫ psum t.G ![𝟙 _, t.act.act H.w0] I :=
    fun I => (psum_hom (MonoidHom.mk' (fun z : t'.G ⟶ t'.G => z ≫ α) fun a b => MonObj.mul_comp a b α) _ I).trans
      ((congrArg (fun q => psum t.G q I) (funext fun i => by
        fin_cases i <;> simp [preHom, hact])).trans (psum_hom (preHom α) ![𝟙 _, t.act.act H.w0] I).symm)
  have h₁ : LBIso (cubeLB t'.G ![𝟙 _, t'.act.act H.w0] (lbPow t'.PP.L 1))
      (cubeLB t'.G ![𝟙 _, t'.act.act H.w0] (t.PP.L.pull α.left)) :=
    LBIso.chartPull (chartPullSame _ _ _ _ U.left fun I => congrArg (fun q => q.left) (ps I.down).symm)
      (chartPullSame _ _ _ _ U.left fun I => congrArg (fun q => q.left) (ps I.down).symm) h
  have h₂ : LBIso (t'.PP.L.pull (𝟙 _)) (cubeLB t'.G ![𝟙 _, t'.act.act H.w0] (t'.PP.L.pull (𝟙 _))) :=
    LBIso.chartPull (chartPullPull _ _ _ rfl) (chartPullLinComb _ _ _ _ _ (𝟙 _) fun I => by simp) t'.prim
  have h₃ : LBIso (t.PP.L.pull α.left) (cubeLB t'.G ![𝟙 _, t'.act.act H.w0] (t.PP.L.pull α.left)) :=
    LBIso.chartPull (chartPullPull _ _ _ rfl) (chartPullLinComb _ _ _ _ _ α.left fun I =>
      congrArg (fun q => q.left) (pa I.down)) t.prim
  have i₁ := pull_isLB t'.PP.isLB (𝟙 _)
  have i₂ := pull_isLB t.PP.isLB α.left
  have h₄ := LBIso.trans i₁ (DVR.linComb_isLB _ i₂ _ _) i₂
    (LBIso.trans i₁ (DVR.linComb_isLB _ i₁ _ _) (DVR.linComb_isLB _ i₂ _ _) h₂ h₁) h₃.symm
  exact LBIso.chartPull (chartPullUnpull _ _ rfl) (chartPullId _) h₄
end GlobalTheory.HeckePoint
