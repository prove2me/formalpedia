-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CocCls.red_Rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:18.765107+00:00
-- url     : https://prove2.me/submissions/67208e76-e627-4797-9bf5-72869a422079

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_CompanionTheory_CocCls_uq_mul
import Theorems.hex_5d.hex_08.Thm_GlobalTheory_CompanionTheory_CocCls_uq_congr
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_CompanionTheory_CocCls_uq_map
import Theorems.hex_c2.hex_9e.Thm_GlobalTheory_CompanionTheory_CocCls_thSp_comp
import Theorems.hex_0c.hex_c7.Thm_GlobalTheory_CompanionTheory_CocCls_red_um
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_CompanionTheory_CocCls_red_w
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.CocCls
theorem _root_.solution (Λ : CLift G D) {T₀ T₁ T₂ : C} (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    red T₂ G (Rf Λ f g (f ≫ g)) = 1 := by
  have e1 : red T₂ G (um g G (Λ.w f)) = uq D (thSp (G.map g) ≫ thSp (G.map f) ≫ Λ.p T₀) (thSp (G.map g) ≫ Λ.p T₁)
      (by rw [Category.assoc, Category.assoc, Category.assoc, Λ.hp, Λ.hp, thPt_map, thPt_map]) := by
    rw [red_um, red_w]
    exact (uq_map D _ _ _ _ _).symm
  have e2 : red T₂ G (Λ.w (f ≫ g)) = uq D (thSp (G.map g) ≫ thSp (G.map f) ≫ Λ.p T₀) (Λ.p T₂)
      (by rw [Category.assoc, Category.assoc, Λ.hp, Λ.hp, thPt_map, thPt_map]) := by
    rw [red_w]
    refine uq_congr D ?_ rfl _ _
    rw [G.map_comp, thSp_comp, Category.assoc]
  rw [Rf, map_mul, map_mul, map_inv, e1, red_w, uq_mul, e2, mul_inv_cancel]
end GlobalTheory.CompanionTheory.CocCls
