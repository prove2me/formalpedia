-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CocCls.red_Ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:43.693148+00:00
-- url     : https://prove2.me/submissions/a450f083-499f-4d34-9a2e-139b812ab567

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_CompanionTheory_CocCls_uq_mul
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_CompanionTheory_CocCls_uq_map
import Theorems.hex_0c.hex_c7.Thm_GlobalTheory_CompanionTheory_CocCls_red_um
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_CompanionTheory_CocCls_red_w
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable (Λ Λ' : CLift G D) (v : ∀ T : C, ((G.obj T).B)ˣ)
variable {Λ Λ' v}
namespace GlobalTheory.CompanionTheory.CocCls
theorem _root_.solution (hv : ∀ T, red T G (v T) = uq D (Λ.p T) (Λ'.p T) ((Λ.hp T).trans (Λ'.hp T).symm))
    {T T' : C} (φ : T ⟶ T') : red T' G (Ef Λ Λ' v φ) = 1 := by
  have e : red T' G (um φ G (v T)) = uq D (thSp (G.map φ) ≫ Λ.p T) (thSp (G.map φ) ≫ Λ'.p T)
      (by rw [Category.assoc, Category.assoc, Λ.hp, Λ'.hp]) := by
    rw [red_um, hv]
    exact (uq_map D _ _ _ _ _).symm
  rw [Ef, map_mul, map_mul, map_mul, map_inv, map_inv, e, red_w, red_w, hv, uq_mul,
    ← uq_mul D (thSp (G.map φ) ≫ Λ.p T) (thSp (G.map φ) ≫ Λ'.p T) (Λ'.p T')
      (by rw [Category.assoc, Category.assoc, Λ.hp, Λ'.hp]) (hh Λ' φ), mul_inv_cancel_comm, mul_inv_cancel]
end GlobalTheory.CompanionTheory.CocCls
