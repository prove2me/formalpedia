-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.DlogClassConstruction.restriction_open_cover_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:42:44.881392+00:00
-- url     : https://prove2.me/submissions/0686e3c2-2fd8-4755-be68-5b748b489ee4

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_b0.hex_b7.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_incl_res
import Theorems.hex_a5.hex_25.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_res_ks
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open CrystallineSemistableComparison.HT.DlogClassConstruction
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
variable (q)
omit [CharZero K]
namespace CrystallineSemistableComparison.HT.DlogClassConstruction
theorem _root_.solution (a j : ℕ) (𝒱 : Set X.Opens) (h : sSup 𝒱 = ⊤) :
    Function.Bijective ((CH.Mor.restrict (grT (smFun X q) a) (Q0 q 𝒱).ι).pull j) := by
  have hle : KS q (a + 1) 𝒱 ≤ Q0 q 𝒱 := fun _ h => ⟨trivial, h.2⟩
  have b1 := Pb.refl (γ := dividedPowersBot K) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ 1 (a + 1) (Or.inl ⟨rfl, rfl⟩) 𝒱 hle
    (a : ℤ) ((a : ℤ) + 1) (by push_cast; omega) j
  have b := res_ks q (a + 1) a j (by omega) 𝒱 h
  refine ⟨fun x y hxy => b.1 ?_, fun y => ?_⟩
  · exact (incl_res hle _ _ j x).symm.trans ((congrArg _ hxy).trans (incl_res hle _ _ j y))
  · obtain ⟨x, hx⟩ := b.2 (((incl hle).sq (incl_fil hle (a : ℤ)) (incl_fil hle ((a : ℤ) + 1))).pull j y)
    exact ⟨x, b1.1 ((incl_res hle _ _ j x).trans hx)⟩
end CrystallineSemistableComparison.HT.DlogClassConstruction
