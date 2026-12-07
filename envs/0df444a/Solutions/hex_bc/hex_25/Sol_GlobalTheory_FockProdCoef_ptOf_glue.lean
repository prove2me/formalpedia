-- Prove2me | solution 1 for GlobalTheory.FockProdCoef.ptOf_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:25.835933+00:00
-- url     : https://prove2.me/submissions/fa994b8e-f4e9-4633-a4ef-93269f28436c

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOperatorsDistinctRealPlacesCommuteThetaStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientRealPlaceTwoVacuaStatement
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlaces
import Theorems.hex_11.hex_61.Thm_GlobalTheory_FockProdCoef_pure_mul
import Theorems.hex_86.hex_86.Thm_GlobalTheory_FockProdCoef_pure_rename
import Theorems.hex_51.hex_4d.Thm_GlobalTheory_FockProdCoef_ops_laws
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c9.hex_6f.Thm_GlobalTheory_ArchRec_LieAtPlace_pure_rename
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_Ker_FockAlg_pure_mem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockProdCoef
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
  (M : DSModel V S) (M' : DSModel W S')
namespace GlobalTheory.FockProdCoef
theorem _root_.solution [DecidableEq D.what₂.Tau] (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (P : D.what₂.Tau → LPol W.rank V.rank) (τ : D.what₂.Tau) :
    ptOf ψ θ M M' f (glue P) = GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ (cart M τ) (cart M' τ) (onb M τ) (onb M' τ)
      (ptOf ψ θ M M' f (glue (Function.update P τ 1))) (P τ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ops_laws M M' hψ hθ
  have hg1 : glue P = MvPolynomial.rename (fun s => (τ, s)) (P τ) *
      ∏ τ' ∈ Finset.univ.erase τ, MvPolynomial.rename (fun s => (τ', s)) (P τ') :=
    (Finset.mul_prod_erase _ (fun τ' => MvPolynomial.rename (fun s => (τ', s)) (P τ')) (Finset.mem_univ τ)).symm
  have hg2 : glue (Function.update P τ 1) =
      ∏ τ' ∈ Finset.univ.erase τ, MvPolynomial.rename (fun s => (τ', s)) (P τ') := by
    unfold glue
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), Function.update_self, map_one, one_mul]
    exact Finset.prod_congr rfl fun τ' h => by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
  rw [hg1, hg2]
  unfold ptOf pureTensorO
  rw [pure_mul h1 h2 h3 h4 h5 h6 hf, pure_rename h3 h4 (GlobalTheory.FockIndep.pure_mem h1 h2 h3 hf _)]
  rfl
end GlobalTheory.FockProdCoef
