-- Prove2me | solution 1 for GlobalTheory.DefiniteMult.pair_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:35:13.232655+00:00
-- url     : https://prove2.me/submissions/cf6dfdb1-9ae1-416f-8b0b-3771af2081d3

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEqui
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Theorems.hex_66.hex_b7.Thm_GlobalTheory_DefiniteMult_inclT_update_tprod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_DefLift_AllPlus_unfr_mem
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_DefiniteEnd_rho_inv_cancel
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteMult
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {θ : InfFam D} {c : CoefA V}
  {pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ}
namespace GlobalTheory.DefiniteMult
theorem _root_.solution (hp : AllPlus M) (hsm : ∀ τ, M.sm τ = ⊤) (hinj : Function.Injective (inclT M)) {π} (hπ : IsTensAct M π)
    (hpr : IsDualPair θ M c pr) (τ : D.what₂.Tau) (u : Matrix.unitaryGroup (Fin V.rank) ℂ) (w : c.W) (x : SmT M) :
    pr w (π τ u x) = pr (c.ρ (atTau θ V τ (unfr M τ u))⁻¹ w) x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    let y : M.sm τ := ⟨M.rep τ (unfr M τ u) (v τ), Submodule.eq_top_iff'.1 (hsm τ) _⟩
    have e : π τ u (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (Function.update v τ y) :=
      hinj ((hπ τ u _).trans (inclT_update_tprod τ _ v y rfl).symm)
    have := hpr.2 τ _ (hp.unfr_mem τ u) (c.ρ (atTau θ V τ (unfr M τ u))⁻¹ w) v y rfl
    rw [GlobalTheory.DefiniteEnd.rho_inv_cancel] at this
    rw [map_smul, map_smul, map_smul, e, this]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
end GlobalTheory.DefiniteMult
