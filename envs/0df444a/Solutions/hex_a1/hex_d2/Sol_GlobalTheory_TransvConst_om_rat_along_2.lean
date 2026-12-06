-- Prove2me | solution 2 for GlobalTheory.TransvConst.om_rat_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:54.719052+00:00
-- url     : https://prove2.me/submissions/494d76f7-9d23-4dbb-acd4-e9733e7981cc

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_04.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetIntegralMulLeft
import Definitions.hex_0d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceTransvectionActsPositivelyInvariantForStatement
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMovPair
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_91.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDoma
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_17.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstantTermHeisOAlong
import Theorems.hex_08.hex_d9.Thm_GlobalTheory_TransvConst_heisO_at_zero
import Theorems.hex_87.hex_64.Thm_GlobalTheory_TransvConst_om_along
import Theorems.hex_41.hex_e2.Thm_GlobalTheory_TransvConst_om_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift GlobalTheory.OrientedHeis GlobalTheory.HolDict.TransvGroup
open GlobalTheory GlobalTheory.TransvConst
variable {D : D7} {S T : HSp D} {ξ : Fin T.rank → D.host.E} {ψ : AddChar (AF D.host.F) ℂ}
variable {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.TransvConst
theorem _root_.solution (hW : IsWeilDatumO ψ S T χS χT om) (h : IsoVec T ξ) {γ : GA D T} (hz : γ ∈ ZI T ξ) (hγ : γ ∈ GQ T)
    (z : GA D T) {g : WO S T → ℂ} (hg : IsThetaFunO ψ S T g) (a : Fin S.rank → AE D) :
    om (1, γ * z) g (along S T ξ a) = om (1, z) g (along S T ξ a) := by
  have hg' := hW.om_pres (1, z) g hg
  rw [om_mul, ← om_along hW h hz hg', hW.om_aut 1 (one_mem _) γ hγ _ (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hW.std hg' _),
    heisO_at_zero]
end GlobalTheory.TransvConst
