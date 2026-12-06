-- Prove2me | solution 2 for GlobalTheory.CentreComm.centreAct_mem_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:30.563038+00:00
-- url     : https://prove2.me/submissions/c05ba144-2cee-4979-bab3-65d59d70bfed

import Mathlib
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
import Definitions.hex_6b.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__RegularisingElement_c4d0484ca0a42e44
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterActionSmoothCommuting
import Theorems.hex_df.hex_5d.Thm_GlobalTheory_CentreComm_comm_polyAct
import Theorems.hex_d3.hex_1d.Thm_GlobalTheory_CentreComm_comm_gelf
import Theorems.hex_bb.hex_7d.Thm_GlobalTheory_CentreComm_lin_centreAct
import Theorems.hex_9a.hex_c2.Thm_GlobalTheory_CentreComm_centreAct_RderC
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_Mem_AutSpace_linOnSm_gelf
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CentreComm
open GlobalTheory.Mem.AutSpace
variable {D : D7} {θ : InfFam D} {V : HSp D}
namespace GlobalTheory.CentreComm
theorem _root_.solution : ∀ (D : D7) (V : HSp D), ∀ θ : InfFam D, IsInfFam θ → ∀ (τ τ' : D.what₂.Tau) (p : MvPolynomial ℕ ℂ) (f : GA D V → ℂ), f ∈ SmFun θ V → centreAct θ τ V p f ∈ SmFun θ V ∧ (∀ Z, centreAct θ τ V p (RderC θ V τ' Z f) = RderC θ V τ' Z (centreAct θ τ V p f)) ∧ ∀ p', centreAct θ τ V p (centreAct θ τ' V p' f) = centreAct θ τ' V p' (centreAct θ τ V p f) := by
  intro D V θ hθ τ τ' p f hf
  exact ⟨(lin_centreAct τ p).mem f hf, fun Z => centreAct_RderC hθ τ τ' p Z f hf, fun p' =>
    comm_polyAct (lin_centreAct τ p) (linOnSm_gelf τ')
      (comm_gelf (lin_centreAct τ p) (centreAct_RderC hθ τ τ' p)) p' f hf⟩
end GlobalTheory.CentreComm
