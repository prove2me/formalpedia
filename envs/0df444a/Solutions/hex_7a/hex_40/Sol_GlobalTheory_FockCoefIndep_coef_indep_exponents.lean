-- Prove2me | solution 1 for GlobalTheory.FockCoefIndep.coef_indep_exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:32:36.963557+00:00
-- url     : https://prove2.me/submissions/8d15b8d9-0381-4ce0-a8fc-a3931cc89c8f

import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlaces
import Definitions.hex_11.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientRealPlaceTwoVacua
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PointMapLinearity
import Theorems.hex_1b.hex_84.Thm_GlobalTheory_FockCoefIndep_uniform_all
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
noncomputable section
open GlobalTheory GlobalTheory.FockCoefIndep
namespace GlobalTheory.FockCoefIndep
theorem _root_.solution : ∀ (D : D7) (k : Fin D.R.m) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (θ : InfFam D) (ψ : AddChar (AF D.host.F) ℂ) (ω ω' : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (f f' : WO V W → ℂ), IsInfFam θ → IsWeilExp ψ V W (GlobalTheory.Chain.expS D k) (GlobalTheory.Chain.expT D k) ω → IsWeilExp ψ V W (GlobalTheory.Chain.expS D k) (GlobalTheory.Chain.expT D k) ω' → GlobalTheory.Chain.IsVacVec ψ θ M M' f → GlobalTheory.Chain.IsVacVec ψ θ M M' f' → ∀ m X, IsCovolOne (ratL W V) m X → ∀ P, ∀ g ∈ GinfC V, GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ipTh m X (ω (g, 1) (GlobalTheory.Chain.ptOf ψ θ M M' f P)) (GlobalTheory.Chain.ptOf ψ θ M M' f P) * (nrm2 m X f' : ℂ) = GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ipTh m X (ω' (g, 1) (GlobalTheory.Chain.ptOf ψ θ M M' f' P)) (GlobalTheory.Chain.ptOf ψ θ M M' f' P) * (nrm2 m X f : ℂ) := by
  intro D k V W S S' M M' θ ψ ω ω' f f' hθ hω hω' hf hf' m X hX P g hg
  obtain ⟨χS, χT, hW, hE⟩ := hω
  obtain ⟨χS', χT', hW', hE'⟩ := hω'
  obtain ⟨C, hC⟩ := uniform_all D V W S S' M M' θ ψ hθ m X hX (GlobalTheory.Chain.expT D k) P P g hg
  have e1 := hC χS χT ω hW (fun τ => (hE τ).2) f f hf.theta hf.vac hf.theta hf.vac
  have e2 := hC χS' χT' ω' hW' (fun τ => (hE' τ).2) f' f' hf'.theta hf'.vac hf'.theta hf'.vac
  have nr : ∀ h : WO V W → ℂ, GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ipTh m X h h = ((nrm2 m X h : ℝ) : ℂ) := by
    intro h
    unfold GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ipTh nrm2
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    show h w * (starRingEnd ℂ) (h w) = _
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [e1, e2, ← nr, ← nr]
  ring
end GlobalTheory.FockCoefIndep
