-- Prove2me | solution 1 for GlobalTheory.CentreComm.lin_polyAct
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:36:41.986042+00:00
-- url     : https://prove2.me/submissions/5d2c63f5-b9c5-4686-b023-bb9162f2656e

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
import Theorems.hex_3e.hex_23.Thm_GlobalTheory_CentreComm_lin_opPow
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
theorem solution {ι : Type} {A : ι → (GA D V → ℂ) → (GA D V → ℂ)} (hA : ∀ i, LinOnSm θ V (A i))
    (p : MvPolynomial ι ℂ) : LinOnSm θ V (polyAct A p) := by
  refine ⟨fun f hf => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((lin_opPow hA k).mem f hf),
    fun f hf g hg => ?_, fun c f => ?_⟩
  · simp only [polyAct]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [(lin_opPow hA k).add f hf g hg, smul_add]
  · simp only [polyAct]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [(lin_opPow hA k).smul, smul_comm]
