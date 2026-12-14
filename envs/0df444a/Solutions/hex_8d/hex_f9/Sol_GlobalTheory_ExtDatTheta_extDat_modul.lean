-- Prove2me | solution 1 for GlobalTheory.ExtDatTheta.extDat_modul
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:04:24.394963+00:00
-- url     : https://prove2.me/submissions/bbc6a60d-12a9-407c-ab29-05ebc85f6d93

import Mathlib
import Definitions.hex_81.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVecCongr
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_13.hex_a7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceLatDualIiiOf
import Definitions.hex_6d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaAtSeesawProductDatumEqVacuumCombinations
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaAtExtDat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun GlobalTheory.ChainCol
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ExtDatTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
open Classical

theorem solution {S T : HSp D} (ψ : AddChar (AF D.host.F) ℂ) {e e' : AE D} (h1 : e * e' = e')
    (h2 : e' * e' = e') (Λ : AddSubgroup (WO S T)) (Φ : WO S T → ℂ) {y : WO S T} (hy : IsHalf (cA D e') y) :
    GlobalTheory.ChainCol.extDat e e' Λ (fun t => ψ (symplO S T t y) * Φ t) =
      fun t => ψ (symplO S T t y) * GlobalTheory.ChainCol.extDat e e' Λ Φ t := by
  have hinv : ∀ x : AE D, Formalism.L2.Theta.cA D (Formalism.L2.Theta.cA D x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b =>
      show (Algebra.TensorProduct.map (AlgHom.id D.host.F (AF D.host.F)) D.sp.cm.sig)
          ((Algebra.TensorProduct.map (AlgHom.id D.host.F (AF D.host.F)) D.sp.cm.sig) (a ⊗ₜ[D.host.F] b)) =
            a ⊗ₜ[D.host.F] b
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      congr 1
      exact star_star b
    | add x z hx hz => rw [map_add, map_add, hx, hz]
  have hS : ∀ t : WO S T, Formalism.IndefR.Datum.symplO S T (t.map (e' * ·)) y =
      Formalism.IndefR.Datum.symplO S T t y := by
    intro t
    unfold Formalism.IndefR.Datum.symplO Formalism.IndefR.Datum.hO
    congr 2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have hyc : Formalism.L2.Theta.cA D (y c b) = e' * Formalism.L2.Theta.cA D (y c b) := by
      conv_lhs => rw [← hy c b]
      rw [map_mul, hinv]
    have hgen : ∀ X C Y u : AE D, X * (e' * C) * Y * (e' * u) = X * (e' * C) * Y * u := by
      intro X C Y u
      linear_combination (X * C * Y * u) * h2
    rw [Matrix.map_apply, hyc]
    exact hgen _ _ _ _
  funext t
  unfold GlobalTheory.ChainCol.extDat
  split_ifs with hc
  · beta_reduce
    rw [hS t]
  · rw [mul_zero]
