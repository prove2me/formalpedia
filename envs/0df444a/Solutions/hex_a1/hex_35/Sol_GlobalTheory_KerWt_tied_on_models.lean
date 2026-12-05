-- Prove2me | solution 1 for GlobalTheory.KerWt.tied_on_models
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:35.841439+00:00
-- url     : https://prove2.me/submissions/7390fb21-d949-46d1-8c6c-a4ecec980dff

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_7c.hex_34.Thm_GlobalTheory_KerWt_chain_char_eval
import Theorems.hex_02.hex_b7.Thm_GlobalTheory_KerWt_map_mem_VV
import Theorems.hex_00.hex_46.Thm_GlobalTheory_KerWt_mulFun_evG
import Theorems.hex_1e.hex_f0.Thm_GlobalTheory_KerWt_vv_in_weight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial
theorem solution : TiedOnModels := by
  intro D u C O i hi ν h K _ σ lam n hw c c' J z hJ sh hn P hP
  have hs : C.sharp i (evG (O.frm i) sh σ P) = frPoly O i (MvPolynomial.map σ P * ∏ τ, frDet ℂ (D.R.N i) τ ^ n τ) := by
    have h1 := mulFun_evG (fr := O.frm i) (fun y => (O.frm_range i hi.le _).1 ⟨y, rfl⟩) σ sh (C.sSharp i) n hn P
    have e1 : (fun y => ∏ τ, (O.frm i y τ).det ^ C.sSharp i τ) = fun y => ∏ τ, (C.de i y τ) ^ (C.sSharp i τ) := by
      funext y; simp only [O.frm_de i hi.le]
    rw [e1] at h1
    exact h1
  have hQ : MvPolynomial.map σ P * ∏ τ, frDet ℂ (D.R.N i) τ ^ n τ ∈ WtPol ℂ ν := by
    have h2 := vv_in_weight ℂ D.what₂.Tau _ lam n (MvPolynomial.map σ P) (map_mem_VV σ lam P hP)
    have e : (fun τ r => (lam τ).natW r + n τ) = ν := by funext τ r; exact hw τ r
    rwa [e] at h2
  rw [chain_char_eval D u C O i hi K σ c c' J z hJ sh n hn P]
  show z • ((C.rhoDet i c * C.rhoDet' i c') • C.divDe i (C.unf i c c' (C.sharp i (evG (O.frm i) sh σ P)))) =
    (C.rhoDet i c * C.rhoDet' i c') • z • C.divDe i (unfC O i (O.Th i c c') (C.sharp i (evG (O.frm i) sh σ P)))
  rw [hs, h c c' _ hQ, smul_comm]
