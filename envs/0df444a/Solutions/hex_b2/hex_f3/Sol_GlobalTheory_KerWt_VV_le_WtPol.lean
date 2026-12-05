-- Prove2me | solution 1 for GlobalTheory.KerWt.VV_le_WtPol
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:29.527232+00:00
-- url     : https://prove2.me/submissions/9fa1af68-43a9-4487-95a9-3a405c83995f

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Theorems.hex_64.hex_69.Thm_GlobalTheory_KerWt_colSub_blockEmb
import Theorems.hex_f4.hex_3e.Thm_GlobalTheory_KerWt_dualWeyl_bor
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
open MvPolynomial Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {r n : ℕ}
variable {ι : Type} [Fintype ι]
theorem solution (lam : ι → DomWeight n) : DIV.VV K lam ≤ WtPol K fun τ r => (lam τ).natW r := by
  unfold DIV.VV tensorLat
  rw [Submodule.span_le]
  rintro P ⟨F, hF, rfl⟩ β hβ
  rw [map_prod]
  simp only [colSub_blockEmb]
  have h : ∀ τ, blockEmb K τ (colSub1 (β τ) (F τ)) = (∏ x, β τ x x ^ (lam τ).natW x) • blockEmb K τ (F τ) := by
    intro τ
    rw [dualWeyl_bor (hF τ) (β τ) (hβ τ).1, map_smul]
  simp only [h]
  rw [Finset.prod_smul]
