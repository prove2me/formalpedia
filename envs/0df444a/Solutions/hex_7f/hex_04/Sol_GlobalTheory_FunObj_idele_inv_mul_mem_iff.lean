-- Prove2me | solution 1 for GlobalTheory.FunObj.idele_inv_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:30:15.858335+00:00
-- url     : https://prove2.me/submissions/40cbaa8f-714f-4c39-99fc-ac241ce5b1c0

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_a8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiDiagonalEpsilonGramMulVec
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Theorems.hex_65.hex_93.Thm_GlobalTheory_FunObj_cpt_tmul_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
namespace GlobalTheory.FunObj
theorem _root_.solution {I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E} (hI : I ≠ 0) (y : (Lev.EAf D)ˣ)
    (hy : ∀ Q, Valued.v (cpt (D := D) Q y.1) = WithZero.exp (-FractionalIdeal.count D.host.E Q I)) (u : D.host.E) :
    (y⁻¹).1 * (u ⊗ₜ[D.host.F] (1 : Formalism.L2.Herm.Af D.host.F)) ∈ OA D ↔ u ∈ I := by
  rw [mem_OA_iff, GlobalTheory.Idele.mem_iff_valuation_le hI]
  refine forall_congr' fun Q => ?_
  have hne : Valued.v (cpt (D := D) Q y.1) ≠ 0 := by rw [hy]; exact WithZero.exp_ne_zero
  have e3 : Valued.v (cpt (D := D) Q (y⁻¹).1) = (Valued.v (cpt (D := D) Q y.1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one])
  rw [map_mul, cpt_tmul_one, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul,
    show Valued.v (algebraMap D.host.E (Kw Q) u) = Q.valuation D.host.E u from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' Q u, ← hy, e3, ← div_eq_inv_mul, div_le_one₀ (zero_lt_iff.2 hne)]
end GlobalTheory.FunObj
