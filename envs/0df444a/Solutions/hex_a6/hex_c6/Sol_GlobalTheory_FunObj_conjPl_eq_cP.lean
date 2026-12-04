-- Prove2me | solution 1 for GlobalTheory.FunObj.conjPl_eq_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:03:08.312109+00:00
-- url     : https://prove2.me/submissions/14aa42c3-7dae-4da4-a24c-0b543cb478db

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
import Theorems.hex_08.hex_d6.Thm_Formalism_DivisionValues_ReductionFirst_cO_coe
import Theorems.hex_fe.hex_98.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_apply
import Theorems.hex_b0.hex_ce.Thm_GlobalTheory_IdemSupport_cO_coe
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
theorem _root_.solution (w : Pl D.host.E) : Formalism.DivisionValues.conjPl w = GlobalTheory.IdemSupport.cP w := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  have hc : ∀ y : 𝓞 D.host.E, Formalism.DivisionValues.cO D.host.E (GlobalTheory.IdemSupport.cO D y) = y := fun y =>
    RingOfIntegers.ext (by rw [Formalism.DivisionValues.ValuationRepresentative.cO_apply, GlobalTheory.IdemSupport.cO_coe, star_star])
  have hc' : ∀ y : 𝓞 D.host.E, GlobalTheory.IdemSupport.cO D (Formalism.DivisionValues.cO D.host.E y) = y := fun y =>
    RingOfIntegers.ext (by rw [GlobalTheory.IdemSupport.cO_coe, Formalism.DivisionValues.ValuationRepresentative.cO_apply, star_star])
  change x ∈ Ideal.map (Formalism.DivisionValues.cO D.host.E) w.asIdeal ↔ x ∈ (GlobalTheory.IdemSupport.cP w).asIdeal
  rw [Ideal.mem_map_of_equiv, GlobalTheory.IdemSupport.mem_cP]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hc']
  · intro hx
    exact ⟨_, hx, hc x⟩
end GlobalTheory.FunObj
