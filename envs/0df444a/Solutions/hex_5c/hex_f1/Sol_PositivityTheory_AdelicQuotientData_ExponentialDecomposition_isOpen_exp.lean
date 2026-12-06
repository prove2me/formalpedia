-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.isOpen_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:58.281986+00:00
-- url     : https://prove2.me/submissions/3c226c24-2baf-4c4b-bf9f-d05cd154b927

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_2f.hex_fd.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_mul_of_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution (A : Set (Fin n → ℤ)) :
    IsOpen {x : GL (Fin n) F | Iwasawa.iwasawaExponent F n x ∈ A} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (GLnLocal.integralGL F n : Set (GL (Fin n) F)), ?_, ?_, ?_⟩
  · intro y hy
    have e : y = x * (x⁻¹ * y) := by group
    show Iwasawa.iwasawaExponent F n y ∈ A
    rw [e, Iwasawa.iwasawaExponent_mul_of_mem_integralGL F n x hy]
    exact hx
  · exact (GLnLocal.isOpen_integralGL F n).preimage (continuous_const_mul _)
  · show x⁻¹ * x ∈ GLnLocal.integralGL F n
    rw [inv_mul_cancel]
    exact one_mem _
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
