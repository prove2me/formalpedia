-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.fx_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:00.27949+00:00
-- url     : https://prove2.me/submissions/0324875b-db27-4ea6-a9b7-0d943738a13b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
theorem _root_.solution {P Q : Fin k → Prop} {γ : GL (Fin k) R} (h : Fx P Q γ) : Fx P Q γ⁻¹ := by
  intro i c hic
  rcases hic with hi | hc
  · have e : ∀ l, γ.val i l = (1 : Matrix (Fin k) (Fin k) R) i l := fun l => h i l (Or.inl hi)
    have key : (γ.val * γ⁻¹.val) i c = (1 : Matrix (Fin k) (Fin k) R) i c := by rw [Units.mul_inv]
    rw [Matrix.mul_apply] at key
    simp_rw [e] at key
    rwa [← Matrix.mul_apply, Matrix.one_mul] at key
  · have e : ∀ l, γ.val l c = (1 : Matrix (Fin k) (Fin k) R) l c := fun l => h l c (Or.inr hc)
    have key : (γ⁻¹.val * γ.val) i c = (1 : Matrix (Fin k) (Fin k) R) i c := by rw [Units.inv_mul]
    rw [Matrix.mul_apply] at key
    simp_rw [e] at key
    rwa [← Matrix.mul_apply, Matrix.mul_one] at key
end PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
