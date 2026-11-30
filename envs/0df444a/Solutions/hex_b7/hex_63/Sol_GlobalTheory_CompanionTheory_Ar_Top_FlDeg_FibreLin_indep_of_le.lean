-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:42.47613+00:00
-- url     : https://prove2.me/submissions/ff74f0dc-7002-4804-ae23-7ab049baba11

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_0d.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_scaled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution {F E D : Type} [Field F] [Field E] [Algebra F E] (A B : IntermediateField F E) (hle : A ≤ B)
    (y : Option D → E) (hy : AlgebraicIndependent B y) (w : E) (hw0 : w ≠ 0) (hw : w ∈ B) :
    AlgebraicIndependent A (fun c => y (some c) * y none * w⁻¹) := by
  have hne : (⟨w⁻¹, inv_mem hw⟩ : B) ≠ 0 := fun h => inv_ne_zero hw0 (congrArg Subtype.val h)
  have h2 := indep_scaled y hy ⟨w⁻¹, inv_mem hw⟩ hne
  let _ : Algebra A B := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower A B E := .of_algebraMap_eq fun _ => rfl
  exact h2.restrictScalars (IntermediateField.inclusion hle).toRingHom.injective
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
