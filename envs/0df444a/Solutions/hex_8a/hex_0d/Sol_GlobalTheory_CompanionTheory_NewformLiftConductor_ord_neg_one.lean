-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftConductor.ord_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:02:34.445658+00:00
-- url     : https://prove2.me/submissions/2660f2ce-71a8-4bcf-b0bc-ac3c2dd31403

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ba.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftConductor
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution : ord (-1 : F) = 0 := by 
  have h1 : ord (1 : F) = 0 := by
    have := (mem_unitFiltrationUnits_zero_iff_ord (K := F) (u := 1)).1 (one_mem _)
    simpa using this
  have h2 : ord (((-1 : Fˣ) * (-1 : Fˣ) : Fˣ) : F) = ord ((-1 : Fˣ) : F) + ord ((-1 : Fˣ) : F) :=
    ord_units_mul (-1 : Fˣ) (-1 : Fˣ)
  have h3 : ((-1 : Fˣ) * (-1 : Fˣ) : Fˣ) = 1 := by ext; simp
  rw [h3] at h2
  simp only [Units.val_one, Units.val_neg, h1] at h2
  linarith
