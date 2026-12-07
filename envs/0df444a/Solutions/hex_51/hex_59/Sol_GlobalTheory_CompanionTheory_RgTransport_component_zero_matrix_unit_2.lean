-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgTransport.component_zero_matrix_unit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:18.555818+00:00
-- url     : https://prove2.me/submissions/cabcf4dc-edb6-44f1-a979-0aadb4c75430

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
variable (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (z : ℂ)
theorem solution (i a b : Fin n) (u : (step X z).V) :
    comp0 X z i ((step X z).E a b u) = X.E a b (comp0 X z i u) + if i = a then comp0 X z b u else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
