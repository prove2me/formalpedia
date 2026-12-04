-- Prove2me | solution 1 for Formalism.L2.Ker.mem_rangeIF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:23.286171+00:00
-- url     : https://prove2.me/submissions/7568d365-accd-4bf2-9275-1f1ec069d3bd

import Mathlib
import Definitions.hex_94.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_JetFieldLeKR
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality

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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (z : ℂ) : z ∈ rangeIF σ ↔ ∃ k : K, σ k = z := by
  unfold rangeIF
  rw [AlgHom.mem_fieldRange]
  rfl
end Formalism.L2.Ker
