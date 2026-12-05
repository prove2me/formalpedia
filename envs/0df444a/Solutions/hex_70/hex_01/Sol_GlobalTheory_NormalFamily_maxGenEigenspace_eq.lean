-- Prove2me | solution 1 for GlobalTheory.NormalFamily.maxGenEigenspace_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:22.099052+00:00
-- url     : https://prove2.me/submissions/b8bacb60-4cd6-48fd-87e3-d26839799549

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_f9.hex_71.Thm_GlobalTheory_NormalFamily_apply_eq_zero_of_pow
import Theorems.hex_5d.hex_56.Thm_GlobalTheory_NormalFamily_commute_sub_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem solution {T : Module.End ℂ E} (h : Commute T (LinearMap.adjoint T)) (a : ℂ) :
    T.maxGenEigenspace a = T.eigenspace a := by
  ext v
  rw [Module.End.mem_maxGenEigenspace, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨k, hk⟩
    have := apply_eq_zero_of_pow (commute_sub_smul h a) k hk
    simpa [sub_eq_zero] using this
  · intro hv
    exact ⟨1, by simp [hv]⟩
