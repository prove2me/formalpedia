-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist.ordE_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:06:21.430617+00:00
-- url     : https://prove2.me/submissions/686b5610-b1d5-4856-b99b-42dda1167d40

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScalarCharacterTwist
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
theorem solution (w : HeightOneSpectrum (𝓞 K)) (k : K) (n : ℕ) : ordE w (k ^ n) = n * ordE w k := by
  unfold ordE
  rw [map_pow, WithZero.log_pow]
  simp
