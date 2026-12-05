-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisJ.compl_inr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:38:42.357655+00:00
-- url     : https://prove2.me/submissions/27733e6f-e32d-4568-98f4-2f26f2f3e3cb

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_8e.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisJ
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {A : Ad E R} {ν : 𝔸[F] →+* R} {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℤˣ}
theorem solution {i : ι} (hi : ∀ x, x = i) : ({Sum.inr i}ᶜ : Set (ι ⊕ ι)) = {Sum.inl i} := by
  ext y
  rcases y with y | y
  · rw [hi y]; simp
  · rw [hi y]; simp
