-- Prove2me | solution 1 for GlobalTheory.NonDomVanish.famU_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:58:28.543704+00:00
-- url     : https://prove2.me/submissions/8fef7584-6ebd-4288-8d00-c8606cfb07ed

import Mathlib
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_NonDomVanish_famU_of_ne
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_NonDomVanish_famU_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.FrameEval
open GlobalTheory GlobalTheory.NonDomVanish
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {J : Type} [DecidableEq J] {m : J → ℕ} {S : Type} [CommRing S]
theorem solution {S' : Type} [CommRing S'] (g : S →+* S') (τ₀ : J) (M : Matrix (Fin (m τ₀)) (Fin (m τ₀)) S) (τ : J) :
    (famU τ₀ M τ).map g = famU τ₀ (M.map g) τ := by
  by_cases h : τ = τ₀
  · subst h; simp [famU_self]
  · simp [famU_of_ne _ h, Matrix.map_one]
