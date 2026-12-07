-- Prove2me | solution 2 for BookProof.QgHermiteFriedrichs.cpoly_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:20.872485+00:00
-- url     : https://prove2.me/submissions/a2f768d8-c8b1-401b-b443-3ef3b5034873

-- Generated from ChapterQgHermiteFriedrichs.lean — theorem BookProof.QgHermiteFriedrichs.cpoly_neg
import Mathlib
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.QgHermiteFriedrichs







open MeasureTheory Complex MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.Starobinsky
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.FriedrichsExtension

noncomputable section

variable {d : ℕ}
theorem solution (p : MvPolynomial (Fin d) ℂ) : cpoly (-p) = -cpoly p := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
