-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:10.494072+00:00
-- url     : https://prove2.me/submissions/d2c8da5d-c842-4f40-a339-9444741bf2d3

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_b4.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_cjD
import Theorems.hex_66.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_star_fnP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution {a : A P (DQ P)} (ha : FM P a) : FM P (star a) := by
  intro π π'
  obtain ⟨β, C, hp, hC⟩ := ha π' π
  refine ⟨cjD P β, C, ?_, fun q => ?_⟩
  · rw [Matrix.star_apply, hp, star_fnP, cjD_cjD]
  · rw [evD_cjD, Complex.norm_conj]; exact hC q
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
