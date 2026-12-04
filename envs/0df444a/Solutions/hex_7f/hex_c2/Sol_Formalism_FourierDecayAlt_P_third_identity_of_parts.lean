-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.third_identity_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:53:56.26777+00:00
-- url     : https://prove2.me/submissions/10f20dbe-2f20-471f-a0b8-a804790e7482

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_a5.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx2_between_of_onCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.EnergyAbsoluteIdentityFromComponents := by
  intro hS hPS hTy hBF P l L j lam α β Lb c Ntot hH w hw hl Y hY ω i
  have hH' := hH
  obtain ⟨⟨hOK, hl1, hlk, _, hu, hu', hαβ, hcut⟩, _, _, _, _, _, hL2, _, h6⟩ := hH'
  have hbox := (hBF (sysQ P l L j lam α β Lb c Ntot) hL2 h6).1 w.length hl
  have hYb : Y ∈ (sysQ P l L j lam α β Lb c Ntot).box w.length := hY
  have hmid : Y ∈ Set.Icc (α + (β - α) / 3) (β - (β - α) / 3) := hbox hYb
  have hYI : Y ∈ Set.Icc α β := ⟨by have := hmid.1; linarith, by have := hmid.2; linarith⟩
  have hπ := hTy P hOK (ixOf P w.length i).2
  have hsign := (hPS P.k P.r P.u P.u' (M.rho P (ixOf P w.length i).2) lam l Y hl1 hlk hu hu' hπ
    (MAx2.between_of_onCut (hcut Y hYI))).2.2
  have h := hS P l L j lam α β Lb c Ntot hH w hw hl Y hY ω i
  show _ = ((|∏ s, (Y + lam s)| * _ : ℝ) : ℂ) * _
  rw [hsign]
  exact h
end Formalism.FourierDecayAlt.P
