-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.famPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:11:04.179816+00:00
-- url     : https://prove2.me/submissions/102e816d-9940-476e-939f-ea55d4066c22

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_3e.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx2_mem_wordP
import Theorems.hex_15.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx2_pairwise_wordP
import Theorems.hex_4b.hex_6c.Thm_Formalism_FourierDecayAlt_P_boxes_fit
import Theorems.hex_12.hex_f1.Thm_Formalism_FourierDecayAlt_P_cPos_true
import Theorems.hex_19.hex_0d.Thm_Formalism_FourierDecayAlt_P_c_pos_truncated
import Theorems.hex_aa.hex_91.Thm_Formalism_FourierDecayAlt_P_interlacing_sign
import Theorems.hex_d2.hex_a7.Thm_Formalism_FourierDecayAlt_P_q_positive_interlacing
import Theorems.hex_d4.hex_ca.Thm_Formalism_FourierDecayAlt_P_q_positive_shift
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_types_interlace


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P.MAx2
theorem _root_.solution (P : M.Par) (l : ℕ) (L : R.LevelData (A P (DQ P)) P.r) (j : M.Ty P → SmQ P.r P.TT)
    (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (Ntot : ℕ)
    (hH : Hyps P l L j lam α β Lb Ntot) (N : ℕ) (hN : N ≤ Ntot) :
    ((sysQ P l L j lam α β Lb c Ntot).fam N).Pos := by
  obtain ⟨⟨hOK, hl1, hlk, _, hu, hu', hαβ, hcut⟩, _, _, _, _, _, hL2, _, h6⟩ := hH
  have hBF := Formalism.FourierDecayAlt.P.boxes_fit (sysQ P l L j lam α β Lb c Ntot) hL2 h6
  have hTT : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  refine ⟨fun ω => ?_, fun Y hY i => ?_⟩
  · show 0 < Complex.normSq ω.1.2 / (Complex.normSq ω.1.2 - P.TT)
    have h := ω.2.2
    exact div_pos (by linarith) (by linarith)
  · have hYbox : ∀ a : Fin N, Y a ∈ (sysQ P l L j lam α β Lb c Ntot).box (N - 1 - (a : ℕ)) := fun a => hY a
    have hYI : ∀ a : Fin N, Y a ∈ Set.Icc α β := fun a => by
      have hm : Y a ∈ Set.Icc (α + (β - α) / 3) (β - (β - α) / 3) :=
        hBF.1 (N - 1 - (a : ℕ)) (by show N - 1 - (a : ℕ) < Ntot; omega) (hYbox a)
      exact ⟨by have := hm.1; linarith, by have := hm.2; linarith⟩
    have hpw : (List.ofFn Y).Pairwise fun Y Y' => 2 < |Y - Y'| := by
      rw [List.pairwise_ofFn]
      intro a b hab
      have hab' : (a : ℕ) < b := hab
      have := hBF.2.1 (N - 1 - (b : ℕ)) (N - 1 - (a : ℕ)) (by omega) (Y b) (hYbox b) (Y a) (hYbox a)
      change Lb ≤ Y a - Y b at this
      rw [abs_of_pos (by linarith)]
      linarith
    have hcutw : ∀ a ∈ wordP (List.ofFn Y), a.pt.im = 0 ∧ I.OnCut P.u P.u' l a.pt.re := by
      intro a ha
      obtain ⟨Y', hY', e⟩ := mem_wordP ha
      rw [List.mem_ofFn] at hY'
      obtain ⟨b, rfl⟩ := hY'
      rw [e]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hcut _ (hYI b)⟩
    set ix := ixOf P (List.ofFn Y).length (cast (iota_len P N Y) i)
    have hπ := Formalism.FourierDecayAlt.P.types_interlace P hOK ix.2
    have hpos := Formalism.FourierDecayAlt.P.c_pos_truncated Formalism.FourierDecayAlt.P.interlacing_sign Formalism.FourierDecayAlt.P.q_positive_interlacing
      Formalism.FourierDecayAlt.P.q_positive_shift Formalism.FourierDecayAlt.P.cPos_true (Fin (List.ofFn Y).length) P.k P.u P.u'
      (M.rho P ix.2) l P.T P.T' (wordP (List.ofFn Y)) hl1 hlk hπ hOK.T_pos hOK.T'_pos hcutw
      (pairwise_wordP hpw) ix.1
    exact hpos.1
end Formalism.FourierDecayAlt.P.MAx2
