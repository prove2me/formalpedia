-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.R2.form_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:04:56.279776+00:00
-- url     : https://prove2.me/submissions/d9a4bc61-7419-4fa1-b3ac-a9a6810172de

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_fb.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_step_ok
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_17.hex_bf.Thm_Formalism_FourierDecayAlt_P_site_exchange_relation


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Matrix
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
namespace Formalism.FourierDecayAlt.P.MAx2.R2
theorem _root_.solution {S : Type} [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)) (hw : Good w) (s : List (Site A)) :
    ∀ QQ : ℂ → M2 A, SitesOK QQ s →
      star (s.map fun σ => bT σ w).prod * RRw QQ w * (s.map fun σ => bT σ w).prod = RRw (low QQ s) w := by
  induction s with
  | nil => intro QQ _; simp [low]
  | cons σ s ih =>
    intro QQ h
    have h0 := h.1 σ (List.mem_cons_self ..)
    have := Formalism.FourierDecayAlt.P.site_exchange_relation ℂ A S σ QQ (fun Y => (Ts σ (star Y))ᴴ * QQ Y * Ts σ Y) w h0.1 h0.2
      (fun Y hY => by simp only [hY]) hw
    rw [low, ← ih _ (step_ok σ s QQ h), ← this]
    simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx2.R2
