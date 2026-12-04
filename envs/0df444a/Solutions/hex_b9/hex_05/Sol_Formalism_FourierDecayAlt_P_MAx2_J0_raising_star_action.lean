-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.J0.raising_star_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:07.038146+00:00
-- url     : https://prove2.me/submissions/c0e19e04-9fa5-411b-923f-3cf9e0b1efc9

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_6c.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ev_ggi
import Theorems.hex_bd.hex_4d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_R2_gg_ne__02afaf7b6aa0
import Theorems.hex_e0.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_mul
import Theorems.hex_c7.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_sub
import Theorems.hex_be.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_neg
import Theorems.hex_ed.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_alg
import Theorems.hex_9f.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_raising_eq_gamma_lowering
import Theorems.hex_4b.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_nabs_act
import Theorems.hex_5f.hex_76.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_z_act
import Theorems.hex_28.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_gg_act
import Theorems.hex_50.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ggi_act
import Theorems.hex_e5.hex_de.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_S_ext
import Theorems.hex_dc.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_gg
import Theorems.hex_71.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_laws
import Theorems.hex_f3.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ev_ggi
import Theorems.hex_e1.hex_6d.Thm_P2M_Formalism_FourierDecayAlt_P_MAx2_J0_gg_ne__13b87d614ac4
import Theorems.hex_1b.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_mul
import Theorems.hex_39.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_sub
import Theorems.hex_3d.hex_4a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_neg
import Theorems.hex_69.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_alg
import Theorems.hex_4b.hex_db.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_raising_eq_gamma_lowering
import Theorems.hex_da.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_nabs_act
import Theorems.hex_02.hex_6b.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_z_act
import Theorems.hex_5e.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_gg_act
import Theorems.hex_e2.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ggi_act
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_a8.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_starGens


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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
namespace Formalism.FourierDecayAlt.P.MAx2.J0
theorem _root_.solution {L : LevelData (A PP (DQ PP)) 0} (hL : IsModelLevel PP (DQ PP) L) (hτ : 0 ≤ (PP).TT) (y f π) : actA PP (star (L.R0 y)) f π = opRs ((M.aC PP π : ℂ) + (y + 1 / 2)) (f π) := by
  have : Fact ((DQ PP).Laws (PP).TT) := ⟨laws hτ⟩
  obtain ⟨-, s1, s2, s3, s4, s5⟩ := Formalism.FourierDecayAlt.P.MAx1.starGens PP (DQ PP)
  obtain ⟨-, -, -, -, -, -, hz, hzi, hzb, hzbi, hg, hgi, hn, hns, -⟩ := hL
  have s6 : star (zbA PP (DQ PP)) = zA PP (DQ PP) := by rw [← s1, star_star]
  rw [raising_eq_gamma_lowering, LevelData.l0, hg, hn, hzb, hgi]
  simp only [star_mul, star_sub, star_neg, s3, s4, s5, s6, ← algebraMap_star_comm]
  simp only [act_mul, act_sub, act_neg, act_alg, gg_act, nabs_act, z_act, ggi_act]
  refine S_ext fun q => ?_
  have := gg_ne' q
  simp only [opRs, ev_mul, ev_sub, ev_add, ev_neg, ev_smul, ev_gg, ev_ggi hτ, map_add, Complex.conj_ofReal,
    Complex.star_def]
  field_simp
  ring
end Formalism.FourierDecayAlt.P.MAx2.J0
