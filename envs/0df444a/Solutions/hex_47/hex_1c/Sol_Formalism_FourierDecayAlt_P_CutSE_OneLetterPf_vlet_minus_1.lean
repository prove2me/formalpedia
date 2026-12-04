-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.vlet_minus_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:28:17.652707+00:00
-- url     : https://prove2.me/submissions/b20dd5ff-8296-4938-a68c-7f3e00461440

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_81.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_action_inserted_letter_apply
import Theorems.hex_32.hex_67.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_pfst_star_mkP
import Theorems.hex_76.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_pfst_zero
import Theorems.hex_25.hex_92.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_upd_self
import Theorems.hex_bc.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_upd_upd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem solution (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hAL : IsActualLevel X L) (l : Fin r) (le : Letter ℂ S) (hp : le.plus = false)
    (v : Ix S → RadSp k r z z' π π') (y : Ix S) (hy : y le.intersection_update_fsHerm_neg_one = 0) :
    act (vlet (site L l) le) v (Function.update y le.intersection_update_fsHerm_neg_one 1) = X.op l 5 (v y) := by
  simp [vlet, hp, action_inserted_letter_apply, upd_upd, upd_self y le.intersection_update_fsHerm_neg_one hy, Fin.sum_univ_two, site, Ts, YangianSpanCharacter.T.Tm, hAL.2.2.2.1 l,
    pfst_zero, pfst_star_mkP]
