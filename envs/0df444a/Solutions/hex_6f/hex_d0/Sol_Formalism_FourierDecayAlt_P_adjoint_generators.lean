-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.adjoint_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:47:03.917631+00:00
-- url     : https://prove2.me/submissions/20c8e841-78ae-4657-a53e-eee893176f9f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_15.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cj_gg
import Theorems.hex_df.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_cj_gg
import Theorems.hex_0b.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_bar_c
import Theorems.hex_44.hex_26.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_bar_cb
import Theorems.hex_75.hex_79.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_conjugate_zeta_pair
import Theorems.hex_dd.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_bar_zb
import Theorems.hex_6c.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_coord
import Theorems.hex_11.hex_23.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_inv
import Theorems.hex_07.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_one
import Theorems.hex_d2.hex_23.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_gg
import Theorems.hex_e7.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_unit_coord
import Theorems.hex_4c.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_mul_coord
import Theorems.hex_57.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_d0Q_alt
import Theorems.hex_ce.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_d0Q_zb
import Theorems.hex_13.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_kc
import Theorems.hex_2e.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_ev_kcb
import Theorems.hex_76.hex_4a.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_adj_fn
import Theorems.hex_30.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_adj_der
import Theorems.hex_c5.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_ne
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_8b.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx4_gg_ne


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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Adj MeasureTheory
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AdjGens := by
  intro r TT hTT a ha
  have uc : ∀ v : M.Var r, ∀ q : Qp r TT, ((coordQ v : SmQ r TT) : Qp r TT → ℂ) q ≠ 0 := unit_coord hTT
  rcases ha with ((((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ha)
  · exact adj_fn _ _ (cj_coord (bar_c l))
  · exact adj_fn _ _ ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord (bar_c l))))
  · exact adj_fn _ _ (cj_coord (bar_cb l))
  · exact adj_fn _ _ ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord (bar_cb l))))
  · exact adj_der hTT (bar_c l) 1 1 (coordQ (M.vc l) * d0Q) cj_one
      (by rw [← mul_assoc, inv_mul_coord hTT, one_mul]) (ev_kc hTT l) _
      (fun f => (one_mul _).symm) (fun g => by rw [one_mul]; rfl)
  · exact adj_der hTT (bar_cb l) 1 1 (coordQ (M.vcb l) * d0Q) cj_one
      (by rw [← mul_assoc, inv_mul_coord hTT, one_mul]) (ev_kcb hTT l) _
      (fun f => (one_mul _).symm) (fun g => by rw [one_mul]; rfl)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact adj_fn _ _ (cj_coord conjugate_zeta_pair)
    · exact adj_fn _ _ ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord conjugate_zeta_pair)))
    · exact adj_fn _ _ (cj_coord bar_zb)
    · exact adj_fn _ _ ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord bar_zb)))
    · exact adj_fn _ _ cj_gg
    · exact adj_fn _ _ ((cj_inv _ gg_ne).trans (congrArg Ring.inverse cj_gg))
    · exact adj_der hTT conjugate_zeta_pair (Ring.inverse (coordQ M.vz)) (Ring.inverse (coordQ M.vzb)) d0Q
        ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord conjugate_zeta_pair))) rfl (ev_d0Q_alt hTT) _
        (fun f => rfl) (fun g => rfl)
    · exact adj_der hTT bar_zb (Ring.inverse (coordQ M.vzb)) (Ring.inverse (coordQ M.vz)) d0Q
        ((cj_inv _ (uc _)).trans (congrArg Ring.inverse (cj_coord bar_zb))) rfl (ev_d0Q_zb hTT) _
        (fun f => rfl) (fun g => rfl)
end Formalism.FourierDecayAlt.P
