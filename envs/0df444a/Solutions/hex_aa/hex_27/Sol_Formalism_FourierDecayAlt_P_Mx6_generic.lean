-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.generic
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:20:12.297535+00:00
-- url     : https://prove2.me/submissions/9536887c-91ce-448b-b6d5-7018c20ccd48

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_53.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx6_GA_gauss_rtt
import Theorems.hex_fc.hex_1f.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_left
import Theorems.hex_3a.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_right
import Theorems.hex_bb.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_l_sq
import Theorems.hex_c1.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx6_mixed_relation_diagonal_four
import Theorems.hex_fd.hex_40.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_t22_m
import Theorems.hex_06.hex_6f.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_d_m
import Theorems.hex_ae.hex_6c.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_relation_self
import Theorems.hex_cf.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx6_nf21
import Theorems.hex_bd.hex_86.Thm_Formalism_FourierDecayAlt_P_Mx6_nf12
import Theorems.hex_ef.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx6_nf11
import Theorems.hex_4c.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_tt
import Theorems.hex_92.hex_3e.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_dd
import Theorems.hex_8d.hex_3e.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_dt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6
theorem _root_.solution (hN : SSNorm) (hC : SSComm) (hM : SSMixed) (hS : NabSS) (hK : Curvature) (hP : P.OK)
    (u v : ℂ) (hu : Good P u) (hv : Good P v) (h0 : u - v ≠ 0) (h1 : u - v ≠ 1) (h2 : u - v ≠ -1)
    (i j k l : Fin 2) :
    (u - v) • (QQr P u i j * QQr P v k l - QQr P v k l * QQr P u i j) =
      QQr P u k j * QQr P v i l - QQr P v k j * QQr P u i l := by
  have eU : ∀ {y : ℂ}, Good P y → QQr P y =
      !![dA P y + mt P y * t22 P y * lA P y, mt P y * t22 P y; t22 P y * lA P y, t22 P y] := fun {y} hy => by
    rw [QQr, nf11 P hN hP hy, nf12 P hy, nf21 P hy]
  have e : v - u = -(u - v) := by ring
  rw [eU hu, eU hv]
  refine GA.gauss_rtt (u - v) h0 h1 h2 (t22 P u) (t22 P v) (dA P u) (dA P v) (lA P u) (lA P v) (mt P u) (mt P v)
    (comm_tt P u v) (comm_dd P u v) (comm_dt P u v) (comm_dt P v u)
    (lowering_relation_diagonal_left P u v hu hv) ?_ (lowering_relation_diagonal_right P u v hu hv) ?_ (commutator_t22_m P u v hu hv) ?_ (commutator_d_m P u v hu hv) ?_
    (commutator_l_sq P hC hS hP u v hu hv) (raising_relation_self P hC hS hP u v hu hv) (mixed_relation_diagonal_four P hN hM hS hK hP u v hu hv) ?_ i j k l
  · have h := lowering_relation_diagonal_left P v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := lowering_relation_diagonal_right P v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := commutator_t22_m P v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := commutator_d_m P v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := mixed_relation_diagonal_four P hN hM hS hK hP v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
end Formalism.FourierDecayAlt.P.Mx6
