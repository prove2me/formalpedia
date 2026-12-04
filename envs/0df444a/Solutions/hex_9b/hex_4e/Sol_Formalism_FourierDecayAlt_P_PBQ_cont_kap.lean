-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.cont_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:39.445301+00:00
-- url     : https://prove2.me/submissions/459b0646-5d5c-4970-b1fc-b65a2e7eb8fa

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC2
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (c1 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) :
    Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ => StabilizerDisintegration.HC.kap c1 (Matrix.of c)) := by
  unfold StabilizerDisintegration.HC.kap StabilizerDisintegration.HC.skc
  have hM : Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ =>
      (1 / 2 : ℂ) • ((Matrix.of c)ᴴ * Hpk k ρ * c1 - c1ᴴ * Hpk k ρ * Matrix.of c)) := by
    have hof : Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ =>
        (Matrix.of c : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ)) := continuous_id
    have h1 : Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ => (Matrix.of c)ᴴ * Hpk k ρ * c1) :=
      ((hof.matrix_conjTranspose).matrix_mul (continuous_const (y := Hpk k ρ))).matrix_mul
        (continuous_const (y := c1))
    have h2 : Continuous (fun c : Fin (2 * ρ + k + 1) → Fin p → ℂ => c1ᴴ * Hpk k ρ * Matrix.of c) :=
      (continuous_const (y := c1ᴴ * Hpk k ρ)).matrix_mul hof
    exact (h1.sub h2).const_smul (1 / 2 : ℂ)
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun q => (continuous_apply _).comp ((continuous_apply _).comp hM)
  · exact continuous_pi fun a => Complex.continuous_im.comp ((continuous_apply _).comp ((continuous_apply _).comp hM))
end Formalism.FourierDecayAlt.P.PBQ
