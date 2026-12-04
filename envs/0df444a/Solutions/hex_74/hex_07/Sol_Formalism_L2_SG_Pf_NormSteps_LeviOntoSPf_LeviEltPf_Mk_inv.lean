-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.Mk_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:45:19.395268+00:00
-- url     : https://prove2.me/submissions/99445d47-d3a2-4d87-b804-a838fad084a4

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
import Theorems.hex_87.hex_08.Thm_P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_smul__c5e7d2b79627
import Theorems.hex_23.hex_2e.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_mul
import Theorems.hex_da.hex_a6.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_colM_smul
import Theorems.hex_fc.hex_42.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_eq_one
import Theorems.hex_73.hex_c7.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_frame_DB
import Theorems.hex_20.hex_76.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_frame_DD
import Theorems.hex_36.hex_f0.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_frame_BB
import Theorems.hex_2c.hex_ac.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_frame_BD
import Theorems.hex_a8.hex_97.Thm_UpperTheory_Reformulated_B_Qk24_Mk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
variable {η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} {b d : Fin D.R.k → VA X.B.I}
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution (h : IsDualFrame X u η b d) (C C' : Matrix (Fin D.R.k) (Fin D.R.k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F))
    (h1 : η • (C * C') = η • (1 : Matrix (Fin D.R.k) (Fin D.R.k) _)) :
    Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1) * Mk X.B.I b d (C' - 1) (Formalism.UG.cT (sigA X.B.I) C - 1)
      = 1 := by
  rw [Mk_mul b d η (frame_DB h) (frame_DD h) (frame_BB h) (frame_BD h)]
  have hid : η * η = η := h.2.1
  apply Mk_eq_one
  · rw [colM_smul b η (fun i => (h.2.2.2.2.2.1 i).2.2.1)]
    have e : η • (C - 1 + (C' - 1) + (C - 1) * ((η • 1) * (C' - 1))) = η • (C * C') - η • 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_add, smul_add, smul_smul, hid]
      have : C - 1 + (C' - 1) + (C - 1) * (C' - 1) = C * C' - 1 := by noncomm_ring
      rw [← smul_add, ← smul_add, this, smul_sub]
    rw [e, h1, sub_self, Matrix.mul_zero]
  · have hsid : sigA X.B.I η * sigA X.B.I η = sigA X.B.I η := by rw [← map_mul, hid]
    rw [colM_smul d (sigA X.B.I η) (fun i => (h.2.2.2.2.2.1 i).2.2.2)]
    have h1' : sigA X.B.I η • (Formalism.UG.cT (sigA X.B.I) C' * Formalism.UG.cT (sigA X.B.I) C) = sigA X.B.I η • 1 := by
      have := congrArg (Formalism.UG.cT (sigA X.B.I)) h1
      rwa [cT_smul', cT_smul', Formalism.UG.cT_mul, Formalism.UG.cT_one] at this
    have e : sigA X.B.I η • (Formalism.UG.cT (sigA X.B.I) C' - 1 + (Formalism.UG.cT (sigA X.B.I) C - 1) +
        (Formalism.UG.cT (sigA X.B.I) C' - 1) * ((sigA X.B.I η • 1) * (Formalism.UG.cT (sigA X.B.I) C - 1))) =
        sigA X.B.I η • (Formalism.UG.cT (sigA X.B.I) C' * Formalism.UG.cT (sigA X.B.I) C) - sigA X.B.I η • 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_add, smul_add, smul_smul, hsid]
      have : Formalism.UG.cT (sigA X.B.I) C' - 1 + (Formalism.UG.cT (sigA X.B.I) C - 1) +
          (Formalism.UG.cT (sigA X.B.I) C' - 1) * (Formalism.UG.cT (sigA X.B.I) C - 1) =
          Formalism.UG.cT (sigA X.B.I) C' * Formalism.UG.cT (sigA X.B.I) C - 1 := by noncomm_ring
      rw [← smul_add, ← smul_add, this, smul_sub]
    rw [e, h1', sub_self, Matrix.mul_zero]
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
