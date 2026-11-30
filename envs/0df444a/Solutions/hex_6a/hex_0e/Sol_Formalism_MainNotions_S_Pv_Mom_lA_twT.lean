-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.lA_twT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:46.456142+00:00
-- url     : https://prove2.me/submissions/7edc381a-6279-4310-98fd-48ba04759e49

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Theorems.hex_68.hex_bd.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mul_twT
import Theorems.hex_c7.hex_11.Thm_Formalism_MainNotions_S_Pv_Mom_twT_inv
import Theorems.hex_bd.hex_47.Thm_Formalism_MainNotions_S_Pv_Mom_diag_mulVec_mem_spanA
import Theorems.hex_fc.hex_6c.Thm_Formalism_MainNotions_S_Pv_Mom_sA_mul_tA
import Theorems.hex_1b.hex_fc.Thm_Formalism_MainNotions_S_Pv_Mom_norm_sA
import Theorems.hex_5b.hex_3a.Thm_Formalism_MainNotions_S_Pv_Mom_twTi_mulVec_fvec
import Theorems.hex_b7.hex_1f.Thm_Formalism_MainNotions_S_Pv_Mom_eucl_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (a : Fin (r + 1)) :
    Formalism.MainNotions.S.lA k r z (twT k r * g) a = Formalism.MainNotions.S.lA k r z g a := by
  unfold Formalism.MainNotions.S.lA
  congr 1
  have hinv : (twT k r * g)⁻¹ = g⁻¹ * twTi k r := by rw [Matrix.mul_inv_rev, twT_inv]
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨tA k r a • (twTi k r *ᵥ y), Submodule.smul_mem _ _ (diag_mulVec_mem_spanA _ a hy), ?_⟩
    rw [hinv, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, twTi_mulVec_fvec hz]
    have e : sA k r a • fvec k r z a - twTi k r *ᵥ y =
        sA k r a • (fvec k r z a - tA k r a • (twTi k r *ᵥ y)) := by
      rw [smul_sub, smul_smul, sA_mul_tA, one_smul]
    rw [e, Matrix.mulVec_smul, eucl_smul, norm_sA, one_mul]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨sA k r a • (twT k r *ᵥ y), Submodule.smul_mem _ _ (diag_mulVec_mem_spanA _ a hy), ?_⟩
    rw [hinv, ← Matrix.mulVec_mulVec]
    have e : twTi k r *ᵥ (fvec k r z a - sA k r a • (twT k r *ᵥ y)) = sA k r a • (fvec k r z a - y) := by
      rw [Matrix.mulVec_sub, twTi_mulVec_fvec hz, Matrix.mulVec_smul, Matrix.mulVec_mulVec, twTi_mul_twT,
        Matrix.one_mulVec, smul_sub]
    rw [e, Matrix.mulVec_smul, eucl_smul, norm_sA, one_mul]
end Formalism.MainNotions.S.Pv.Mom
