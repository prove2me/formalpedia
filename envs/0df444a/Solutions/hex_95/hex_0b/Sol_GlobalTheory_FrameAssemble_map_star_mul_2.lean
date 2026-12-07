-- Prove2me | solution 2 for GlobalTheory.FrameAssemble.map_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:36:40.255486+00:00
-- url     : https://prove2.me/submissions/3e9d6e86-8ba0-4b22-bea6-ec3905cf9813

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cc.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
open GlobalTheory GlobalTheory.FrameAssemble
theorem solution {m k l : Type} [Fintype k] (A : Matrix m k ℂ) (B : Matrix k l ℂ) :
    (A * B).map star = A.map star * B.map star := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
