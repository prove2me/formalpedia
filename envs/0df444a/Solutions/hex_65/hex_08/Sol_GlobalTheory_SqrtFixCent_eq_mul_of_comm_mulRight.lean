-- Prove2me | solution 1 for GlobalTheory.SqrtFixCent.eq_mul_of_comm_mulRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:12:30.986779+00:00
-- url     : https://prove2.me/submissions/681f1ee4-804c-42cd-9851-df9a050106e1

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixSqrtNearOneUltrametric
import Definitions.hex_07.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtFixedNearOneCommutativeCentralizer
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.SqrtFixCent
namespace GlobalTheory.SqrtFixCent
theorem _root_.solution {K A : Type} [Field K] [Ring A] [Algebra K A] (f : Module.End K A)
    (hf : ∀ y : A, LinearMap.mulRight K y * f = f * LinearMap.mulRight K y) (y : A) :
    f y = f 1 * y := by
  have h := congrArg (fun g : Module.End K A => g 1) (hf y)
  change f 1 * y = f (1 * y) at h
  rw [one_mul] at h
  exact h.symm
end GlobalTheory.SqrtFixCent
