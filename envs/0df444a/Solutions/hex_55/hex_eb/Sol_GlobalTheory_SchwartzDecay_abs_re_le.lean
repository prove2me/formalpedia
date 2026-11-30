-- Prove2me | solution 1 for GlobalTheory.SchwartzDecay.abs_re_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:44.218924+00:00
-- url     : https://prove2.me/submissions/0674b3ce-f9eb-4e5c-99a7-37968f101c44

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Theorems.hex_ae.hex_d2.Thm_GlobalTheory_SchwartzDecay_norm_le_mixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
open GlobalTheory GlobalTheory.SchwartzDecay
open NumberField.InfinitePlace.Completion
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SchwartzDecay
theorem _root_.solution (x : Ainf F) (v : InfinitePlace F) :
    |re x v| ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F x‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [(isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) (x v)]
  exact norm_le_mixed x v
end GlobalTheory.SchwartzDecay
