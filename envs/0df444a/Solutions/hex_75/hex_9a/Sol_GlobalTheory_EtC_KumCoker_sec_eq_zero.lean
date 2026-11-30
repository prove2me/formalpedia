-- Prove2me | solution 1 for GlobalTheory.EtC.KumCoker.sec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:54:58.359262+00:00
-- url     : https://prove2.me/submissions/27a1499d-d7bb-4553-86e1-1c4794a0da9b

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerCokernelToMultiplicativeGroupBijective
import Theorems.hex_20.hex_e1.Thm_GlobalTheory_EtC_KumCoker_isSheaf_forget
import Theorems.hex_62.hex_18.Thm_GlobalTheory_EtC_KumCoker_sec_res_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumCoker
namespace GlobalTheory.EtC.KumCoker
theorem _root_.solution {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (x : Sec F U)
    (h : Loc U fun _ g => Sec.res g x = 0) : x = 0 := by
  obtain ⟨S, hS, hP⟩ := h
  refine ((isSheaf_forget F) S hS).isSeparatedFor.ext (fun V g hg => ?_)
  change Sec.res g x = Sec.res g 0
  rw [hP V g hg, sec_res_zero]
end GlobalTheory.EtC.KumCoker
