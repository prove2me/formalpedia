-- Prove2me | solution 1 for PositivityTheory.HtPt.Mj.res_hopf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:52:10.741864+00:00
-- url     : https://prove2.me/submissions/d4b94dc0-ddef-40c9-a3f5-86626e9416b1

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
import Theorems.hex_a4.hex_26.Thm_PositivityTheory_HtPt_Mj_mul_mem_pspan
import Theorems.hex_d1.hex_a5.Thm_PositivityTheory_HtPt_Mj_pspan_comp
import Theorems.hex_03.hex_ed.Thm_PositivityTheory_HtPt_Mj_resMap_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
variable {T H : Type} [CommGroup T] [CommGroup H]
namespace PositivityTheory.HtPt.Mj
theorem _root_.solution {ι : H →* T} (hι : Function.Injective ι) {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    (hp : Module.Projective R (resOrder ι A)) : IsHopfOrder (resOrder ι A) := by
  have := hA.finite
  refine ⟨Module.Finite.of_surjective _ (resMap_surjective ι A), hp, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, h⟩ := hA.full
    refine ⟨d, hd, fun f => ⟨_, h (Function.extend ι f 0), ?_⟩⟩
    funext x
    change d * Function.extend ι f 0 (ι x) = d * f x
    rw [hι.extend_apply]
  · rintro _ ⟨f, hf, rfl⟩
    have := pspan_comp (prodSpan (resOrder ι A)) (fun z : H × H => (ι z.1, ι z.2))
      (fun a ha b hb => mul_mem_pspan (res_mem ι ha) (res_mem ι hb)) (hA.comul f hf)
    simp only [← map_mul] at this
    exact this
  · rintro _ ⟨f, hf, rfl⟩
    have := res_mem ι (hA.inv f hf)
    simp only [← map_inv] at this
    exact this
end PositivityTheory.HtPt.Mj
