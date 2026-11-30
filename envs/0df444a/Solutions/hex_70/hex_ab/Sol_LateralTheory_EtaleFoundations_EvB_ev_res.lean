-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EvB.ev_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:35:01.783453+00:00
-- url     : https://prove2.me/submissions/c6b2714c-fe29-4f04-943c-bde28639a9df

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_c3.hex_4d.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalBasicPropertiesHold
import Theorems.hex_dd.hex_4e.Thm_LateralTheory_EtaleFoundations_EvB_sec_nat
import Theorems.hex_2b.hex_16.Thm_LateralTheory_EtaleFoundations_EvB_freeGen_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvB
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.EvB
theorem _root_.solution {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) p s h (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E p U) :
    Sec.res g (ev α p s h U x) = ev α p s h V (x.res g) := by
  have := sec_nat ((chainsXIso R E p).inv ≫ α.v _ _ h) g (freeGen R _ U x)
  rw [freeGen_res] at this
  exact this
end LateralTheory.EtaleFoundations.EvB
