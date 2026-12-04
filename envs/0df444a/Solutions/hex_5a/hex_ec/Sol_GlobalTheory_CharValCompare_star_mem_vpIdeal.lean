-- Prove2me | solution 1 for GlobalTheory.CharValCompare.star_mem_vpIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:04:45.994893+00:00
-- url     : https://prove2.me/submissions/e1fb75c4-2ef5-4c01-add3-487f3889d446

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_d5.hex_b2.Thm_GlobalTheory_CharValCompare_mem_vpIdeal
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.CharValCompare
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {x : E} (h : x ∈ CharacterValuation.vpIdeal P) : star x ∈ CharacterValuation.vpIdeal (conjPrime₂ P) := by
  rw [mem_vpIdeal] at h ⊢
  intro y hy
  rw [conjP_conjP] at hy
  obtain ⟨z, hz, e⟩ := h (cO E y) (by rwa [mem_conjP, cO_cO])
  refine ⟨cO E z, by rwa [mem_conjP, cO_cO], ?_⟩
  rw [algebraMap_cO, e, star_mul', algebraMap_cO, star_star]
end GlobalTheory.CharValCompare
