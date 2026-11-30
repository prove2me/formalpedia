-- Prove2me | solution 1 for GlobalTheory.StdHarm.harmL_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:23.656654+00:00
-- url     : https://prove2.me/submissions/38ddd215-8c58-4df2-90cb-b57cb53a5ce3

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodularStatement
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_StdHarm_symO_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.StdHarm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
variable {H : Host E} {Dw : Datum H} {l : Level H} (c : Coeff l)
namespace GlobalTheory.StdHarm
theorem _root_.solution (n : ℕ) (a : (E →+* ℂ) × ℕ → ℕ) :
    harmL (Dw := Dw) c (⟨stdLat E n⟩ : GenLat E n) a = harmA c a n := by
  ext P
  refine and_congr_right fun _ => ?_
  rw [symO_std]
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]
    exact (coeff m Q).2
  · intro h
    refine mem_range_map_iff_coeffs_subset.2 fun x hx => ?_
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, h m⟩, rfl⟩
end GlobalTheory.StdHarm
