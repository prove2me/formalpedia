-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:51.640757+00:00
-- url     : https://prove2.me/submissions/e42b81a3-cea6-47f3-bdcc-87b6674e4668

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) (x : K) :
    ∃ a b : ℚ, x = a + b * δ := by
  obtain ⟨-, h2, -, h4, h5⟩ := hK
  have hli : LinearIndependent ℚ ![(1 : K), δ] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a ha
    have h6 : ((a ^ 2 : ℚ) : K) = ((-d : ℚ) : K) := by
      rw [← ha] at h5
      simpa [Rat.smul_def] using h5
    have h7 : a ^ 2 = -(d : ℚ) := Rat.cast_injective h6
    have h8 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    nlinarith [sq_nonneg a]
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [h4])
  have hx : x ∈ Submodule.span ℚ (Set.range ![(1 : K), δ]) := hsp ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
  exact ⟨c 0, c 1, by rw [← hc]; simp [Fin.sum_univ_two, Rat.smul_def]⟩
end GlobalTheory.NormLevelCompare
