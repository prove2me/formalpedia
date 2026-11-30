-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.prod_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:35:02.188383+00:00
-- url     : https://prove2.me/submissions/72061f0c-6dba-442f-8fa2-a9f163dd6d3c

import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι) (hu : u ∈ s) (f g : ι → ℝ) (K : ℝ)
    (hg : ∀ l, 0 ≤ g l) (hfg : ∀ l ∈ s, l ≠ u → f l = g l) (hK : f u ≤ K * g u) :
    ∏ l ∈ s, f l ≤ K * ∏ l ∈ s, g l := by
  rw [← Finset.mul_prod_erase s f hu, ← Finset.mul_prod_erase s g hu]
  have e : ∏ l ∈ s.erase u, f l = ∏ l ∈ s.erase u, g l :=
    Finset.prod_congr rfl fun l hl => hfg l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
  rw [e]
  have hP : 0 ≤ ∏ l ∈ s.erase u, g l := Finset.prod_nonneg fun l _ => hg l
  calc f u * ∏ l ∈ s.erase u, g l ≤ (K * g u) * ∏ l ∈ s.erase u, g l := mul_le_mul_of_nonneg_right hK hP
    _ = K * (g u * ∏ l ∈ s.erase u, g l) := by ring
end Formalism.MainNotions.G.SymmetricFormBlocks
