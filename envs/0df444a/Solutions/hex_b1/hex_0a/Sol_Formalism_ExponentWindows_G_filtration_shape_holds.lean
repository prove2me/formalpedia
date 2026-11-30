-- Prove2me | solution 1 for Formalism.ExponentWindows.G.filtration_shape_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:32.218559+00:00
-- url     : https://prove2.me/submissions/7ff1770e-9f20-452b-8b30-b486cfe3545f

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a6.hex_86.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e3it
import Theorems.hex_fd.hex_87.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_eq
import Theorems.hex_b9.hex_ed.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_mul
import Theorems.hex_bb.hex_fb.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : FShapeOf := by
  intro O _ B ell j M g hj h3
  obtain ⟨k, rfl⟩ : ∃ k, ell = k + j := ⟨ell - j, by omega⟩
  obtain ⟨u, hu⟩ := E.GoodPlacesAlt.e3it B h3 k
  refine ⟨u ^ M, ?_⟩
  have hA : (⇑B.φ)^[k] ((PowerSeries.X : PowerSeries O) ^ M) = ((⇑B.φ)^[k] PowerSeries.X) ^ M := by
    rw [E.GoodPlacesAlt.it_eq, map_pow]
  have hB : (⇑B.φ)^[k] (∏ s ∈ Finset.range j, B.p s ^ (3 * g)) =
      ∏ s ∈ Finset.range j, B.p (k + s) ^ (3 * g) := by
    rw [E.GoodPlacesAlt.it_eq, map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, ← E.GoodPlacesAlt.it_eq, E.GoodPlacesAlt.it_p, add_comm]
  have h1 : ∏ x ∈ Finset.range k, B.p x ^ ordF (k + j) j B.ℓ M g x =
      (∏ x ∈ Finset.range k, B.p x ^ (B.ℓ - 1)) ^ M := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [ordF, if_pos (by have := Finset.mem_range.1 hx; omega), pow_mul]
  have h2 : ∏ x ∈ Finset.range j, B.p (k + x) ^ ordF (k + j) j B.ℓ M g (k + x) =
      ∏ s ∈ Finset.range j, B.p (k + s) ^ (3 * g) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [ordF, if_neg (by omega)]
  unfold E.Base.ff' E.Base.ff
  rw [Nat.add_sub_cancel, E.GoodPlacesAlt.it_mul, hA, hB, hu, Finset.prod_range_add, h1, h2, Units.val_pow_eq_pow_val]
  ring
end Formalism.ExponentWindows.G
