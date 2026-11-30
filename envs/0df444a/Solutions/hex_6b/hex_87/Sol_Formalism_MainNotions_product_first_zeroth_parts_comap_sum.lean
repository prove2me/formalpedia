-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.comap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:58:21.940666+00:00
-- url     : https://prove2.me/submissions/d5933f17-3ffb-4f8d-8308-4e17c79b31bc

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7) (u : D.what₂.Word)
variable {ι : Type} [Fintype ι]
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {α : Type} (v : ι → (α →₀ ℕ)) (τ : ι) :
    (∑ σ, (v σ).mapDomain (Prod.mk σ)).comapDomain (Prod.mk τ) (Prod.mk_right_injective τ).injOn = v τ := by
  ext a
  rw [Finsupp.comapDomain_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single τ]
  · exact Finsupp.mapDomain_apply (Prod.mk_right_injective τ) _ a
  · intro b _ hb
    apply Finsupp.mapDomain_notin_range
    rintro ⟨y, hy⟩
    exact hb (congrArg Prod.fst hy)
  · intro h; exact absurd (Finset.mem_univ τ) h
end Formalism.MainNotions.product_first_zeroth_parts
