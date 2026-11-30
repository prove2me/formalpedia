-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.exists_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:34:45.922045+00:00
-- url     : https://prove2.me/submissions/d0c08546-6b01-4796-97fb-b2d004bdd370

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
omit H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (p : HeightOneSpectrum (𝓞 F)) (hδ : δ p ≠ 0) :
    ∃ c : F, valuation (A p).Fp ((A p).ιF c) = valuation (A p).Fp (δ p) := by
  have := (A p).lf
  have hv0 : valuation (A p).Fp (δ p) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  have hs : {y | valuation (A p).Fp (y - δ p) < valuation (A p).Fp (δ p)} ∈ nhds (δ p) := by
    rw [IsValuativeTopology.mem_nhds_iff]
    refine ⟨Units.mk0 _ hv0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    show valuation (A p).Fp (δ p + z - δ p) < valuation (A p).Fp (δ p)
    rw [add_sub_cancel_left]
    exact hz
  obtain ⟨c, hc⟩ := (A p).dense.mem_nhds hs
  exact ⟨c, Valuation.map_eq_of_sub_lt _ hc⟩
end Formalism.MainNotions.BridgeLemma
