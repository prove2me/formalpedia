-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.int_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:55.583322+00:00
-- url     : https://prove2.me/submissions/9a9961e4-6c5d-425c-973f-9aafc1d099de

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_1a.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_mem_iff_forall_atP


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
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (z : E) (h : ∀ p, (A p).ιE z ∈ (A p).O) : ∃ z' : 𝓞 E, (z' : E) = z := by
  have : z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) :=
    (mem_iff_forall_atP (F := F) 1 z).2 (fun p => (int_iff (A p) H.hinv H.hfix z).1 (h p))
  exact (FractionalIdeal.mem_one_iff _).1 this
end Formalism.MainNotions.BridgeLemma
