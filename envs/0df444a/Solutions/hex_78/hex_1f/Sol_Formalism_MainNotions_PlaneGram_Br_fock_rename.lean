-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.fock_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:54.052652+00:00
-- url     : https://prove2.me/submissions/95faa9f5-5a6c-4c99-b429-f44447446645

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_96.hex_07.Thm_Formalism_MainNotions_PlaneGram_Br_fact_mapDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {K : Type} [Field K] {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
include hf
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (F G : MvPolynomial σ K) : fock (rename f F) (rename f G) = fock F G := by
  classical
  unfold fock
  rw [support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [coeff_rename_mapDomain f hf, coeff_rename_mapDomain f hf, fact_mapDomain f hf]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective hf h
end Formalism.MainNotions.PlaneGram.Br
