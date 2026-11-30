-- Prove2me | solution 1 for P2M_Formalism_GM_leadingTermLemmas_fk_eq_sum__ccda5f8d9f20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:54:56.781815+00:00
-- url     : https://prove2.me/submissions/31afb9f2-ffad-4bcd-9410-c4e75e86089f

import Definitions.hex_e3.hex_21.Def_Formalism_MahlerMeasure_HasOrder
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
import Theorems.hex_77.hex_07.Thm_Formalism_GM_leadingTermLemmas_fk_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.leadingTermLemmas
open MvPolynomial Finset
variable {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ]
namespace Formalism.GM.leadingTermLemmas
theorem _root_.solution (F G : MvPolynomial σ K) (s : Finset (σ →₀ ℕ)) (h : G.support ⊆ s) :
    fk F G = ∑ m ∈ s, F.coeff m * G.coeff m * wf m := by
  rw [fk_eq_sum F G (F.support ∪ s) Finset.subset_union_left]
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro m _ hm
  rw [notMem_support_iff.mp (fun h' => hm (h h'))]; ring
end Formalism.GM.leadingTermLemmas
