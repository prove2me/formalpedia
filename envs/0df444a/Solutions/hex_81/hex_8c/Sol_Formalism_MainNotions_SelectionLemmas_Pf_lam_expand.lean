-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.lam_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:01:47.627947+00:00
-- url     : https://prove2.me/submissions/140f80e7-70b2-4b1e-bc0f-0e596a54ec07

import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Definitions.hex_2b.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamProdMonomial
import Theorems.hex_90.hex_1a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_prod_monomial
import Theorems.hex_9c.hex_3f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_aeval_pow_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {F : Type} [Field F] {σ τ : Type} {J : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (g : Fin J → σ → τ) (e : Fin J → σ → ℕ) (y : Fin J → MvPolynomial σ R) :
    ∏ j, lam_ph g e j (y j) = ∑ m ∈ Fintype.piFinset (fun j => (y j).support),
      monomial (∑ j, imgMon (g j) (e j) (m j)) (∏ j, coeff (m j) (y j)) := by
  classical
  have h : ∀ j, lam_ph g e j (y j) = ∑ m ∈ (y j).support, monomial (imgMon (g j) (e j) m) (coeff m (y j)) := by
    intro j
    conv_lhs => rw [(y j).as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => aeval_pow_monomial _ _ _ _
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun m _ => lam_prod_monomial _ _ _
end Formalism.MainNotions.SelectionLemmas.Pf
