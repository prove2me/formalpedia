-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:32.859155+00:00
-- url     : https://prove2.me/submissions/39ce2230-cf3a-436c-b460-80e11c53dec8

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_61.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_secs_eq_secOver_b8b2b783d771
import Theorems.hex_28.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) (D : Kleiman.AmpleData S x Q)
    (hfin : ∀ j, D.h j ≠ 0 → ∃ (r : ℕ) (b : Fin r → Ω),
      (∀ l, b l ∈ IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j) ∧
        (IndefiniteRowSideFullHecke.Kleiman2.preimRing S (graphVec x s) D.h j : Set Ω) ⊆
          Submodule.span (Kleiman.ampleBase (S := S) D.h j) (Set.range b)) :
    IndefiniteRowSideFullHecke.Kleiman2.IsAmpleByFiniteMap S (graphVec x s) (graphDeg n) :=
  ⟨D.m, D.r + 1, D.h, D.m_pos, fun l => by rw [← pow_secs_eq_secOver Q n s hgen]; exact D.mem_secs l,
    generatesOver_graph Q n s hgen D, hfin⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
