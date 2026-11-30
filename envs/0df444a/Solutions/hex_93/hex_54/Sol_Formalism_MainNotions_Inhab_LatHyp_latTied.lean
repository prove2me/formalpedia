-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.LatHyp.latTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:51.544744+00:00
-- url     : https://prove2.me/submissions/6332e799-e187-436b-8ef2-26d6779af3f8

import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_d8.hex_96.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesLat
import Theorems.hex_16.hex_60.Thm_Formalism_MainNotions_Inhab_tau_top_places_iff
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.MainNotions.Inhab.LatHyp
variable {D : D7} {hT : GatTies D} {L : SizeData₂ D} {X : G.Inst D L} (H : LatHyp hT X)
namespace Formalism.MainNotions.Inhab.LatHyp
theorem _root_.solution
    (hf : ∀ j ∈ SizeData₂.lifts D, ∀ (τ : D.what₂.Tau) (z : Bool × G.HH D),
      (D.eTau τ : D.R.GG) = G.plGG D z → G.fill X (G.bL L) j z = wj D j τ) :
    G.LatTied hT X H.latInst := by
  intro u w hg
  refine ⟨rfl, rfl, H.c_le, H.r_eq u w hg, H.inj u w hg, fun v s t ht => ⟨fun hs => ?_, fun j hj => ?_⟩,
    fun t0 ht0 => ⟨H.n_eq u w hg t0 ht0, fun s => ?_⟩⟩
  · have h1 : D.R.tau2 t ∈ D.host.topPlaces := ht ▸ (Finset.mem_filter.1 hs).2
    rw [← plGG_true, plGG_top_iff] at h1
    exact Bool.noConfusion h1.1
  · show ((H.wZ (hT.gat_pos u w hg ⟨v, s⟩) j : ℤ) : ℝ) = _
    rw [H.wZ_eq _ j hj]
    unfold G.fillG
    rw [hf j hj (hT.gat_pos u w hg ⟨v, s⟩) (true, t) (by rw [ht, plGG_true])]
  have hp := H.pos u w hg t0 ht0 s
  have hmem : s ∈ (H.latInst.Fl u w hg).TT (H.latInst.vOf u w hg t0) ↔
      t0 + s.val • G.hP D (D.what₂.places.resChar w) ∈ D.host.TT := by
    rw [← tau_top_places_iff, ← hp]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨hp, hmem, fun _ => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · exact congrArg (G.aL L) (coordinate_of_first_embedding D _ _ hp)
  · exact congrArg (G.bL L) (coordinate_of_first_embedding D _ _ hp)
  · show ((H.wZ (hT.gat_pos u w hg ⟨H.vOf u w hg t0, s⟩) j : ℤ) : ℝ) = _
    rw [H.wZ_eq _ j hj]
    unfold G.fillG
    rw [hf j hj (hT.gat_pos u w hg ⟨H.vOf u w hg t0, s⟩) (false, _) (by rw [hp, plGG_false])]
end Formalism.MainNotions.Inhab.LatHyp
