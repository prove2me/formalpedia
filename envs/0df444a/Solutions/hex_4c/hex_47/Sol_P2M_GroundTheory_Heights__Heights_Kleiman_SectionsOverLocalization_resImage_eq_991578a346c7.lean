-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resImage_eq_991578a346c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:50.415419+00:00
-- url     : https://prove2.me/submissions/18e1a8c9-a095-41d4-bee8-0a430d6a0544

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Theorems.hex_f8.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_eq_48eecaa66085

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn)
noncomputable section
variable {S : Type*} [CommRing S] {Ω : Type*} [Field Ω] [Algebra S Ω] {K : Type} {ι : K → Type}
  (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [hp : p.IsPrime]
open IndefiniteRowSideFullHecke.Kleiman2 (ResField residue resImage)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (z : Subring Ω) (hz : z ≤ locIn (chartRingOver S y c) p) :
    resImage S y c p z = {v | ∃ u : locIn (chartRingOver S y c) p, (u : Ω) ∈ z ∧ v = resMap y c p u} := by
  ext v
  constructor
  · rintro ⟨a, b, hb, habz, rfl⟩
    exact ⟨⟨_, hz habz⟩, habz, (resMap_eq y c p _ hb rfl).symm⟩
  · rintro ⟨u, huz, rfl⟩
    obtain ⟨a, b, hb, hu⟩ := exists_rep y c p u
    exact ⟨a, b, hb, hu ▸ huz, resMap_eq y c p u hb hu⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
