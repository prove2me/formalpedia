-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwSecLocPf.loc_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:41:53.507972+00:00
-- url     : https://prove2.me/submissions/0e53a563-7f0a-4b75-bdc2-e44258390bdc

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwSecLocPf
namespace LateralTheory.EtaleFoundations.TwSecLocPf
theorem _root_.solution {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P) (hQ : Loc U Q) :
    Loc U fun V g => P V g ∧ Q V g := by
  obtain ⟨S, hS, hS'⟩ := hP
  obtain ⟨T, hT, hT'⟩ := hQ
  exact ⟨S ⊓ T, Scheme.etaleTopology.intersection_covering hS hT, fun V g hg => ⟨hS' V g hg.1, hT' V g hg.2⟩⟩
end LateralTheory.EtaleFoundations.TwSecLocPf
