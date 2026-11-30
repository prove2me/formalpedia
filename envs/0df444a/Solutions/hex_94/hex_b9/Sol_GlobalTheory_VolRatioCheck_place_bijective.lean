-- Prove2me | solution 1 for GlobalTheory.VolRatioCheck.place_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:59:15.209131+00:00
-- url     : https://prove2.me/submissions/12464630-c82b-49bf-800f-12b0a7e0f611

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Theorems.hex_0d.hex_33.Thm_GlobalTheory_VolRatioCheck_place_injective
import Theorems.hex_de.hex_ab.Thm_Formalism_BasicNotions_factCardPsi
import Theorems.hex_3e.hex_19.Thm_Formalism_MainNotions_StandardLattice_fDeg_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open GlobalTheory GlobalTheory.VolRatioCheck
namespace GlobalTheory.VolRatioCheck
theorem _root_.solution (D : D7) :
    Function.Bijective fun ρ : D.what₂.Tau => InfinitePlace.mk (embOf D ρ) := by
  have h1 : Nat.card D.what₂.Tau = D.R.f := by
    rw [Nat.card_congr D.eTau]; exact (factCardPsi D.R D.host).1
  have h2 : Nat.card (InfinitePlace D.host.E) = D.R.f := by
    rw [Nat.card_eq_fintype_card]; exact fDeg_host D
  exact (place_injective D).bijective_of_nat_card_le (by omega)
end GlobalTheory.VolRatioCheck
