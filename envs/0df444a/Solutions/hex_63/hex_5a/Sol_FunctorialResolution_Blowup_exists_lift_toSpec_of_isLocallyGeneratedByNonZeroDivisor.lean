-- Prove2me | solution 1 for FunctorialResolution.Blowup.exists_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:11:25.495879+00:00
-- url     : https://prove2.me/submissions/2b5e164f-69fc-4696-a3b2-20bde5cf6cb4

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_97.hex_40.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversalLift
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Theorems.hex_03.hex_33.Thm_FunctorialResolution_Blowup_exists_local_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor
import Theorems.hex_e2.hex_eb.Thm_FunctorialResolution_Blowup_IsLocallyGeneratedByNonZeroDivisor_comap_of_isOpenImmersion
import Theorems.hex_df.hex_b3.Thm_FunctorialResolution_Blowup_affineBlowup_hom_ext
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
namespace FunctorialResolution.Blowup
theorem _root_.solution {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R))
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap g)) :
    ∃ h : W ⟶ affineBlowup I, h ≫ AffineBlowup.toSpec I = g := by
  choose U hU h hh using fun w => exists_local_lift_toSpec_of_isLocallyGeneratedByNonZeroDivisor I g hcart w
  have hcompat : ∀ x y : ↥W,
      Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x
        = Limits.pullback.snd ((U x).ι) ((U y).ι) ≫ h y := by
    intro x y
    refine affineBlowup_hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hh x, hh y, ← Category.assoc, ← Category.assoc,
        Limits.pullback.condition]
    · have h1 : (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ h x) ≫ AffineBlowup.toSpec I
          = (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g := by
        rw [Category.assoc, hh x, ← Category.assoc]
      have h2 : (specIdealSheaf I).comap
            ((Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) ≫ g)
          = ((specIdealSheaf I).comap g).comap
              (Limits.pullback.fst ((U x).ι) ((U y).ι) ≫ (U x).ι) := by
        simp [Scheme.IdealSheafData.comap_comp]
      rw [h1, h2]
      exact IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hcart _
  refine ⟨(openCoverOfForallMem U hU).glueMorphisms h (fun x y => hcompat x y), ?_⟩
  refine (openCoverOfForallMem U hU).hom_ext _ _ fun x => ?_
  rw [← Category.assoc, (openCoverOfForallMem U hU).ι_glueMorphisms h (fun x y => hcompat x y) x]
  exact hh x
end FunctorialResolution.Blowup
