-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.theorem_five_arbitrary_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:52.029539+00:00
-- url     : https://prove2.me/submissions/bb4fb91d-ac28-4382-8a35-2fcb37abc79f

import Definitions.hex_46.hex_d9.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_SplittingTheoremArbitraryGroup
import Definitions.hex_42.hex_97.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SplitF
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Theorems.hex_6b.hex_98.Thm_Formalism_RepresentationBoundsCohomology_SF_absDisplayAll_of
import Theorems.hex_9b.hex_c0.Thm_Formalism_RepresentationBoundsCohomology_SF_absDisplaySplit2_of
import Theorems.hex_5e.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_SF_deltaO_eq
import Theorems.hex_ca.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_SF_rr_act
import Theorems.hex_d5.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_chain_from_primitive_data
import Theorems.hex_0b.hex_e5.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_deltaBc
import Theorems.hex_50.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_deltaO_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.ringDataObjects
set_option maxHeartbeats 4000000
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : SplittingTheoremArbitraryGroup := by
  intro ℓ _ O _ _ _ _ X _ T d _ _ G _ r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  obtain ⟨eB, e₁, s, hAB, hall⟩ := chain_from_primitive_data O X T d G r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  refine ⟨eB, e₁, s, hAB, ?_⟩
  intro O' _ _ _ _ _ _ e he hspl
  obtain ⟨D, hD, ⟨i1, i2, i3, i4, i5, hT, hFree⟩, hv⟩ := hall O' e he hspl
  obtain ⟨hd1, hd2⟩ := deltaBc O O' e he
  refine ⟨D, hD, hd2 ℓ, (hd1 X d G t bl T r π χ₁ ε g₀ eB e₁ s D hD).2, i1, i2, i3, i4, i5, ?_⟩
  intro _ Z
  have hδO := deltaO_eq hD
  have hrr := rr_act hD
  exact ⟨absDisplayAll_of ℓ O' X D.X' Z D.p d D.R' D.T' G D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr (hv Z).symm,
    absDisplaySplit2_of ℓ O' X D.X' Z D.p d D.R' D.T' G D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr (hv Z).symm⟩
end Formalism.RepresentationBoundsCohomology.SF
