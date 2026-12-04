-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.galois_theorem_primitive_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:38:30.331915+00:00
-- url     : https://prove2.me/submissions/9e29b6eb-4066-43a7-9dbd-65bc96028747

import Definitions.hex_13.hex_f8.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_54.hex_43.Thm_Formalism_RepresentationBoundsCohomology_SF_blk_act
import Theorems.hex_32.hex_1b.Thm_Formalism_RepresentationBoundsCohomology_SF_blk_scalar
import Theorems.hex_5e.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_SF_deltaO_eq
import Theorems.hex_a2.hex_ce.Thm_Formalism_RepresentationBoundsCohomology_SF_idempotent_rank_one_at_point
import Theorems.hex_46.hex_cc.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplay2_of
import Theorems.hex_f2.hex_36.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayAll2_of
import Theorems.hex_9c.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayAllWA_of
import Theorems.hex_ca.hex_99.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayWA_of
import Theorems.hex_ca.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_SF_rr_act
import Theorems.hex_a2.hex_eb.Thm_Formalism_RepresentationBoundsCohomology_SF_scalar_action_on_block
import Theorems.hex_bd.hex_73.Thm_Formalism_RepresentationBoundsCohomology_SF_surjection_of_rank_one_idempotent
import Theorems.hex_0a.hex_15.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bridge
import Theorems.hex_d5.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_chain_from_primitive_data
import Theorems.hex_0b.hex_e5.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_deltaBc
import Theorems.hex_50.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_deltaO_eq
import Theorems.hex_ac.hex_71.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_stageC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
set_option maxHeartbeats 4000000
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : GaloisTheoremPrimitiveData := by
  intro ℓ _ O _ _ _ _ X _ T d _ _ Ek Ω _ _ _ _ _ r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  obtain ⟨eB, e₁, s, hAB, hall⟩ := chain_from_primitive_data O X T d (Ω ≃ₐ[Ek] Ω) r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  refine ⟨eB, e₁, s, hAB, ?_⟩
  intro O' _ _ _ _ _ _ e he hspl
  obtain ⟨D, hD, ⟨i1, i2, i3, i4, i5, hT, hFree⟩, hv⟩ := hall O' e he hspl
  obtain ⟨hP, hA, -, -, -⟩ := hyp
  obtain ⟨hI, ⟨m, jj, a, hja, hs⟩, hsep⟩ := hAB
  obtain ⟨b1, b2, b3, b4⟩ := bridge O X T d (Ω ≃ₐ[Ek] Ω) r π eB hI.1 hI.2.2.1 m jj a hja (ϖ ^ L)
  rw [← hs] at b1 b2 b3 b4
  obtain ⟨cP, -, cI, -, -⟩ := stageC O O' e he X T d (Ω ≃ₐ[Ek] Ω) r π t bl χ₁ ε hP hA eB e₁ hI g₀ s b1 b2 b3 b4
    hsep hspl
  obtain ⟨hd1, hd2⟩ := deltaBc O O' e he
  have hT' := hT
  obtain ⟨-, -, -, -, hee, -, -, -, hsurj, -, hcard1, -, -, -, -, -, -, hOne0⟩ := hT'
  obtain ⟨-, -, p3, -⟩ := hOne0
  refine ⟨D, hD, hd2 ℓ, (hd1 X d (Ω ≃ₐ[Ek] Ω) t bl T r π χ₁ ε g₀ eB e₁ s D hD).2,
    surjection_of_rank_one_idempotent O' D.R' _ (D.ρk 0).toRingHom D.e₁ (hsurj 0) hee (idempotent_rank_one_at_point cI hD),
    scalar_action_on_block O' D.R' _ D.E D.δO p3 (blk_scalar D _ (hcard1 _ (by
      intro h
      have := congrArg Fin.val h
      simp at this))), i1, i2, i3, i4, i5, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ Z
  have hδO := deltaO_eq hD
  have hrr := rr_act hD
  have hba := blk_act cP hD
  exact ⟨realDisplay2_of ℓ O' X D.X' Z D.p d D.R' D.T' Ek Ω D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr hba (hv Z).symm,
    realDisplayWA_of ℓ O' X D.X' Z D.p d D.R' D.T' Ek Ω D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr hba (hv Z).symm,
    realDisplayAll2_of ℓ O' X D.X' Z D.p d D.R' D.T' Ek Ω D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr hba (hv Z).symm,
    realDisplayAllWA_of ℓ O' X D.X' Z D.p d D.R' D.T' Ek Ω D.r D.χ D.E D.e₁ D.δ t ht bl D.ρk D.δO
      (bcChar O' ε) g₀ _ (bcT O' T) D.T' D.q D.b D.π' D.ρπ D.sE D.tE D.rr (bcChar O' χ₁ g₀) hT (hFree Z) rfl hδO
      hrr hba (hv Z).symm⟩
end Formalism.RepresentationBoundsCohomology.SF
