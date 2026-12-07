-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParCocompact.levi_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:45.333193+00:00
-- url     : https://prove2.me/submissions/0c776d39-23f3-44ee-9644-b6798bdcd9f8

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Definitions.hex_55.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecompositionStatement
import Definitions.hex_1d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviNormalizesUnipotentTerStatement
import Definitions.hex_6b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviParabolicIntersectionClosedStatement
import Definitions.hex_09.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalCommutesProjectionFamilyStatement
import Definitions.hex_cc.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLeviMinimalOfCommutesProjectionsStatement
import Definitions.hex_81.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviMinimalIdeleHermitianBoundStatement
import Definitions.hex_5d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJointStatement
import Definitions.hex_d6.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropicStatement
import Definitions.hex_26.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantClosedSubgroupCompactQuotientStatement
import Definitions.hex_9b.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicRationalCompact
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_88.hex_b4.Thm_GlobalTheory_T_commutant_closed_subgroup_compact_quotient
import Theorems.hex_84.hex_11.Thm_GlobalTheory_T_hermitian_family_anisotropic_joint
import Theorems.hex_20.hex_77.Thm_GlobalTheory_T_idele_bound_of_joint_anisotropic
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_T_levi_minimal_commutes_projection_family
import Theorems.hex_b8.hex_5e.Thm_GlobalTheory_T_levi_minimal_idele_hermitian_bound
import Theorems.hex_c2.hex_df.Thm_GlobalTheory_T_levi_parabolic_intersection_closed
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_T_mem_levi_minimal_of_commutes_projections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact
namespace GlobalTheory.CompanionTheory.ParCocompact
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∃ C : Set (GAd σ J), IsCompact C ∧ C ⊆ leviMin σ J X Y ∩ minParOne σ J X ∧ ∀ m ∈ leviMin σ J X Y, m ∈ minParOne σ J X → ∃ δ ∈ ratPts σ J, δ ∈ leviMin σ J X Y ∧ ∃ c ∈ C, m = δ * c := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW
  obtain ⟨L, hL, hLc⟩ := GlobalTheory.T.levi_parabolic_intersection_closed F E σ h n J hJ r X Y hW
  have hmem : ∀ g, g ∈ L ↔ g ∈ leviMin σ J X Y ∧ g ∈ minParOne σ J X := fun g => by
    rw [← SetLike.mem_coe, hL]; rfl
  obtain ⟨ε, hε, hh⟩ := GlobalTheory.T.idele_bound_of_joint_anisotropic F E σ h n J hJ _ (hermFam σ J X Y) (L : Set (GAd σ J))
    (GlobalTheory.T.hermitian_family_anisotropic_joint F E σ h n J hJ r X Y hW)
    (fun g hg j => GlobalTheory.T.levi_minimal_idele_hermitian_bound F E σ h n J hJ r X Y hW g ((hmem g).1 hg).1 ((hmem g).1 hg).2 j)
  obtain ⟨Ω, hΩ, hsub, hred⟩ := GlobalTheory.T.commutant_closed_subgroup_compact_quotient F E σ h n J hJ _ (projFam σ J X Y) L hLc
    (fun g hg k => GlobalTheory.T.levi_minimal_commutes_projection_family F E σ h n J hJ r X Y hW g ((hmem g).1 hg).1 k) ⟨ε, hε, hh⟩
    (fun γ hγ hc => (hmem γ).2 (GlobalTheory.T.mem_levi_minimal_of_commutes_projections F E σ h n J hJ r X Y hW γ hγ hc))
  refine ⟨Ω, hΩ, fun c hc => (hmem c).1 (hsub hc), fun m hm hm1 => ?_⟩
  obtain ⟨δ, hδ, hδL, hd⟩ := hred m ((hmem m).2 ⟨hm, hm1⟩)
  exact ⟨δ, hδ, ((hmem δ).1 hδL).1, _, hd, by group⟩
end GlobalTheory.CompanionTheory.ParCocompact
