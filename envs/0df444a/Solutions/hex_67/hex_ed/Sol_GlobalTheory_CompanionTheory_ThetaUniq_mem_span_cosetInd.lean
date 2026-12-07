-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.mem_span_cosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:14.786048+00:00
-- url     : https://prove2.me/submissions/ed9c92de-03e7-494e-9787-03c2fb47a0cc

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Theorems.hex_38.hex_55.Thm_GlobalTheory_CompanionTheory_ThetaUniq_levelSub_isOpen
import Theorems.hex_23.hex_a0.Thm_GlobalTheory_CompanionTheory_ThetaUniq_cosetInd_eq
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_CompanionTheory_ThetaUniq_levelSub_basis
import Theorems.hex_5c.hex_21.Thm_GlobalTheory_CompanionTheory_ThetaUniq_levelSub_anti
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_exists_eq_algebraMap_add_nsmul
import Theorems.hex_04.hex_15.Thm_GroundTheory_Automorphic_GJMatrix_cosetInd_apply
import Theorems.hex_07.hex_1e.Thm_GroundTheory_Automorphic_GJMatrix_exists_eq_sum_cosetInd
import Theorems.hex_a6.hex_c9.Thm_GroundTheory_Automorphic_GJMatrix_exists_mem_forall_add_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∀ g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F), ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N → g ∈ Submodule.span ℂ (Set.range fun d : κ → F => cosetInd F N d) := by
  intro F _ _ κ _ g hg
  obtain ⟨H, ⟨N₀, hN₀, rfl⟩, hinv⟩ := GroundTheory.Automorphic.GJMatrix.exists_mem_forall_add_eq
    (𝓗 := {H | ∃ N : ℕ, 0 < N ∧ H = levelSub F κ N})
    (by rintro _ ⟨N, hN, rfl⟩; exact levelSub_isOpen F κ hN)
    (fun W hW => by
      obtain ⟨N, hN, h⟩ := levelSub_basis F κ W hW
      exact ⟨_, ⟨N, hN, rfl⟩, h⟩) hg.1 hg.2
  refine ⟨N₀, hN₀, fun N hN hd => ?_⟩
  obtain ⟨s, hs⟩ := GroundTheory.Automorphic.GJMatrix.exists_eq_sum_cosetInd (levelSub_isOpen F κ hN) hg.2
    fun x h hh => hinv x h (levelSub_anti F κ hd hh)
  rw [hs]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  choose d u hu e using fun i => GlobalTheory.AdLat.exists_eq_algebraMap_add_nsmul F N hN (a i)
  refine ⟨d, ?_⟩
  show cosetInd F N d = _
  rw [cosetInd_eq]
  funext x
  rw [GroundTheory.Automorphic.GJMatrix.cosetInd_apply, GroundTheory.Automorphic.GJMatrix.cosetInd_apply]
  have hm : a - (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (d i)) ∈ levelSub F κ N := fun i =>
    ⟨u i, hu i, by rw [Pi.sub_apply, e i, add_sub_cancel_left]⟩
  refine if_congr ?_ rfl rfl
  have e2 : x - a = (x - fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (d i)) -
      (a - fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (d i)) := by abel
  constructor
  · intro h
    rw [e2]
    exact sub_mem h hm
  · intro h
    have h3 := add_mem h hm
    rwa [sub_add_sub_cancel] at h3
end GlobalTheory.CompanionTheory.ThetaUniq
