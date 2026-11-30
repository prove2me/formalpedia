-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__GenericDenseBound_bound_of_emb_b18548034822
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:20.58914+00:00
-- url     : https://prove2.me/submissions/d4feabb6-51cc-4948-82fd-d8e1d74f80d3

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
import Theorems.hex_11.hex_ea.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_exists_seq_emb_2f59cd61450c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
namespace ChowFormHeightComparison₂.GenericDenseBound
theorem _root_.solution {K B Ω : Type} [Field K] [NumberField K] [CommRing B] [IsDomain B] [Algebra.FiniteType ℤ B]
    [Field Ω] [Algebra B Ω] [IsFractionRing B Ω] (ι : K →+* Ω) (a₀ : 𝓞 K →+* B)
    (ha : ∀ c : 𝓞 K, algebraMap B Ω (a₀ c) = ι (c : K)) (x : B →+* ℂ) {J : Type} (r : J → B)
    (F G : (K →+* ℂ) → (J → ℂ) → ℝ) (hF : ∀ σ, Continuous (F σ)) (hG : ∀ σ, Continuous (G σ))
    (h : ∀ ρ : Ω →+* ℂ, F (ρ.comp ι) (fun j => ρ (algebraMap B Ω (r j))) ≤ G (ρ.comp ι) (fun j => ρ (algebraMap B Ω (r j)))) :
    ∃ σ : K →+* ℂ, σ.comp (algebraMap (𝓞 K) K) = x.comp a₀ ∧ F σ (fun j => x (r j)) ≤ G σ (fun j => x (r j)) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨ρ, hρ⟩ := exists_seq_emb (Ω := Ω) x
  obtain ⟨σ, hσ⟩ : ∃ σ : K →+* ℂ, ∃ᶠ m in atTop, (ρ m).comp ι = σ :=
    frequently_exists.1 (Frequently.of_forall fun m => ⟨_, rfl⟩)
  have ht : Tendsto (fun m j => ρ m (algebraMap B Ω (r j))) atTop (𝓝 fun j => x (r j)) :=
    tendsto_pi_nhds.2 fun j => hρ _
  refine ⟨σ, RingHom.ext fun c => ?_, ?_⟩
  · refine tendsto_nhds_unique_of_frequently_eq (tendsto_const_nhds (x := σ (c : K))) (hρ (a₀ c))
      (hσ.mono fun m hm => ?_)
    rw [ha, ← hm]
    rfl
  · refine le_of_tendsto_of_tendsto_of_frequently (((hF σ).tendsto _).comp ht) (((hG σ).tendsto _).comp ht)
      (hσ.mono fun m hm => ?_)
    have := h (ρ m)
    rwa [hm] at this
end ChowFormHeightComparison₂.GenericDenseBound
