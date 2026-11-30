-- Prove2me | solution 1 for Formalism.EigenvalueLevelCeiling.localConditionsWeighted_trivial_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:51:58.944328+00:00
-- url     : https://prove2.me/submissions/8d1555fa-e4ed-4b44-ba5c-3a34a207cb90

import Definitions.hex_37.hex_c1.Def_Formalism_MirabolicMackeyTheory_LocalConditionsWeighted
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_1c.hex_f4.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LocalConditionsGlobalForm
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_45.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_GlobalBoundRefinements
import Theorems.hex_ea.hex_2c.Thm_Formalism_EigenvalueLevelCeiling_eig_trivial
import Theorems.hex_51.hex_e5.Thm_Formalism_EigenvalueLevelCeiling_map_id_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.EigenvalueLevelCeiling
open Formalism.DivisionValues
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.EigenvalueLevelCeiling
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) :
    ∀ (d : ℕ) (φ : (Fin d → K) →ₗ[K] K), Function.Injective φ →
    LinearMap.range φ = eig (1 : Representation K Unit K) ⊤ (fun _ => (1 : 𝓞 K)) ⊓ ⊤ →
    ∀ (Mj Tj : Submodule (𝓞 K) (Fin d → K)),
    Mj.map (φ.restrictScalars (𝓞 K)) =
      cut (eig (1 : Representation K Unit K) ⊤ (fun _ => (1 : 𝓞 K)) ⊓ ⊤) (unitLat K) →
    Tj.map (φ.restrictScalars (𝓞 K)) =
      (((unitLat K).map ((LinearMap.id : K →ₗ[K] K).restrictScalars (𝓞 K))).map
        ((LinearMap.id : K →ₗ[K] K).restrictScalars (𝓞 K))).map ((LinearMap.id : K →ₗ[K] K).restrictScalars (𝓞 K)) →
      (idx w Mj Tj : ℝ) ≤
        (((0 : ℕ) : ℝ) - (vw w (1 : K) : ℝ) + (vw w ((Nat.card (⊤ : Subgroup Unit) : ℕ) : K) : ℝ)) * (d : ℝ) +
          (0 + (finrank K K : ℝ) * (vw w ((Nat.card (⊤ : Subgroup Unit) : ℕ) : K) : ℝ)) /
            ((⊤ : Subgroup Unit).index : ℝ) + 0 := by
  intro d φ hinj hrng Mj Tj hMj hTj
  have hv1 : vw w (1 : K) = 0 := by
    unfold vw
    rw [FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
  have hc : ((Nat.card (⊤ : Subgroup Unit) : ℕ) : K) = 1 := by
    first
      | simp
      | (rw [Subgroup.card_top, Nat.card_unique, Nat.cast_one])
  have hidx : (((⊤ : Subgroup Unit).index : ℕ) : ℝ) = 1 := by
    rw [Subgroup.index_top, Nat.cast_one]
  have hcut : cut (eig (1 : Representation K Unit K) ⊤ (fun _ => (1 : 𝓞 K)) ⊓ ⊤) (unitLat K) = unitLat K := by
    unfold cut
    rw [eig_trivial K]
    simp
  have hMT : Mj = Tj := by
    apply Submodule.map_injective_of_injective (f := φ.restrictScalars (𝓞 K)) hinj
    rw [hMj, hTj, hcut, map_id_restrict K, map_id_restrict K, map_id_restrict K]
  subst hMT
  have h0 : idx w Mj Mj = 0 := by
    unfold idx Formalism.HermitianLatticesTheory.lidx
    exact sub_self _
  rw [h0, hc, hv1, hidx]
  simp
end Formalism.EigenvalueLevelCeiling
