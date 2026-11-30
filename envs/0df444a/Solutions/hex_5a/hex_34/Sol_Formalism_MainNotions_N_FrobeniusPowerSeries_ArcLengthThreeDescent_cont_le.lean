-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.cont_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:43.893471+00:00
-- url     : https://prove2.me/submissions/1b8951ec-822a-40e6-8986-14db29c75900

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
import Theorems.hex_65.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_E1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ArcLengthThreeDescent
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (b₁ y : ℕ) (hy : 1 ≤ y) (hge : l * y ≤ b₁) :
    cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤
      ((eO (O := O) l * ((b₁ + l - 1) / l - (y - 1) +
        padicValNat l (((b₁ + l - 1) / l).choose (y - 1))) : ℕ) : ℕ∞) := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have hdm := Nat.div_add_mod (b₁ + l - 1) l
  have hr := Nat.mod_lt (b₁ + l - 1) hl0
  have hla : b₁ ≤ l * ((b₁ + l - 1) / l) := by
    generalize l * ((b₁ + l - 1) / l) = P at hdm ⊢
    omega
  have hya : y ≤ (b₁ + l - 1) / l := Nat.le_of_mul_le_mul_left (hge.trans hla) hl0
  have hmono : cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤
      cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ (l * ((b₁ + l - 1) / l))) := by
    unfold cont
    refine iSup₂_le fun k hk => le_iSup₂_of_le k ?_ le_rfl
    rw [← Nat.sub_add_cancel hla, pow_add]
    exact Ideal.mul_mem_left _ _ hk
  refine hmono.trans ?_
  rw [P.E1 hϖ _ y hy]
  exact iInf₂_le (y - 1) (Finset.mem_range.2 (by omega))
end ArcLengthThreeDescent
end Formalism.MainNotions.N.FrobeniusPowerSeries
