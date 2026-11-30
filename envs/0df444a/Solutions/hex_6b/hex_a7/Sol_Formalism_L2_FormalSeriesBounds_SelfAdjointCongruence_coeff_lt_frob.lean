-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence.coeff_lt_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:21:55.000252+00:00
-- url     : https://prove2.me/submissions/46d71d58-359e-440d-8dd1-aac0c963b2a5

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Theorems.hex_f0.hex_77.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_divisible_small
import Theorems.hex_69.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_intS_cv
import Theorems.hex_27.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_e9.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_agr_subst_right
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
theorem _root_.solution {P : PS C 1 dd} (hPz : MvPowerSeries.constantCoeff P = 0) (hfrob : FrobX V P)
    {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ) (n : ℕ) (hn : n < V.l) :
    V.MM (PowerSeries.coeff n (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) P)) := by
  have hl := V.l_prime.two_le
  have hγ0 : ∀ j, MvPowerSeries.constantCoeff (γ j) = 0 := fun j => (hγ j).1
  have hγI : ∀ j, IntS V (γ j) := fun j => intS_cv (hγ j).2
  have hG : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => γ q.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun q => hγ0 q.2
  obtain ⟨D1, hD1def⟩ : ∃ D1 : PS C 1 dd, ∀ μ, MvPowerSeries.coeff μ D1 =
      if (∃ i, ¬ V.l ∣ μ ((0 : Fin 1), i)) then MvPowerSeries.coeff μ P else 0 :=
    ⟨fun μ => if (∃ i, ¬ V.l ∣ μ ((0 : Fin 1), i)) then MvPowerSeries.coeff μ P else 0, fun μ => rfl⟩
  have hD1 : MMS V D1 := fun μ => by
    rw [hD1def]
    split_ifs with h
    · exact hfrob μ h
    · exact mm_zero
  have hsq : ∀ (s : Fin 1 × Fin dd), s = ((0 : Fin 1), s.2) := fun s => Prod.ext (Subsingleton.elim _ _) rfl
  have hD2 : Agr V.l (P - D1) 0 := by
    intro μ hμ
    rw [map_sub, map_zero, hD1def]
    by_cases hex : ∃ i, ¬ V.l ∣ μ ((0 : Fin 1), i)
    · rw [if_pos hex, sub_self]
    · rw [if_neg hex, sub_zero]
      push Not at hex
      have hdiv : ∀ s, V.l ∣ μ s := fun s => by rw [hsq s]; exact hex s.2
      rcases FirstVanishing.divisible_small μ hdiv (by omega) with h0 | ⟨s, hs⟩
      · subst h0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hPz]
      · subst hs
        rw [Finsupp.degree_single] at hμ
        omega
  have hz : MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (0 : PS C 1 dd) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hG, map_zero]
  have hA2 := (agr_subst_right (a := fun q : Fin 1 × Fin dd => γ q.2) (fun q => hγ0 q.2) hD2)
    (Finsupp.single () n) (by rw [Finsupp.degree_single]; exact hn)
  rw [hz, map_zero] at hA2
  have hA2' : PowerSeries.coeff n (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (P - D1)) = 0 := hA2
  have hB1' : MMS V (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) D1) :=
    MMS.subst (a := fun q : Fin 1 × Fin dd => γ q.2) (fun q => hγ0 q.2) (fun q => hγI q.2) hD1
  have hB1 : V.MM (PowerSeries.coeff n (MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) D1)) :=
    hB1' (Finsupp.single () n)
  have eP : MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) P =
      MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) D1 +
        MvPowerSeries.subst (fun q : Fin 1 × Fin dd => γ q.2) (P - D1) := by
    conv_lhs => rw [show P = D1 + (P - D1) by ring]
    rw [MvPowerSeries.subst_add hG]
  rw [eP, map_add, hA2', add_zero]
  exact hB1
end Formalism.L2.FormalSeriesBounds.SelfAdjointCongruence
