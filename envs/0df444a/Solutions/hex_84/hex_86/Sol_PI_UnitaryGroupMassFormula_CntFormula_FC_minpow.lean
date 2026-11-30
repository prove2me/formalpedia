-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.minpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:00.429798+00:00
-- url     : https://prove2.me/submissions/399820c3-a4bf-4d1f-b4c8-eda5c670f7a6

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_7b.hex_39.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_pi_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (hR : RedData ϖ k r n b Λ) (hϖ : Irreducible ϖ)
    (o3 : ∀ x ∈ M.L.O, x ≠ 0 → ∃ j : ℕ, ∃ u ∈ M.L.O, (∃ w ∈ M.L.O, u * w = 1) ∧
      x = algebraMap F E ϖ ^ j * u) {ι : Type} (h : ι → E) (hh : ∀ a, h a ∈ M.L.O)
    (a0 : ι) (ha0 : h a0 ≠ 0) :
    ∃ j : ℕ, ∃ z : ι → E, ∃ hz : ∀ a, z a ∈ M.L.O, (∀ a, h a = algebraMap F E (ϖ : F) ^ j * z a) ∧
      ∃ a1, r ⟨z a1, hz a1⟩ ≠ 0 := by
  have hex : ∃ j : ℕ, ∃ a, ¬ ∃ z ∈ M.L.O, h a = algebraMap F E (ϖ : F) ^ (j + 1) * z := by
    obtain ⟨j, u, huO, ⟨w, hw, huw⟩, hju⟩ := o3 _ (hh a0) ha0
    refine ⟨j, a0, ?_⟩
    rintro ⟨z, hzO, hz⟩
    have hcan : u = algebraMap F E (ϖ : F) * z := by
      have h2 : algebraMap F E (ϖ : F) ^ j * u = algebraMap F E (ϖ : F) ^ j * (algebraMap F E (ϖ : F) * z) := by
        rw [← hju, hz]; ring
      exact ((pi_unit hϖ).pow j).mul_left_cancel h2
    have hr0 : r ⟨u, huO⟩ = 0 := (hR.ker _).2 ⟨z, hzO, hcan⟩
    have hr1 : r ⟨u, huO⟩ * r ⟨w, hw⟩ = 1 := by
      rw [← map_mul, ← map_one r]
      congr 1
      exact Subtype.ext huw
    rw [hr0, zero_mul] at hr1
    exact zero_ne_one hr1
  obtain ⟨j0, hj0, hmin⟩ : ∃ j0 : ℕ, (∃ a, ¬ ∃ z ∈ M.L.O, h a = algebraMap F E (ϖ : F) ^ (j0 + 1) * z) ∧
      ∀ m < j0, ¬ ∃ a, ¬ ∃ z ∈ M.L.O, h a = algebraMap F E (ϖ : F) ^ (m + 1) * z :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hall : ∀ a, ∃ z ∈ M.L.O, h a = algebraMap F E (ϖ : F) ^ j0 * z := by
    intro a
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · exact ⟨h a, hh a, by rw [h0, pow_zero, one_mul]⟩
    · have hm := hmin (j0 - 1) (Nat.sub_lt hpos one_pos)
      push Not at hm
      obtain ⟨z, hz, hza⟩ := hm a
      refine ⟨z, hz, ?_⟩
      rwa [show j0 - 1 + 1 = j0 from by omega] at hza
  choose z hzO hz using hall
  obtain ⟨a1, ha1⟩ := hj0
  refine ⟨j0, z, hzO, hz, a1, ?_⟩
  intro hr
  obtain ⟨z', hz'O, hz'⟩ := (hR.ker _).1 hr
  have hz'' : z a1 = algebraMap F E (ϖ : F) * z' := hz'
  apply ha1
  exact ⟨z', hz'O, by rw [hz a1, hz'', pow_succ]; ring⟩
end PI.UnitaryGroupMassFormula.CntFormula.FC
