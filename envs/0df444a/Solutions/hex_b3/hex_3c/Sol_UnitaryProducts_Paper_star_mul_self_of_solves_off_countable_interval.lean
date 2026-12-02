-- Prove2me | solution 1 for UnitaryProducts.Paper.star_mul_self_of_solves_off_countable_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:38.493725+00:00
-- url     : https://prove2.me/submissions/93392775-f31b-4221-80bc-91b755aac593

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem continuousOn_translate {U : ℝ → 𝕄} {a b : ℝ}
    (hU : ContinuousOn U (Icc a b)) (c : ℝ) :
    ContinuousOn (fun t ↦ U (t + c)) (Icc (a - c) (b - c)) :=
  hU.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hUa : U a = 1)
    (hU : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt U (-I • (H t * U t)) t) :
    ∀ t ∈ Icc a b, star (U t) * U t = 1 := by
  have hH0 : ∀ t ∈ Icc (0 : ℝ) (b - a), (H (t + a)).IsHermitian :=
    fun t ht ↦ hH (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hUc0 : ContinuousOn (fun t ↦ U (t + a)) (Icc 0 (b - a)) := by
    simpa only [sub_self] using continuousOn_translate hUc a
  have hU0 : ∀ t ∈ Ioo (0 : ℝ) (b - a), t ∉ (fun x : ℝ ↦ x - a) '' S →
      HasDerivAt (fun x ↦ U (x + a)) (-I • (H (t + a) * U (t + a))) t := by
    intro t ht hnot
    have hnot' : t + a ∉ S := fun hs ↦ hnot ⟨t + a, hs, by ring⟩
    refine (((hU (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnot').scomp t
      ((hasDerivAt_id t).add_const a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ rfl)).congr_deriv ?_
    rw [one_smul]
  have h := UnitaryProducts.star_mul_self_of_solves_off_countable
    ((fun x : ℝ ↦ x - a) '' S) (hS.image _) hH0 hUc0
    (by simpa only [zero_add] using hUa) hU0
  intro t ht
  simpa only [sub_add_cancel] using h (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
end UnitaryProducts.Paper
