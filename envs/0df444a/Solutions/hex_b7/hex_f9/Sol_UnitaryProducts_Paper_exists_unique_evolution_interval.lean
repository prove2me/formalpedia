-- Prove2me | solution 1 for UnitaryProducts.Paper.exists_unique_evolution_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:40:47.673183+00:00
-- url     : https://prove2.me/submissions/f249d329-ebbc-4f24-bb4c-66fbe8feb81a

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
public import Theorems.hex_be.hex_3b.Thm_UnitaryProducts_Paper_IsEvolution_translate
public import Theorems.hex_97.hex_61.Thm_UnitaryProducts_Paper_exists_unique_evolution
public import Theorems.hex_92.hex_0f.Thm_UnitaryProducts_Regulated_translate_to_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution (H : ℝ → 𝕄) (a b : ℝ) (hab : a ≤ b)
    (hH : ∀ t ∈ Icc a b, (H t).IsHermitian) (hreg : IsRegulated H a b) :
    ∃ U : ℝ → 𝕄, IsEvolution H U a b ∧
      ∀ V : ℝ → 𝕄, IsEvolution H V a b → EqOn V U (Icc a b) := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    refine ⟨fun _ ↦ 1, ⟨continuousOn_const, rfl, ?_, {a}, countable_singleton a, ?_⟩, ?_⟩
    · intro t _
      simp
    · intro t ht hn
      have hta : t = a := le_antisymm ht.2 ht.1
      exact (hn (by simp only [mem_singleton_iff, hta])).elim
    · intro V hV t ht
      have hta : t = a := le_antisymm ht.2 ht.1
      simpa only [hta] using hV.2.1
  have hH0 : ∀ t ∈ Icc (0 : ℝ) (b - a), (H (t + a)).IsHermitian :=
    fun t ht ↦ hH (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hreg0 : IsRegulated (fun t ↦ H (t + a)) 0 (b - a) :=
    (show UnitaryProducts.Regulated H a b from hreg).translate_to_zero
  obtain ⟨U, hU, huniq⟩ := exists_unique_evolution (fun t ↦ H (t + a))
    (b - a) (sub_pos.mpr hab) hH0 hreg0
  refine ⟨fun t ↦ U (t - a), ?_, ?_⟩
  · simpa [sub_eq_add_neg, add_assoc] using hU.translate (-a)
  · intro V hV t ht
    have hV0 : IsEvolution (fun t ↦ H (t + a)) (fun t ↦ V (t + a)) 0 (b - a) := by
      simpa only [sub_self] using hV.translate a
    have h := huniq (fun t ↦ V (t + a)) hV0 (x := t - a)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [sub_add_cancel] using h
end UnitaryProducts.Paper
