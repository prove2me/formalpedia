-- Prove2me | solution 1 for DirichletBridge.strict_polya_spectral_iff_counting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:23.150141+00:00
-- url     : https://prove2.me/submissions/eee268cb-93f0-460a-80b7-e96fa07489f5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e6.hex_9b.Thm_DirichletBridge_growth_iff_count_strict
public import Theorems.hex_5e.hex_a1.Thm_DirichletBridge_spectralDirichletEigenvalue_pos
public import Theorems.hex_fc.hex_ac.Thm_DirichletBridge_spectralDirichletEigenvalue_mono
public import Theorems.hex_70.hex_69.Thm_DirichletBridge_spectralDirichletCountingSet_finite

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) :
    (∀ j, 1 ≤ j → 4 * π * j < (volume Ω).toReal * spectralDirichletEigenvalue Ω hbdd j) ↔
    (∀ E, 0 < E →
      (spectralDirichletCountingFunction Ω hbdd E : ℝ) < (volume Ω).toReal * E / (4 * π)) := by
  letI : SimplyConnectedSpace Ω := hsc
  have hne : Ω.Nonempty := Set.nonempty_coe_sort.mp (inferInstance : Nonempty Ω)
  have ha : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hopen.measure_pos volume hne, hbdd.measure_lt_top⟩
  have h := growth_iff_count_strict (spectralDirichletEigenvalue Ω hbdd)
    (spectralDirichletEigenvalue_mono Ω hopen hne hbdd)
    (fun j hj => spectralDirichletEigenvalue_pos Ω hopen hne hbdd hj)
    (spectralDirichletCountingSet_finite Ω hopen hbdd hsc) ha (by positivity : 0 < 4 * π)
  convert h using 1
  simp only [spectralDirichletCountingFunction, lt_div_iff₀ (by positivity : 0 < 4 * π),
    mul_comm (4 * π)]
end DirichletBridge
