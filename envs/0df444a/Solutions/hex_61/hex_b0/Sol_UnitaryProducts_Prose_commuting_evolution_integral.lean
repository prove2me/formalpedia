-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_evolution_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:31:09.695705+00:00
-- url     : https://prove2.me/submissions/7d398e7c-a549-461e-833e-daba22d3f049

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_d9.hex_5d.Thm_UnitaryProducts_Prose_isHermitian_intervalIntegral
public import Theorems.hex_73.hex_c3.Thm_UnitaryProducts_Prose_commute_intervalIntegral
public import Theorems.hex_39.hex_7d.Thm_UnitaryProducts_Prose_phiSeries_commuting
public import Theorems.hex_8b.hex_5e.Thm_UnitaryProducts_evolDeriv_apply
public import Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
public import Theorems.hex_94.hex_ab.Thm_UnitaryProducts_hasFDerivAt_evol_one
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] {K U : ℝ → 𝕄} {T : ℝ}
    (hT : 0 ≤ T) (hreg : Regulated K 0 T)
    (hh : ∀ t ∈ Icc (0 : ℝ) T, (K t).IsHermitian)
    (hc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, Commute (K s) (K t))
    (hU : IsEvolution K U 0 T) :
    U T = NormedSpace.exp (-I • ∫ t in (0 : ℝ)..T, K t) := by
  let P := fun t ↦ ∫ s in (0 : ℝ)..t, K s
  have hi := hreg.intervalIntegrable hT
  have hisub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : IntervalIntegrable K volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  have hP {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : (P t).IsHermitian := by
    apply isHermitian_intervalIntegral (hisub ht)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hh s ⟨hs.1, hs.2.trans ht.2⟩
  have hPK {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Commute (P t) (K t) := by
    apply commute_intervalIntegral (hisub ht)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hc s ⟨hs.1, hs.2.trans ht.2⟩ t ht
  have hPc : ContinuousOn P (Icc (0 : ℝ) T) := by
    simpa only [P, uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hi
        (by simpa only [uIcc_of_le hT] using (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩))
  let V := fun t ↦ evol (P t) 1
  have hVc : ContinuousOn V (Icc (0 : ℝ) T) := by
    intro t ht
    exact ((hasFDerivAt_evol_one (hP ht)).continuousAt).comp_continuousWithinAt (hPc t ht)
  have hV0 : V 0 = 1 := by simp [V, P, evol]
  let S := {t ∈ Icc (0 : ℝ) T | ¬ ContinuousWithinAt K (Icc 0 T) t}
  have hS : S.Countable := hreg.countable_not_continuousWithinAt hT
  have hVd : ∀ t ∈ Ioo (0 : ℝ) T, t ∉ S →
      HasDerivWithinAt V (-I • (K t * V t)) (Icc 0 T) t := by
    intro t ht hn
    have ht' : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hKt : ContinuousWithinAt K (Icc 0 T) t :=
      not_not.mp fun hnot ↦ hn ⟨ht', hnot⟩
    letI : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht'⟩
    have hPd : HasDerivWithinAt P (K t) (Icc 0 T) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (hisub ht')
        ⟨Icc 0 T, self_mem_nhdsWithin, hreg.aestronglyMeasurable hT⟩ hKt
    have hd := ((hasFDerivAt_evol_one (hP ht')).restrictScalars ℝ).comp_hasDerivWithinAt t hPd
    have he : Commute (evol (P t) 1) (K t) :=
      (((hPK ht').smul_left (-I)).smul_left (1 : ℝ)).exp_left
    change HasDerivWithinAt V (evolDeriv (P t) (K t)) (Icc 0 T) t at hd
    rw [evolDeriv_apply, phiSeries_commuting (hPK ht'), he.eq] at hd
    exact hd
  obtain ⟨hUc, hU0, _, R, hR, hUd⟩ := hU
  have heq := evolution_eq_of_solves_off_countable R S hR hS hh hUc hVc hU0 hV0
    (fun t ht hn ↦ hUd t (Ioo_subset_Icc_self ht) hn) hVd ⟨hT, le_rfl⟩
  simpa only [V, P, evol, one_smul] using heq
end UnitaryProducts.Prose
