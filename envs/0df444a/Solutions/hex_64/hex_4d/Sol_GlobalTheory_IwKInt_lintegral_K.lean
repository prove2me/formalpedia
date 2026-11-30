-- Prove2me | solution 1 for GlobalTheory.IwKInt.lintegral_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:32:31.516735+00:00
-- url     : https://prove2.me/submissions/d2b4b894-2b56-4818-95e4-36a92465e58d

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Theorems.hex_5f.hex_5b.Thm_GlobalTheory_IwKInt_continuous_modular
import Theorems.hex_d5.hex_e8.Thm_GlobalTheory_IwKInt_lintegral_mul_right
import Theorems.hex_fd.hex_8e.Thm_GlobalTheory_lintegral_haar_eq_mul_iterated_closed_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.IwKInt
theorem _root_.solution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {Q K : Subgroup G}
    (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G)) (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k)
    [LocallyCompactSpace Q] (κ : Measure K) [κ.IsHaarMeasure] {F : G → ℝ≥0∞} (hF : Measurable F)
    (law : ∀ (q : Q) x, F (q * x) = modularCharacterFun q * F x) (g : G) :
    ∫⁻ k, F (k.1 * g) ∂κ = ∫⁻ k, F k.1 ∂κ := by
  haveI : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
  let ν : Measure Q := haar
  obtain ⟨c, hc0, hcT, hc⟩ := GlobalTheory.lintegral_haar_eq_mul_iterated_closed_compact G μ Q K hQ hK hQK ν κ
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : G)
  have hS : IsCompact (C * (K : Set G)) := hC.mul hK
  let β : G → ℝ≥0∞ := (C * (K : Set G)).indicator 1
  have hβ : Measurable β := measurable_one.indicator hS.measurableSet
  have hβK : ∀ x, ∀ k ∈ K, β (x * k) = β x := fun x k hk => by
    have : x * k ∈ C * (K : Set G) ↔ x ∈ C * (K : Set G) := by
      constructor
      · rintro ⟨a, ha, b, hb, e⟩
        exact ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
          have e' : a * b = x * k := e
          show a * (b * k⁻¹) = x
          rw [← mul_assoc, e', mul_inv_cancel_right]⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, b * k, mul_mem hb hk, (mul_assoc _ _ _).symm⟩
    by_cases hx : x ∈ C * (K : Set G)
    · simp only [β, Set.indicator_of_mem hx, Set.indicator_of_mem (this.2 hx), Pi.one_apply]
    · simp only [β, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt this.1 hx)]
  have hΔc : Continuous (modularCharacterFun : Q → ℝ≥0) := continuous_modular
  have hΔ : Measurable fun q : Q => (modularCharacterFun q : ℝ≥0∞) := hΔc.measurable.coe_nnreal_ennreal
  have hΔ0 : ∀ q : Q, (modularCharacterFun q : ℝ≥0∞) ≠ 0 := fun q => by
    exact_mod_cast (modularCharacterFun_pos q).ne'
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ q : Q, β q * modularCharacterFun q ∂ν := ⟨_, rfl⟩
  have hJy : ∀ y, ∫⁻ q : Q, β (q * y) * modularCharacterFun q ∂ν = J := fun y => by
    obtain ⟨q₀, hq₀, k, hk, rfl⟩ := hQK y
    have h1 := lintegral_mul_right ν (ψ := fun q : Q => β q * modularCharacterFun q)
      ((hβ.comp measurable_subtype_coe).mul hΔ) ⟨q₀, hq₀⟩
    simp only [modularCharacterFun_map_mul, ENNReal.coe_mul, ← mul_assoc, Subgroup.coe_mul] at h1
    rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top, mul_comm] at h1
    simp only [← mul_assoc, hβK _ k hk, hJ]
    exact (ENNReal.mul_right_inj (hΔ0 _) ENNReal.coe_ne_top).1 h1
  have hS' : IsCompact (Subtype.val ⁻¹' (C * (K : Set G)) : Set Q) :=
    hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hS
  have hJe : J = ∫⁻ q in (Subtype.val ⁻¹' (C * (K : Set G)) : Set Q), modularCharacterFun q ∂ν := by
    rw [hJ, ← lintegral_indicator hS'.measurableSet]
    refine lintegral_congr fun q => ?_
    by_cases hq : q.1 ∈ C * (K : Set G) <;> simp [β, Set.indicator, hq]
  have hJT : J ≠ ⊤ := by
    rw [hJe]; exact (setLIntegral_lt_top_of_isCompact hS'.measure_lt_top.ne hS' hΔc).ne
  have hJ0 : J ≠ 0 := by
    rw [hJe]
    refine ((setLIntegral_pos_iff hΔ).2 ?_).ne'
    rw [Function.support_eq_univ hΔ0, Set.univ_inter]
    refine measure_pos_of_mem_nhds ν (x := 1) ?_
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_of_superset hC1 fun x hx => ⟨x, hx, 1, one_mem K, mul_one x⟩)
  have main : ∀ {F : G → ℝ≥0∞}, Measurable F → (∀ (q : Q) x, F (q * x) = modularCharacterFun q * F x) → ∀ y,
      ∫⁻ x, β (x * y) * F x ∂μ = c * (J * ∫⁻ k, F k.1 ∂κ) := by
    intro F hF law y
    have hm0 : Measurable fun x => β (x * y) * F x := (hβ.comp (measurable_mul_const y)).mul hF
    rw [hc _ hm0, ← lintegral_const_mul' _ _ hJT]
    refine congrArg (c * ·) (lintegral_congr fun k => ?_)
    have hm : Measurable fun q : Q => β (q * (k * y)) * modularCharacterFun q :=
      (hβ.comp ((measurable_mul_const _).comp measurable_subtype_coe)).mul hΔ
    rw [← hJy (k * y), ← lintegral_mul_const _ hm]
    exact lintegral_congr fun q => by rw [law, mul_assoc, mul_assoc]
  have h1 := main (F := fun x => F (x * g)) (hF.comp (measurable_mul_const g))
    (fun q x => by rw [mul_assoc, law]) 1
  have h2 := main hF law g⁻¹
  rw [← lintegral_mul_right_eq_self (fun x => β (x * g⁻¹) * F x) g] at h2
  simp only [mul_one, mul_inv_cancel_right] at h1 h2
  rw [h1, ENNReal.mul_right_inj hc0 hcT, ENNReal.mul_right_inj hJ0 hJT] at h2
  exact h2
end GlobalTheory.IwKInt
