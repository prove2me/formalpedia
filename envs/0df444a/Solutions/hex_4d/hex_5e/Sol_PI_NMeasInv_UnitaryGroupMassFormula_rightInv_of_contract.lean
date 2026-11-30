-- Prove2me | solution 1 for PI.NMeasInv.UnitaryGroupMassFormula.rightInv_of_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:07:00.335056+00:00
-- url     : https://prove2.me/submissions/2f1d4c28-0f36-4f81-8db5-12308e323707

import Mathlib
import Definitions.hex_ae.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_RightInvOfContract
import Theorems.hex_57.hex_08.Thm_PI_NMeasInv_UnitaryGroupMassFormula_haarOn_props
import Theorems.hex_95.hex_03.Thm_PI_NMeasInv_UnitaryGroupMassFormula_haarOn_unique
import Theorems.hex_d2.hex_69.Thm_PI_NMeasInv_UnitaryGroupMassFormula_exists_K
import Theorems.hex_43.hex_56.Thm_PI_NMeasInv_UnitaryGroupMassFormula_smul_cancel
import Theorems.hex_5e.hex_eb.Thm_PI_NMeasInv_UnitaryGroupMassFormula_haarOn_mulRight
import Theorems.hex_64.hex_0b.Thm_PI_NMeasInv_UnitaryGroupMassFormula_haarOn_conj
import Theorems.hex_9d.hex_90.Thm_PI_NMeasInv_UnitaryGroupMassFormula_le_one_of_pow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal NNReal
open PI PI.NMeasInv PI.NMeasInv.UnitaryGroupMassFormula
attribute [local instance] Classical.propDecidable
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace PI.NMeasInv.UnitaryGroupMassFormula
theorem _root_.solution (N : Subgroup G) (hN : IsClosed (N : Set G)) {μ : Measure G} (hμ : HaarOn N μ)
    (C : Set G) (hC : IsCompact C)
    (hcon : ∀ n ∈ N, ∃ a : G, (∀ x ∈ N, a * x * a⁻¹ ∈ N) ∧ (∀ x ∈ N, a⁻¹ * x * a ∈ N) ∧ a * n * a⁻¹ ∈ C) :
    ∀ n ∈ N, μ.map (fun x => x * n) = μ := by
  obtain ⟨K, hK, hK0, hKt⟩ := exists_K N hN μ hμ
  have hfin := (haarOn_props N hN μ hμ).1
  have hR : ∀ g ∈ N, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map (fun x => x * g) = c • μ :=
    fun g hg => haarOn_unique N hN hμ (haarOn_mulRight N hN hμ hg)
  have hpow : ∀ n ∈ N, ∀ c : ℝ≥0∞, μ.map (fun x => x * n) = c • μ →
      ∀ p : ℕ, μ.map (fun x => x * n ^ p) = c ^ p • μ := by
    intro n hn c hc p
    induction p with
    | zero => simp [Measure.map_id']
    | succ p ih =>
      have h1 : (fun x : G => x * n ^ (p + 1)) = (fun x => x * n) ∘ (fun x => x * n ^ p) := by
        funext x; simp [pow_succ, mul_assoc]
      rw [h1, ← Measure.map_map (measurable_mul_const n) (measurable_mul_const _), ih,
        Measure.map_smul, hc, smul_smul, pow_succ]
  have hconj : ∀ a : G, (∀ x ∈ N, a * x * a⁻¹ ∈ N) → (∀ x ∈ N, a⁻¹ * x * a ∈ N) →
      ∀ m ∈ N, ∀ c : ℝ≥0∞, μ.map (fun x => x * m) = c • μ →
        μ.map (fun x => x * (a * m * a⁻¹)) = c • μ := by
    intro a h1 h2 m hm c hc
    obtain ⟨k, hk0, hkt, hk⟩ := haarOn_unique N hN hμ (haarOn_conj N hN hμ a h1 h2)
    have hψm : Measurable (fun x : G => a * x * a⁻¹) := (measurable_const_mul a).mul_const a⁻¹
    have hψim : Measurable (fun x : G => a⁻¹ * x * a) := (measurable_const_mul a⁻¹).mul_const a
    have hid : (μ.map (fun x => a * x * a⁻¹)).map (fun x => a⁻¹ * x * a) = μ := by
      rw [Measure.map_map hψim hψm]
      have h3 : ((fun x : G => a⁻¹ * x * a) ∘ fun x => a * x * a⁻¹) = id := by
        funext x; simp [mul_assoc]
      rw [h3, Measure.map_id]
    rw [hk, Measure.map_smul] at hid
    have hback : μ.map (fun x => a⁻¹ * x * a) = k⁻¹ • μ := by
      calc μ.map (fun x => a⁻¹ * x * a) = (k⁻¹ * k) • μ.map (fun x => a⁻¹ * x * a) := by
            rw [ENNReal.inv_mul_cancel hk0 hkt, one_smul]
        _ = k⁻¹ • (k • μ.map (fun x => a⁻¹ * x * a)) := by rw [smul_smul]
        _ = k⁻¹ • μ := by rw [hid]
    have hcomp : (fun x : G => x * (a * m * a⁻¹)) =
        (fun x => a * x * a⁻¹) ∘ (fun x => x * m) ∘ (fun x => a⁻¹ * x * a) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hψm ((measurable_mul_const m).comp hψim),
      ← Measure.map_map (measurable_mul_const m) hψim, hback, Measure.map_smul, hc, smul_smul,
      Measure.map_smul, hk, smul_smul]
    congr 1
    rw [mul_comm (k⁻¹ * c) k, ← mul_assoc, ENNReal.mul_inv_cancel hk0 hkt, one_mul]
  obtain ⟨S, hS⟩ : ∃ S : Set G, S = (fun q : G × G => q.1 * q.2⁻¹) '' (K ×ˢ C) := ⟨_, rfl⟩
  have hSc : IsCompact S := by
    rw [hS]; exact (hK.prod hC).image (continuous_fst.mul continuous_snd.inv)
  have hBt : μ S ≠ ⊤ := (hfin S hSc).ne
  have hbound : ∀ g ∈ C, ∀ e : ℝ≥0∞, μ.map (fun x => x * g) = e • μ → e * μ K ≤ μ S := by
    intro g hg e he
    have h1 : μ.map (fun x => x * g) K = e * μ K := by rw [he, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_mul_const g) hK.isClosed.measurableSet] at h1
    rw [← h1]
    apply measure_mono
    intro x hx
    rw [hS]
    exact ⟨(x * g, g), ⟨hx, hg⟩, by simp⟩
  have hle : ∀ n ∈ N, ∀ c : ℝ≥0∞, μ.map (fun x => x * n) = c • μ → c ≤ 1 := by
    intro n hn c hc
    apply le_one_of_pow_le (B := μ S / μ K) (ENNReal.div_ne_top hBt hK0.ne')
    intro p
    obtain ⟨a, ha1, ha2, haC⟩ := hcon (n ^ p) (N.pow_mem hn p)
    have h1 := hconj a ha1 ha2 (n ^ p) (N.pow_mem hn p) (c ^ p) (hpow n hn c hc p)
    have h2 := hbound _ haC (c ^ p) h1
    exact (ENNReal.le_div_iff_mul_le (Or.inl hK0.ne') (Or.inl hKt.ne)).mpr h2
  intro n hn
  obtain ⟨c, hc0, hct, hc⟩ := hR n hn
  obtain ⟨d, hd0, hdt, hd⟩ := hR n⁻¹ (N.inv_mem hn)
  have hc1 := hle n hn c hc
  have hd1 := hle n⁻¹ (N.inv_mem hn) d hd
  have hcd : c * d = 1 := by
    have h1 : (μ.map (fun x => x * n)).map (fun x => x * n⁻¹) = μ := by
      rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _)]
      have h2 : ((fun x : G => x * n⁻¹) ∘ fun x => x * n) = id := by funext x; simp
      rw [h2, Measure.map_id]
    rw [hc, Measure.map_smul, hd, smul_smul] at h1
    exact smul_cancel hK0 hKt (h1.trans (one_smul ℝ≥0∞ μ).symm)
  have hc_eq : c = 1 := by
    by_contra hne
    have hlt : c < 1 := lt_of_le_of_ne hc1 hne
    have h3 : c * d < 1 :=
      calc c * d ≤ c * 1 := by gcongr
        _ = c := mul_one c
        _ < 1 := hlt
    rw [hcd] at h3
    exact lt_irrefl _ h3
  rw [hc, hc_eq, one_smul]
end PI.NMeasInv.UnitaryGroupMassFormula
