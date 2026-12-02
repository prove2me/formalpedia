-- Prove2me | solution 1 for HighUncertHT.Game.eq_55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:39:55.416305+00:00
-- url     : https://prove2.me/submissions/e16e56c3-b4a4-4067-96ae-0751fd60e93a

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Definitions.hex_5f.hex_d3.Def_HighUncertHT_Game_HJB
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley
import Theorems.hex_30.hex_d2.Thm_HighUncertHT_Game_cost_lindley
import Theorems.hex_97.hex_69.Thm_HighUncertHT_Game_lindley_lower

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace HighUncertHT.Game.E55

variable {L : ℕ}

lemma measurable_lindley' (n m : ℕ) : Measurable (fun J : ℕ → Fin L → ℝ => lindley n J m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [lindley]
    have h2 : Measurable (fun J : ℕ → Fin L → ℝ => ∑ ℓ, J (m + 1) ℓ) :=
      Finset.measurable_sum _ fun ℓ _ => (measurable_pi_apply ℓ).comp (measurable_pi_apply (m + 1))
    exact (ih.add (measurable_const.mul (h2.sub measurable_const))).max measurable_const

lemma measurable_lindleyHist (n m : ℕ) : Measurable (lindleyHist (L := L) n m) := by
  unfold lindleyHist
  refine (measurable_lindley' n m).comp ?_
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j ≤ m
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

lemma lindleyHist_nonneg (n m : ℕ) (x : (i : Finset.Iic m) → (Fin L → ℝ)) :
    0 ≤ lindleyHist n m x := by
  unfold lindleyHist
  cases m with
  | zero => simp [lindley]
  | succ m => exact le_max_right _ _

/-- a measurable family of product laws is a measurable map into measures -/
lemma measurable_pi_measure {X : Type*} [MeasurableSpace X] (μ : Fin L → X → ProbabilityMeasure ℝ)
    (hμ : ∀ ℓ, Measurable (μ ℓ)) :
    Measurable (fun x => Measure.pi (fun ℓ => (μ ℓ x : Measure ℝ))) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun ℓ _ =>
    (Measure.measurable_coe (show MeasurableSet (s ℓ) from hs ℓ (mem_univ ℓ))).comp
      (measurable_subtype_coe.comp (hμ ℓ))

/-- the feedback control `π_{m+1} = φ(W_m)` -/
noncomputable def mkCtrl (S : Setting L) (n : ℕ) (φ : Fin L → ℝ → ProbabilityMeasure ℝ)
    (hφm : ∀ ℓ, Measurable (φ ℓ)) (hφ : ∀ ℓ z, 0 ≤ z → φ ℓ z ∈ S.cls n ℓ) :
    AdversaryControl S n where
  policy m x ℓ := φ ℓ (lindleyHist n m x)
  policy_mem m x ℓ := hφ ℓ _ (lindleyHist_nonneg n m x)
  kernel m := ⟨fun x => Measure.pi (fun ℓ => (φ ℓ (lindleyHist n m x) : Measure ℝ)),
    measurable_pi_measure (fun ℓ x => φ ℓ (lindleyHist n m x))
      (fun ℓ => (hφm ℓ).comp (measurable_lindleyHist n m))⟩
  kernel_eq m x := rfl

end HighUncertHT.Game.E55

open HighUncertHT.Game HighUncertHT.Game.E55 in
theorem solution {L : ℕ} (S : Setting L) (u : ℝ → ℝ) (hu : IsClassicalSolution S u)
    (ψ : ℕ → Fin L → ℝ → ProbabilityMeasure ℝ)
    (hψ : ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin L, Measurable (ψ n ℓ) ∧
      (∀ z : ℝ, 0 ≤ z → ψ n ℓ z ∈ S.cls n ℓ) ∧
      ∀ z : ℝ, 0 ≤ z →
        Hbar (d1 u z) (d2 u z) (drift (ψ n ℓ z) (S.μ ℓ) n) (halfVar (ψ n ℓ z)) =
          Hpre S n ℓ (d1 u z) (d2 u z)) :
    (∃ a : (n : ℕ) → AdversaryControl S n, ∀ n : ℕ, 1 ≤ n → ∀ m x ℓ,
        (a n).policy m x ℓ = ψ n ℓ (lindleyHist n m x)) ∧
    ∀ a : (n : ℕ) → AdversaryControl S n,
      (∀ n : ℕ, 1 ≤ n → ∀ m x ℓ, (a n).policy m x ℓ = ψ n ℓ (lindleyHist n m x)) →
        ENNReal.ofReal (u 0) ≤ liminf (fun n => cost S n (betaStar S n) (a n)) atTop := by
  refine ⟨?_, ?_⟩
  · classical
    choose p hp using fun n ℓ => S.cls_nonempty n ℓ
    refine ⟨fun n => if hn : 1 ≤ n then
        mkCtrl S n (ψ n) (fun ℓ => (hψ n hn ℓ).1) (fun ℓ z hz => (hψ n hn ℓ).2.1 z hz)
      else mkCtrl S n (fun ℓ _ => p n ℓ) (fun ℓ => measurable_const) (fun ℓ z _ => hp n ℓ), ?_⟩
    intro n hn m x ℓ
    simp only [dif_pos hn]
    rfl
  · intro a ha
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hη : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    have hlim : ENNReal.ofReal (u 0) - ε ≤ liminf (fun n => cost S n (betaStar S n) (a n)) atTop := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [cost_lindley S a ((ε : ℝ) / 2) hη,
        lindley_lower S u hu ψ hψ ((ε : ℝ) / 2) hη, eventually_ge_atTop 1] with n h1 h2 hn
      rw [tsub_le_iff_right]
      calc ENNReal.ofReal (u 0)
          ≤ ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-t) * lindley n ω ⌊(n : ℝ) * t⌋₊)) ∂(a n).law +
            ENNReal.ofReal ((ε : ℝ) / 2) := h2 (a n) (ha n hn)
        _ ≤ (cost S n (betaStar S n) (a n) + ENNReal.ofReal ((ε : ℝ) / 2)) +
            ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add h1.2 le_rfl
        _ = cost S n (betaStar S n) (a n) + ε := by
            rw [add_assoc, ← ENNReal.ofReal_add hη.le hη.le, add_halves, ENNReal.ofReal_coe_nnreal]
    calc ENNReal.ofReal (u 0) ≤ (ENNReal.ofReal (u 0) - ε) + ε := le_tsub_add
      _ ≤ liminf (fun n => cost S n (betaStar S n) (a n)) atTop + ε := add_le_add hlim le_rfl
