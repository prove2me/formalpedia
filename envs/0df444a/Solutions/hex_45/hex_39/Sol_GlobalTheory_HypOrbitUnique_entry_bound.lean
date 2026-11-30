-- Prove2me | solution 1 for GlobalTheory.HypOrbitUnique.entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:05.057225+00:00
-- url     : https://prove2.me/submissions/29e5ce5e-399e-4448-81ef-aece1a1ebfbc

import Mathlib
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_76.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstTop
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_e0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasureOrbitRepresentation
import Theorems.hex_80.hex_2b.Thm_PI_RhsWLim_W_form_apply
import Theorems.hex_da.hex_9e.Thm_PI_RhsWLim_W_hb_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.HypOrbitUnique
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU PI.RhsWLim.W.MB
variable {k r : ℕ}
namespace GlobalTheory.HypOrbitUnique
theorem _root_.solution {μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hμ : μᴴ * Hb k * μ = Hb k) (i j : Fin (k + 1)) :
    Complex.normSq (μ i j) ≤ 1 + Complex.normSq (μ (Fin.last k) (Fin.last k)) := by
  have col : ∀ {ν : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}, νᴴ * Hb k * ν = Hb k → ∀ j,
      ∑ l : Fin k, Complex.normSq (ν l.castSucc j) - Complex.normSq (ν (Fin.last k) j) =
        if j = Fin.last k then -1 else 1 := by
    intro ν hν j
    have h := form_apply ν j j
    rw [hν] at h
    simp only [Hb, Matrix.diagonal_apply_eq, ← Complex.normSq_eq_conj_mul_self] at h
    apply Complex.ofReal_injective
    push_cast
    rw [← h]
    split_ifs <;> simp
  have hsq : Hb k * Hb k = 1 := by
    rw [Hb, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j; split_ifs <;> norm_num
  have hμ' : (μᴴ)ᴴ * Hb k * μᴴ = Hb k := by
    have h1 : μ * (Hb k * μᴴ * Hb k) = 1 := mul_eq_one_comm.1 (hb_inv_mul hμ)
    rw [conjTranspose_conjTranspose]
    calc μ * Hb k * μᴴ = μ * (Hb k * μᴴ * Hb k) * Hb k := by
          simp only [Matrix.mul_assoc]; rw [hsq, Matrix.mul_one]
      _ = Hb k := by rw [h1, Matrix.one_mul]
  have row : ∀ j, Complex.normSq (μ (Fin.last k) j) ≤ Complex.normSq (μ (Fin.last k) (Fin.last k)) := by
    intro j
    refine Fin.lastCases le_rfl (fun j => ?_) j
    have h := col hμ' (Fin.last k)
    simp only [conjTranspose_apply, if_true, Complex.star_def, Complex.normSq_conj] at h
    have := Finset.single_le_sum (f := fun l : Fin k => Complex.normSq (μ (Fin.last k) l.castSucc))
      (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    linarith
  refine Fin.lastCases (by linarith [row j]) (fun i => ?_) i
  have h := col hμ j
  have := Finset.single_le_sum (f := fun l : Fin k => Complex.normSq (μ l.castSucc j))
    (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have h2 := row j
  split_ifs at h <;> linarith
end GlobalTheory.HypOrbitUnique
