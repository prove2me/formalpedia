-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:34.224064+00:00
-- url     : https://prove2.me/submissions/c8815725-c4d0-4b39-ae58-560e05149312

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Theorems.hex_22.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exp_one_le_logR_51750e65ffb5
import Theorems.hex_31.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4
import Theorems.hex_59.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_posLog_le_of_sq_le_f10be1f4bc2e
import Theorems.hex_ec.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_cuspU_nonneg_5c828e4d6653

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace ULogBound
theorem _root_.solution (D : FullerData II Ψ K ι Ω E Em) (hlam : LamOneChart.Statement D)
    (hU : ULamOne.Statement D) (hphi : PhiHomLog.Statement D) : ULogBound.Statement D := by
  intro A0 hA0 hsm a
  obtain ⟨C1, hC1, h1⟩ := hlam a
  obtain ⟨C2, hC2, h2⟩ := hphi A0 hA0 hsm a
  set fj : ℝ := ((Fintype.card Ψ * (D.N - D.j) : ℕ) : ℝ) with hfj
  set c3 : ℝ := Real.log (2 * fj * rootDiscr Em) with hc3
  have hfj0 : 0 ≤ fj := Nat.cast_nonneg _
  set Cu : ℝ := fj * (|Real.log C1| + 1 + |c3|) with hCu
  have hCu0 : 0 ≤ Cu := mul_nonneg hfj0 (by positivity)
  refine ⟨Cu + C2, by linarith, fun t ht hz => ?_⟩
  set L : ℝ := Real.log ((D.chart a).logR t) with hLdef
  have hL : 1 ≤ L := one_le_log_logR (D.chart a) ht
  have hr1 : 1 ≤ (D.chart a).logR t :=
    le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_one_le_logR (D.chart a) ht)
  have hp : Real.posLog (D.lam1 ((D.chart a).γ t))⁻¹ ≤ (|Real.log C1| + L) / 2 :=
    posLog_le_of_sq_le hC1 hr1 (h1 t ht hz)
  have hUb := hU _ hz
  have hc3a : c3 ≤ |c3| := le_abs_self _
  have hUL : D.cuspU ((D.chart a).γ t) ≤ Cu * L := by
    have step1 : D.cuspU ((D.chart a).γ t) ≤ fj * (|Real.log C1| + L + |c3|) :=
      hUb.trans (mul_le_mul_of_nonneg_left (by linarith) hfj0)
    have step2 : |Real.log C1| + L + |c3| ≤ (|Real.log C1| + 1 + |c3|) * L := by
      nlinarith [abs_nonneg (Real.log C1), abs_nonneg c3]
    calc D.cuspU ((D.chart a).γ t) ≤ fj * (|Real.log C1| + L + |c3|) := step1
      _ ≤ fj * ((|Real.log C1| + 1 + |c3|) * L) := mul_le_mul_of_nonneg_left step2 hfj0
      _ = Cu * L := by rw [hCu]; ring
  have hphiL := h2 t ht hz
  have hU0 := D.cuspU_nonneg ((D.chart a).γ t)
  have hLpos : 0 ≤ L := by linarith
  have hC2L : 0 ≤ C2 * L := mul_nonneg hC2.le hLpos
  refine ⟨by nlinarith, ?_⟩
  rw [abs_le] at hphiL ⊢
  constructor <;> nlinarith
end ULogBound
end GroundTheory.Heights₂.Heights.NineStatements
