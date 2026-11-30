-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_diag.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:58.323263+00:00
-- url     : https://prove2.me/submissions/9392077e-9ef6-42bc-afd1-9081dd500288

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
import Theorems.hex_ca.hex_ea.Thm_P2M_PositivityTheory_Xgp_sq_diag_isMultiHomog_X_pow__358a57ef424a
import Theorems.hex_fd.hex_a6.Thm_PositivityTheory_Xgp_sq_diag_divCycle_eq
import Theorems.hex_c4.hex_83.Thm_P2M_PositivityTheory_Xgp_sq_diag___ne_9b17045cbd8c
import Theorems.hex_2c.hex_93.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagPull_divCycle_eq_b3ebe5418455


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_diag
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ} {k₀ : K}
  {xi2 : K → ℤ} (Q : AlgSq P d k₀ xi2)
open Classical
namespace PositivityTheory.Xgp.sq_diag
theorem _root_.solution (n : ℕ) (i : ι k₀) (hi0 : (X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) ∉ Q.Δ)
    (hi1 : (X (Q.v 1 ⟨k₀, i⟩) : MRing Q.ιW) ∉ Q.Δ) (B₀ B₁ : HermLine Q.ιW)
    (hdeg : ∀ k, B₀.a k - B₁.a k = (if k = Q.κ 0 k₀ then (n : ℤ) else 0) - (if k = Q.κ 1 k₀ then (n : ℤ) else 0))
    (hnorm : ∀ z ∈ mcPts Q.Δ, ‖z (Q.v 0 ⟨k₀, i⟩)‖ ^ n * B₁.h z = ‖z (Q.v 1 ⟨k₀, i⟩)‖ ^ n * B₀.h z) :
    VertClose Q.Δ ∅ (fun _ => 0) B₀ B₁ := by
  classical
  have hV : Q.Δ.IsPrime := Q.arithΔ.2.1.1
  have h0 : IsMultiHomog ((X (Q.v 0 ⟨k₀, i⟩) : MRing Q.ιW) ^ n) (Pi.single (Q.κ 0 k₀) n) := by
    have := isMultiHomog_X_pow' (ι' := Q.ιW) (Q.v 0 ⟨k₀, i⟩).1 (Q.v 0 ⟨k₀, i⟩).2 n
    rw [Sigma.eta, (Q.block 0).2.2.1] at this
    exact this
  have h1 : IsMultiHomog ((X (Q.v 1 ⟨k₀, i⟩) : MRing Q.ιW) ^ n) (Pi.single (Q.κ 1 k₀) n) := by
    have := isMultiHomog_X_pow' (ι' := Q.ιW) (Q.v 1 ⟨k₀, i⟩).1 (Q.v 1 ⟨k₀, i⟩).2 n
    rw [Sigma.eta, (Q.block 1).2.2.1] at this
    exact this
  refine ⟨_, _, _, _, h0, h1, fun h => hi0 (hV.mem_of_pow_mem _ h), fun h => hi1 (hV.mem_of_pow_mem _ h),
    fun k => ?_, fun z hz => ?_, fun W _ => by rw [divCycle_eq Q n i], fun W h => by simp at h⟩
  · rw [hdeg k]
    by_cases ha : k = Q.κ 0 k₀
    · subst ha
      have hb : ¬ Q.κ 0 k₀ = Q.κ 1 k₀ := κ_ne Q
      simp [Pi.single_apply, hb]
    · by_cases hb : k = Q.κ 1 k₀
      · subst hb
        simp [Pi.single_apply, ha]
      · simp [Pi.single_apply, ha, hb]
  · simp only [map_pow, map_X, eval_X, norm_pow]
    exact hnorm z hz
end PositivityTheory.Xgp.sq_diag
