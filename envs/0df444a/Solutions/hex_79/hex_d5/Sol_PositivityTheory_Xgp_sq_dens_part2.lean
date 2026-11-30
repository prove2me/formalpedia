-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:50.692672+00:00
-- url     : https://prove2.me/submissions/8fc3b138-54e8-4a77-b65f-5c578407a113

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_f8.hex_52.Thm_PositivityTheory_Xgp_sq_dens_PH_trans
import Theorems.hex_16.hex_f7.Thm_PositivityTheory_Xgp_sq_dens_PH_sub
import Theorems.hex_2b.hex_45.Thm_PositivityTheory_Xgp_sq_dens_maDens_eq
import Theorems.hex_15.hex_78.Thm_PositivityTheory_Xgp_sq_dens_xi_cd
import Theorems.hex_51.hex_a1.Thm_P2M_PositivityTheory_Xgp_sq_dens_sum__cd_e3646a9ab3a6
import Theorems.hex_5c.hex_94.Thm_PositivityTheory_Xgp_sq_dens_K0
import Theorems.hex_c4.hex_1a.Thm_PositivityTheory_Xgp_sq_dens_KA
import Theorems.hex_df.hex_81.Thm_PositivityTheory_Xgp_sq_dens_K1
import Theorems.hex_18.hex_1e.Thm_PositivityTheory_Xgp_sq_dens_wcoef_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution (c : σ → ℝ) (hc : c a₀ = 0) (n k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < k) (z : Fin (d + 2) → ℂ)
    (hz : Fin.tail (Fin.tail z) ∈ Q.U n) :
    paramDens (fun r => sumPot (Q.wcoef c k i r) Q.SW.potH) (Q.ΦW n) z = maDens (let u : ℕ → Fin 2 → ℝ := (fun (i : ℕ) (r : ℕ) (c : Fin 2) => if r = 0 then (![1, -1] : Fin 2 → ℝ) c else if r = 1 then (![0, 1] : Fin 2 → ℝ) c else if r < 2 + 2 * i then (![1, 0] : Fin 2 → ℝ) c else (![0, 1] : Fin 2 → ℝ) c) i; fun (r : Fin (d + 2)) (z' : Fin (d + 2) → ℂ) => if (r : ℕ) < 2 * k then u r 0 * xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 0) + u r 1 * xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1) else ∑ a, c a * Q.α n a (Fin.tail (Fin.tail z'))) z := by
  unfold paramDens
  refine (maDens_eq _ (fun (r : Fin (d + 2)) (z' : Fin (d + 2) → ℂ) =>
    if (r : ℕ) = 0 then xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 0) - xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1)
    else if (r : ℕ) = 1 then xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1)
    else if (r : ℕ) < 2 + 2 * i then xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 0)
    else if (r : ℕ) < 2 * k then xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1)
    else ∑ a, c a * Q.α n a (Fin.tail (Fin.tail z'))) z ?_ ?_).trans (congrArg (fun F => maDens F z) ?_)
  · intro r
    simp only [sumPot]
    rw [wcoef_eq Q c k i hk r]
    by_cases h0 : (r : ℕ) = 0
    · simp only [h0, ↓reduceIte, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact (K0 Q n hz).sub (K1 Q n hz)
    · by_cases h1 : (r : ℕ) = 1
      · simp only [h0, h1, ↓reduceIte]
        exact K1 Q n hz
      · by_cases h2 : (r : ℕ) < 2 + 2 * i
        · simp only [h0, h1, h2, ↓reduceIte]
          exact K0 Q n hz
        · by_cases h3 : (r : ℕ) < 2 * k
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            exact K1 Q n hz
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            exact KA Q n c hc hz
  · intro r
    have hx0 : ContDiffAt ℝ 2 (fun z' : Fin (d + 2) → ℂ => xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 0)) z :=
      xi_cd Q n (fun m : Fin d => m.succ.succ) 0 hz
    have hx1 : ContDiffAt ℝ 2 (fun z' : Fin (d + 2) → ℂ => xiPot (Q.G n (Fin.tail (Fin.tail z'))) (z' 1)) z :=
      xi_cd Q n (fun m : Fin d => m.succ.succ) 1 hz
    have hA : ContDiffAt ℝ 2 (fun z' : Fin (d + 2) → ℂ => ∑ a, c a * Q.α n a (Fin.tail (Fin.tail z'))) z :=
      sumα_cd Q n c (fun m : Fin d => m.succ.succ) hz
    by_cases h0 : (r : ℕ) = 0
    · simp only [h0, ↓reduceIte]
      exact hx0.sub hx1
    · by_cases h1 : (r : ℕ) = 1
      · simp only [h0, h1, ↓reduceIte]
        exact hx1
      · by_cases h2 : (r : ℕ) < 2 + 2 * i
        · simp only [h0, h1, h2, ↓reduceIte]
          exact hx0
        · by_cases h3 : (r : ℕ) < 2 * k
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            exact hx1
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            exact hA
  · funext r z'
    dsimp only
    by_cases h0 : (r : ℕ) = 0
    · have : 0 < k := by omega
      simp [h0, this]
      try ring
    · by_cases h1 : (r : ℕ) = 1
      · have : 1 < 2 * k := by omega
        simp [h1, this]
      · by_cases h2 : (r : ℕ) < 2 + 2 * i
        · have : (r : ℕ) < 2 * k := by omega
          simp [h0, h1, h2, this]
        · by_cases h3 : (r : ℕ) < 2 * k
          · simp [h0, h1, h2, h3]
          · simp [h0, h1, h2, h3]
end PositivityTheory.Xgp.sq_dens
