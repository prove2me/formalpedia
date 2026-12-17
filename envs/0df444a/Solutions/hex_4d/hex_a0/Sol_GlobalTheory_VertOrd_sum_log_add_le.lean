-- Prove2me | solution 1 for GlobalTheory.VertOrd.sum_log_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:44:51.153915+00:00
-- url     : https://prove2.me/submissions/9f142fef-90f8-4fc7-acd6-bea84336112f

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfIntegralValuationBound
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightBoundedByPrimeWeights
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertOrd
namespace GlobalTheory.VertOrd
theorem _root_.solution (S : Finset ℕ) (a : ℕ → ℝ) (m : ℕ → ℕ) (n : ℕ) (W : ℕ → ℝ)
    (hW : ∀ l ∈ S, 0 < W l ∧ W l ≤ 1) (l₀ : ℕ) (lg : ℝ) (hm : ∀ l ∈ S, n * a l ≤ m l)
    (hlg : |lg| ≤ (if l₀ ∈ S then a l₀ else 0) * -Real.log (W l₀)) :
    ∑ l ∈ S, (m l : ℝ) * Real.log (W l) + n * |lg| ≤ 0 := by
  have hneg : ∀ l ∈ S, Real.log (W l) ≤ 0 := fun l hl => Real.log_nonpos (hW l hl).1.le (hW l hl).2
  have hterm : ∀ l ∈ S, (m l : ℝ) * Real.log (W l) ≤ 0 := fun l hl =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hneg l hl)
  split_ifs at hlg with h0
  · have h1 : ∑ l ∈ S, (m l : ℝ) * Real.log (W l) ≤ m l₀ * Real.log (W l₀) := by
      have := Finset.single_le_sum (f := fun l => -((m l : ℝ) * Real.log (W l)))
        (fun l hl => neg_nonneg.2 (hterm l hl)) h0
      rw [Finset.sum_neg_distrib] at this
      linarith
    have h2 : (m l₀ : ℝ) * Real.log (W l₀) ≤ n * a l₀ * Real.log (W l₀) :=
      mul_le_mul_of_nonpos_right (hm l₀ h0) (hneg l₀ h0)
    have h3 : (n : ℝ) * |lg| ≤ n * (a l₀ * -Real.log (W l₀)) :=
      mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg n)
    have h4 : (n : ℝ) * (a l₀ * -Real.log (W l₀)) = -(n * a l₀ * Real.log (W l₀)) := by ring
    linarith
  · rw [zero_mul] at hlg
    have h1 : ∑ l ∈ S, (m l : ℝ) * Real.log (W l) ≤ 0 := Finset.sum_nonpos hterm
    have h2 : |lg| = 0 := le_antisymm hlg (abs_nonneg _)
    rw [h2, mul_zero]
    linarith
end GlobalTheory.VertOrd
