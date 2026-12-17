-- Prove2me | solution 1 for GlobalTheory.HodgeLogBd.abs_log_grSq_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:06.699776+00:00
-- url     : https://prove2.me/submissions/9d48b7e9-0e29-49c5-accd-b9b5cd753dc4

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_HodgeLogBd_grSq_le_of_quad
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.GradedNorm GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HodgeLogBd
namespace GlobalTheory.HodgeLogBd
theorem _root_.solution {m : ℕ} {M M₀ : Matrix (Fin m) (Fin m) ℂ} (hM : M.PosDef) (hM₀ : M₀.PosDef) {r C : ℝ}
    (hr : 0 < r) (h₁ : ∀ v : Fin m → ℂ, r ^ (-C) * (star v ⬝ᵥ M₀ *ᵥ v).re ≤ (star v ⬝ᵥ M *ᵥ v).re)
    (h₂ : ∀ v : Fin m → ℂ, (star v ⬝ᵥ M *ᵥ v).re ≤ r ^ C * (star v ⬝ᵥ M₀ *ᵥ v).re) (i : Fin m) :
    |Real.log (grSq M i) - Real.log (grSq M₀ i)| ≤ C * Real.log r := by
  have hp : 0 < r ^ C := Real.rpow_pos_of_pos hr C
  have e : r ^ C * r ^ (-C) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have a := grSq_le_of_quad hM hM₀ h₂ i
  have b := grSq_le_of_quad hM₀ hM (t := r ^ C) (fun v => by
    have := mul_le_mul_of_nonneg_left (h₁ v) hp.le
    rwa [← mul_assoc, e, one_mul] at this) i
  have g := grSq_pos hM i
  have g₀ := grSq_pos hM₀ i
  have la := Real.log_le_log g a
  have lb := Real.log_le_log g₀ b
  rw [Real.log_mul hp.ne' g₀.ne', Real.log_rpow hr] at la
  rw [Real.log_mul hp.ne' g.ne', Real.log_rpow hr] at lb
  rw [abs_sub_le_iff]
  constructor <;> linarith
end GlobalTheory.HodgeLogBd
