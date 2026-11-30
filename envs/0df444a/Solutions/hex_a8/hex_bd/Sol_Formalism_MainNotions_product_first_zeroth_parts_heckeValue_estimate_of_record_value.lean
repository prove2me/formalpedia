-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.heckeValue_estimate_of_record_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:35:13.288706+00:00
-- url     : https://prove2.me/submissions/2b2d2363-cacb-4113-bc50-f9a215cbba2f

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_01.hex_11.Thm_Formalism_MainNotions_product_first_zeroth_parts_K_ram
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) (h : LevelChainUOperatorCommutation D u) (hK : KDia D u) (hKF : KFi D u) : Conclusion4 D u C := by
  intro i hi v
  obtain ⟨s, hs⟩ := D.R.t_odd
  have hpow : (((D.mem u).A.T : ℝ) ^ (((D.R.t : ℝ) + 1) / 2) : ℝ) = ((D.mem u).A.T : ℝ) ^ (s + 1) := by
    rw [← Real.rpow_natCast]; congr 1; rw [hs]; push_cast; ring
  refine ⟨⟨(((D.mem u).A.T : ℕ) : D.what₂.LL) ^ (s + 1), fun φ hφ => ?_, fun σ => ?_, fun w hw => ?_⟩,
    hK i hi v, K_ram hK hKF i hi⟩
  · rw [h i hi v φ hφ, hpow, map_pow, map_natCast]; push_cast; rfl
  · rw [hpow, map_pow, map_natCast, norm_pow, Complex.norm_natCast]
  · refine ⟨((s + 1 : ℕ) : ℤ) * (D.what₂.places.ramIdx w : ℤ), ?_, ?_⟩
    · rw [AddValuation.map_pow, ← (show D.what₂.places.resChar w = (D.mem u).A.T from hw),
        D.what₂.places.val_resChar w]
      rw [← (nsmul_eq_mul (s + 1) (D.what₂.places.ramIdx w : ℤ)), WithTop.coe_nsmul]
    · have he : (0 : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) := Nat.cast_nonneg _
      have hW : (0 : ℝ) ≤ (Wt D u ((D.fm u).tauOf w v) : ℝ) := Nat.cast_nonneg _
      have hN : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := Nat.cast_nonneg _
      have ht : (D.R.t : ℝ) = 2 * s + 1 := by rw [hs]; push_cast; ring
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      push_cast
      rw [abs_of_nonneg (by positivity), mul_comm]
      apply mul_le_mul_of_nonneg_left _ he
      have := mul_nonneg hC hN
      rw [ht]; linarith
end Formalism.MainNotions.product_first_zeroth_parts
