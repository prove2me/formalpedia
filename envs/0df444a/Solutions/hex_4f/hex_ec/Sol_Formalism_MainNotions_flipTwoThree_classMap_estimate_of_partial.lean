-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.classMap_estimate_of_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:48:31.201136+00:00
-- url     : https://prove2.me/submissions/3a95eab2-1827-4b0d-bf81-c8301bcd2fbc

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_numbers_of_nums
import Theorems.hex_f0.hex_a9.Thm_Formalism_MainNotions_flipTwoThree_tops_card
import Theorems.hex_e9.hex_44.Thm_Formalism_MainNotions_flipTwoThree_col_setup
import Theorems.hex_a7.hex_85.Thm_Formalism_MainNotions_flipTwoThree_arith6
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_53.hex_fa.Thm_Formalism_HermitianLattices_TraceIntegrality_zeta_proposition_third
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn C5 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), max Cn 1 ≤ x → SlopeMaxOpenPart D C5 → Conclusion6 D Cn C x := by
  classical
  obtain ⟨C, hC⟩ := Formalism.HermitianLattices.TraceIntegrality.zeta_proposition_third (2 * max Cn 0 + 4) (by positivity)
  refine ⟨max C 0 * max Cn 1 * max 1 (C5 / (2 * max Cn 0 + 4)), fun D x hx hZ u b L b' Sc eta hN hW Y => ?_⟩
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  rw [max_eq_left hCn] at hC ⊢
  set K := max Cn 1 with hK
  set K' := max 1 (C5 / (2 * Cn + 4)) with hK'
  have hC0 : 0 < 2 * Cn + 4 := by linarith
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK'0 : 0 < K' := by linarith
  have hC5 : C5 ≤ K' * (2 * Cn + 4) := by
    have : C5 / (2 * Cn + 4) ≤ K' := le_max_right _ _
    rwa [div_le_iff₀ hC0] at this
  have hSc : 1 ≤ Sc := hN.2.2.2.2.2.2.1
  have hb0 : 0 < b := hN.1
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 : 1 ≤ D.host.v := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨κ, lam, hκ, hanti, hwt, hwtp, hp1, hlk, ht0, ht1, ht2, hn1, hn2, hn3⟩ :=
    col_setup D u Cn x b L b' Sc eta K hK1 (le_max_left _ _) hN hW
  have hNum := numbers_of_nums K hK1 hx hN
  rw [hκ] at hNum
  have hkR : (D.R.k : ℝ) = ((κ + 1 : ℕ) : ℝ) + 1 := by rw [hκ]; push_cast; ring
  have hf : (Fintype.card D.what₂.Tau : ℝ) = D.R.f := by rw [D.what₂.card_Tau]
  have hmax := hZ u Y
  unfold SlopeMax at hmax
  set mM := ((D.fm u).lat 0).muMax with hmM
  set lT := Real.log (Tu D u) with hlT
  have hlT0 : 0 ≤ lT := Real.log_natCast_nonneg _
  have hk1 : (1 : ℝ) ≤ (D.R.k : ℝ) := by rw [hkR]; have : (0 : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by positivity
                                         linarith
  have hlkv : 0 ≤ Real.log ((D.R.k : ℝ) * D.host.v) := Real.log_nonneg (by nlinarith)
  have hplus0 : ∀ τ i, 0 ≤ plus (lam τ) i := fun τ i => by
    unfold plus
    have := hanti τ (Fin.le_last i)
    omega
  have hwp0 : ∀ τ, (0 : ℝ) ≤ (wt (plus (lam τ)) : ℝ) := fun τ => by
    have : 0 ≤ wt (plus (lam τ)) := Finset.sum_nonneg fun i _ => hplus0 τ i
    exact_mod_cast this
  have hterm : ∀ τ, colAbsP D u τ * (C5 * Real.log (D.R.k * D.host.v)) +
      (D.R.k : ℝ) ^ 2 * Real.log (firstColumnSpread D u τ + D.R.k) + |(lamCol D u τ (D.R.k - 1) : ℝ)| * lT ≤
      K' * ((wt (plus (lam τ)) : ℝ) * ((2 * Cn + 4) * Real.log ((((κ + 1 : ℕ) : ℝ) + 1) * D.host.v))
        + (((κ + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.log ((plus (lam τ) 0 : ℝ) + ((κ + 1 : ℕ) : ℝ) + 1)
        + |(lam τ (Fin.last (κ + 1)) : ℝ)| * lT) := fun τ => by
    have e : ((plus (lam τ) 0 : ℤ) : ℝ) + ((κ + 1 : ℕ) : ℝ) + 1 =
        ((plus (lam τ) 0 : ℤ) : ℝ) + (((κ + 1 : ℕ) : ℝ) + 1) := by ring
    rw [e, ← hkR, hwtp τ, hp1 τ, hlk τ]
    have hp0 : (0 : ℝ) ≤ ((plus (lam τ) 0 : ℤ) : ℝ) := by exact_mod_cast hplus0 τ 0
    have hlog : 0 ≤ Real.log (((plus (lam τ) 0 : ℤ) : ℝ) + D.R.k) := Real.log_nonneg (by linarith)
    have t1 : (wt (plus (lam τ)) : ℝ) * (C5 * Real.log (D.R.k * D.host.v)) ≤
        K' * ((wt (plus (lam τ)) : ℝ) * ((2 * Cn + 4) * Real.log (D.R.k * D.host.v))) := by
      calc (wt (plus (lam τ)) : ℝ) * (C5 * Real.log (D.R.k * D.host.v))
          = C5 * ((wt (plus (lam τ)) : ℝ) * Real.log (D.R.k * D.host.v)) := by ring
        _ ≤ K' * (2 * Cn + 4) * ((wt (plus (lam τ)) : ℝ) * Real.log (D.R.k * D.host.v)) :=
            mul_le_mul_of_nonneg_right hC5 (mul_nonneg (hwp0 τ) hlkv)
        _ = _ := by ring
    have t2 : (D.R.k : ℝ) ^ 2 * Real.log (((plus (lam τ) 0 : ℤ) : ℝ) + D.R.k) ≤
        K' * ((D.R.k : ℝ) ^ 2 * Real.log (((plus (lam τ) 0 : ℤ) : ℝ) + D.R.k)) :=
      le_mul_of_one_le_left (by positivity) hK'1
    have t3 : |(lam τ (Fin.last (κ + 1)) : ℝ)| * lT ≤ K' * (|(lam τ (Fin.last (κ + 1)) : ℝ)| * lT) :=
      le_mul_of_one_le_left (by positivity) hK'1
    linarith
  have hmax2 := le_trans hmax (Finset.sum_le_sum fun τ _ => hterm τ)
  rw [← Finset.mul_sum] at hmax2
  have key := hC D.what₂.Tau Unit (tops D) (κ + 1) D.R.m D.R.t (D.R.N D.R.m) lam (aT D u) (bT D u)
    (x * b) b' L D.host.v lT (Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) eta (K * Sc) (mM / K')
    (fun _ => ∑ τ, ((wt (plus (lam τ)) : ℝ) * ((2 * Cn + 4) * Real.log ((((κ + 1 : ℕ) : ℝ) + 1) * D.host.v))
        + (((κ + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.log ((plus (lam τ) 0 : ℝ) + ((κ + 1 : ℕ) : ℝ) + 1)
        + |(lam τ (Fin.last (κ + 1)) : ℝ)| * lT))
    hNum hanti ht0 ht2
    (fun τ hτ => by
      have h1 := (ht0 τ hτ).2.2.1
      unfold bT at h1 ⊢
      rw [hlk τ] at h1 ⊢
      rw [abs_of_nonpos (by linarith)])
    hn1 hn3 ⟨(), by rw [div_le_iff₀ hK'0]; linarith⟩ (fun _ => le_rfl)
  rw [← hkR, hf, tops_card, div_le_iff₀ hK'0] at key
  have ar := arith6 C K (D.host.TT.card : ℝ) (x * b) (Real.log ((D.R.k : ℝ) * D.host.v)) D.R.f D.R.k b' Sc lT L hK1
    (by positivity) (by positivity) hlkv (by positivity) (by positivity) (by linarith) (by linarith) hlT0 (by linarith)
  have := le_trans key (mul_le_mul_of_nonneg_right ar hK'0.le)
  refine le_trans this (le_of_eq ?_)
  ring
end Formalism.MainNotions.flipTwoThree
