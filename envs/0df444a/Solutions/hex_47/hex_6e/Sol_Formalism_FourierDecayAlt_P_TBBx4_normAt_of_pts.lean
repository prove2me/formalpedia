-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx4.normAt_of_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:41:43.774851+00:00
-- url     : https://prove2.me/submissions/da4d0fe9-fb38-4593-845f-066fbe18db92

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Theorems.hex_f1.hex_fa.Thm_Formalism_FourierDecayAlt_P_TBBx4_hs_le_of_adj
import Theorems.hex_bf.hex_50.Thm_Formalism_FourierDecayAlt_P_TBBx4_hs_comp_le
import Theorems.hex_d1.hex_51.Thm_Formalism_FourierDecayAlt_P_TBBx4_hsVec_real_smul_sq
import Theorems.hex_23.hex_72.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_zero_of
import Theorems.hex_66.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_nonneg
import Theorems.hex_53.hex_ff.Thm_Formalism_FourierDecayAlt_P_TBBx4_Gp_le
import Theorems.hex_51.hex_48.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_Ew_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx4
open MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB
open scoped ENNReal ComplexConjugate
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.TBBx4
theorem _root_.solution (p : KB.Pl P Wp Wq) (f Fp Fm : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (Ap Am : C.LPt → (Wq →L[ℂ] Wq)) (b : ℝ) (n₀ p₀ : ℕ)
    (hVp : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ →
      p.V Fp γ = ((Gp p γ ^ p₀ : ℝ) : ℂ) • (p.V f γ).comp (Ap γ))
    (hVm : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ →
      p.V Fm γ = ((Gp p γ ^ p₀ : ℝ) : ℂ) • (p.V f γ).comp (Am γ))
    (hlow : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ∀ v : Wq,
      ‖v‖ ^ 2 ≤ (3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ *
        (‖(ContinuousLinearMap.adjoint (Ap γ)) v‖ ^ 2 + ‖(ContinuousLinearMap.adjoint (Am γ)) v‖ ^ 2))
    (hnp : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ‖Ap γ‖ ^ 2 ≤ (Gp p γ / Tq p) ^ n₀)
    (hnm : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ‖Am γ‖ ^ 2 ≤ (Gp p γ / Tq p) ^ n₀) :
    NormAt p f Fp Fm b n₀ p₀ := by
  constructor
  · intro γ hγ hG
    rw [TBBx2.Tri.Ew_top p f hγ, TBBx2.Tri.Ew_top p Fp hγ, TBBx2.Tri.Ew_top p Fm hγ, hVp γ hγ hG, hVm γ hγ hG,
      hsVec_real_smul_sq, hsVec_real_smul_sq]
    have hl := hs_le_of_adj (p.V f γ) (Ap γ) (Am γ) _ (hlow γ hγ hG)
    set n := Real.sqrt (nPt P.k P.r (TTp p) γ) * Real.sqrt (nPt P.k P.r (TTp p) γ)
    have hn : 0 ≤ n := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    set K := (3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀
    have hGp : (Gp p γ)⁻¹ ^ (2 * p₀) * (Gp p γ ^ p₀) ^ 2 = 1 := by
      rw [← pow_mul, inv_pow, mul_comm p₀ 2]
      exact inv_mul_cancel₀ (pow_ne_zero _ hG.ne')
    calc n * ‖B.hsVec (p.V f γ)‖ ^ 2
        ≤ n * (K * (‖B.hsVec ((p.V f γ).comp (Ap γ))‖ ^ 2 + ‖B.hsVec ((p.V f γ).comp (Am γ))‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hl hn
      _ = K * (Gp p γ)⁻¹ ^ (2 * p₀) *
            (n * ((Gp p γ ^ p₀) ^ 2 * ‖B.hsVec ((p.V f γ).comp (Ap γ))‖ ^ 2) +
              n * ((Gp p γ ^ p₀) ^ 2 * ‖B.hsVec ((p.V f γ).comp (Am γ))‖ ^ 2)) := by
          have e : K * (Gp p γ)⁻¹ ^ (2 * p₀) *
              (n * ((Gp p γ ^ p₀) ^ 2 * ‖B.hsVec ((p.V f γ).comp (Ap γ))‖ ^ 2) +
                n * ((Gp p γ ^ p₀) ^ 2 * ‖B.hsVec ((p.V f γ).comp (Am γ))‖ ^ 2)) =
              n * (K * (‖B.hsVec ((p.V f γ).comp (Ap γ))‖ ^ 2 + ‖B.hsVec ((p.V f γ).comp (Am γ))‖ ^ 2)) *
                ((Gp p γ)⁻¹ ^ (2 * p₀) * (Gp p γ ^ p₀) ^ 2) := by ring
          rw [e, hGp, mul_one]
  · intro c F hF
    have hF' : F = Fp ∨ F = Fm := by simpa using hF
    have hT : 0 < Tq p := p.T.base.T'_pos
    by_cases hγ : D.IsLocPt (bigPt P.r c) (P.r + 1) ∧ 0 < Gp p (bigPt P.r c)
    · obtain ⟨hl, hG⟩ := hγ
      obtain ⟨A, hVF, hA⟩ : ∃ A : Wq →L[ℂ] Wq, p.V F (bigPt P.r c) =
          ((Gp p (bigPt P.r c) ^ p₀ : ℝ) : ℂ) • (p.V f (bigPt P.r c)).comp A ∧
          ‖A‖ ^ 2 ≤ (Gp p (bigPt P.r c) / Tq p) ^ n₀ := by
        rcases hF' with rfl | rfl
        · exact ⟨_, hVp _ hl hG, hnp _ hl hG⟩
        · exact ⟨_, hVm _ hl hG, hnm _ hl hG⟩
      rw [TBBx2.Tri.Ew_top p F hl, TBBx2.Tri.Ew_top p f hl, hVF, hsVec_real_smul_sq]
      set n := Real.sqrt (nPt P.k P.r (TTp p) (bigPt P.r c)) * Real.sqrt (nPt P.k P.r (TTp p) (bigPt P.r c))
      have hn : 0 ≤ n := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      set g := Gp p (bigPt P.r c)
      set X := B.hsVec (p.V f (bigPt P.r c))
      set d := ‖(D.ptMatN (bigPt P.r c) (P.r + 1)).det‖
      have hgd : g ≤ d ^ 2 := Gp_le p (bigPt P.r c)
      have h1 : ‖B.hsVec ((p.V f (bigPt P.r c)).comp A)‖ ^ 2 ≤ (g / Tq p) ^ n₀ * ‖X‖ ^ 2 :=
        (hs_comp_le _ A).trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      have h2 : (g ^ p₀) ^ 2 * (g / Tq p) ^ n₀ ≤ (d ^ 2) ^ (2 * p₀ + n₀) * (Tq p)⁻¹ ^ n₀ := by
        have e : (g ^ p₀) ^ 2 * (g / Tq p) ^ n₀ = g ^ (2 * p₀ + n₀) * (Tq p)⁻¹ ^ n₀ := by
          rw [div_eq_mul_inv, mul_pow, ← pow_mul, pow_add, mul_comm p₀ 2]
          ring
        rw [e]
        gcongr
      calc n * ((g ^ p₀) ^ 2 * ‖B.hsVec ((p.V f (bigPt P.r c)).comp A)‖ ^ 2)
          ≤ n * ((g ^ p₀) ^ 2 * ((g / Tq p) ^ n₀ * ‖X‖ ^ 2)) := by gcongr
        _ = ((g ^ p₀) ^ 2 * (g / Tq p) ^ n₀) * (n * ‖X‖ ^ 2) := by ring
        _ ≤ ((d ^ 2) ^ (2 * p₀ + n₀) * (Tq p)⁻¹ ^ n₀) * (n * ‖X‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg hn (sq_nonneg _))
        _ = d ^ (2 * (2 * p₀ + n₀)) * (Tq p)⁻¹ ^ n₀ * (n * ‖X‖ ^ 2) := by rw [pow_mul]
    · rw [ew_zero_of p F hγ]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (ew_nonneg p f _)
end Formalism.FourierDecayAlt.P.TBBx4
