-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP2.thmBpOfPartsSh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:15:37.227014+00:00
-- url     : https://prove2.me/submissions/72db05c4-c4c0-4cb0-a501-fe4ef0d2529c

import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Theorems.hex_77.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutBP2_gp_eq
import Theorems.hex_d8.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP2_norm_sq_le_shifted
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
open scoped ENNReal
noncomputable section
section sh
variable {P : M.Par} {Wp Wq Wqp Wqm : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp]
  [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm]
  {up up' um um' : ℕ → ℝ}
end sh
private theorem pow_mul_le_pow_of_param_bounds (C₃ CΛ C₀ C₂ Cκ : ℝ) (hC₃ : 0 ≤ C₃) (hCΛ : 0 ≤ CΛ) (hC₀ : 1 / 2 ≤ C₀)
    (hC₂ : 0 < C₂) (m : ℕ) (hm : C₂ ≤ 3 ^ m) (r n₀ p₀ : ℕ) (b Λ κ₀ : ℝ) (hb : 3 ≤ b) (hΛ : 1 ≤ Λ)
    (hΛb : Λ ≤ b ^ (CΛ * ((2 * r + 2 : ℕ) : ℝ))) (hκ : 0 < κ₀)
    (hκb : κ₀ ≤ b ^ (Cκ * ((2 * r + 2 : ℕ) : ℝ) ^ 2)) (hn : n₀ ≤ 30 * (r + 1) ^ 2 + 6)
    (hp : (p₀ : ℝ) ≤ C₀ * (3 * ((r : ℝ) + 1)) + 1) :
    (3 * b) ^ (2 * n₀) * 2 * (κ₀ * (C₂ * Λ ^ 2) ^ (r + 1)) *
        b ^ (2 * C₃ * ((2 * r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ)) ≤
      b ^ ((37 + |Cκ| + m + 2 * CΛ + 2 * C₃ * (3 * C₀ + 10)) * ((2 * r + 2 : ℕ) : ℝ) ^ 4) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hN : ((2 * r + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
  have ha : ((2 * p₀ + n₀ : ℕ) : ℝ) = 2 * (p₀ : ℝ) + n₀ := by push_cast; ring
  rw [ha]
  rw [hN] at hΛb hκb ⊢
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn' : (n₀ : ℝ) ≤ 30 * ((r : ℝ) + 1) ^ 2 + 6 := by exact_mod_cast hn
  have e1 : (3 * b) ^ (2 * n₀) ≤ b ^ (4 * (n₀ : ℝ)) := by
    have : b ^ (4 * (n₀ : ℝ)) = (b ^ 2) ^ (2 * n₀) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      ring_nf
    rw [this]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have e2 : (2 : ℝ) ≤ b ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  have e3 : κ₀ ≤ b ^ (|Cκ| * (2 * (r : ℝ) + 2) ^ 2) :=
    hκb.trans (Real.rpow_le_rpow_of_exponent_le hb1
      (mul_le_mul_of_nonneg_right (le_abs_self Cκ) (sq_nonneg _)))
  have e4 : (C₂ * Λ ^ 2) ^ (r + 1) ≤ b ^ (((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2)) * ((r : ℝ) + 1)) := by
    have h1 : C₂ ≤ b ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact hm.trans (pow_le_pow_left₀ (by norm_num) hb m)
    have h2 : Λ ^ 2 ≤ b ^ (2 * CΛ * (2 * (r : ℝ) + 2)) := by
      have : b ^ (2 * CΛ * (2 * (r : ℝ) + 2)) = (b ^ (CΛ * (2 * (r : ℝ) + 2))) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        push_cast
        ring_nf
      rw [this]
      exact pow_le_pow_left₀ (by linarith) hΛb 2
    have h3 : C₂ * Λ ^ 2 ≤ b ^ ((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2)) := by
      rw [Real.rpow_add hb0]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (C₂ * Λ ^ 2) ^ (r + 1) ≤ (b ^ ((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2))) ^ (r + 1) :=
          pow_le_pow_left₀ (by positivity) h3 _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        push_cast
        ring_nf
  calc (3 * b) ^ (2 * n₀) * 2 * (κ₀ * (C₂ * Λ ^ 2) ^ (r + 1)) *
        b ^ (2 * C₃ * (2 * (r : ℝ) + 2) ^ 2 * (2 * (p₀ : ℝ) + n₀))
      ≤ b ^ (4 * (n₀ : ℝ)) * b ^ (1 : ℝ) *
          (b ^ (|Cκ| * (2 * (r : ℝ) + 2) ^ 2) *
            b ^ (((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2)) * ((r : ℝ) + 1))) *
          b ^ (2 * C₃ * (2 * (r : ℝ) + 2) ^ 2 * (2 * (p₀ : ℝ) + n₀)) := by
        gcongr
    _ = b ^ (4 * (n₀ : ℝ) + 1 + (|Cκ| * (2 * (r : ℝ) + 2) ^ 2 +
          ((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2)) * ((r : ℝ) + 1)) +
          2 * C₃ * (2 * (r : ℝ) + 2) ^ 2 * (2 * (p₀ : ℝ) + n₀)) := by
        rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_add hb0]
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hb1
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hk0 : 0 ≤ |Cκ| := abs_nonneg Cκ
        have hs : 1 ≤ (r : ℝ) + 1 := by linarith
        have hs2 : (r + 1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith
        have hs4 : ((r : ℝ) + 1) ^ 2 ≤ ((r : ℝ) + 1) ^ 4 := by
          have h22 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by linarith
          have : ((r : ℝ) + 1) ^ 4 = ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2 := by ring
          rw [this]
          nlinarith
        have hN2 : (2 * (r : ℝ) + 2) ^ 2 ≤ (2 * (r : ℝ) + 2) ^ 4 := by linarith
        have p1 : 4 * (n₀ : ℝ) + 1 ≤ 37 * (2 * (r : ℝ) + 2) ^ 4 := by linarith
        have p2 : |Cκ| * (2 * (r : ℝ) + 2) ^ 2 ≤ |Cκ| * (2 * (r : ℝ) + 2) ^ 4 :=
          mul_le_mul_of_nonneg_left hN2 hk0
        have p3 : ((m : ℝ) + 2 * CΛ * (2 * (r : ℝ) + 2)) * ((r : ℝ) + 1) ≤
            ((m : ℝ) + 2 * CΛ) * (2 * (r : ℝ) + 2) ^ 4 := by
          have q1 : (m : ℝ) * ((r : ℝ) + 1) ≤ m * (2 * (r : ℝ) + 2) ^ 4 := by
            apply mul_le_mul_of_nonneg_left _ hm0
            linarith
          have q2 : CΛ * ((2 * (r : ℝ) + 2) * ((r : ℝ) + 1)) ≤ CΛ * (2 * (r : ℝ) + 2) ^ 4 := by
            apply mul_le_mul_of_nonneg_left _ hCΛ
            linarith
          linarith
        have hA : 2 * (p₀ : ℝ) + n₀ ≤ (3 * C₀ + 10) * (2 * (r : ℝ) + 2) ^ 2 := by
          have : C₀ * (2 * (r : ℝ) + 2) ≤ C₀ * (2 * (r : ℝ) + 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith
          linarith
        have p4 : 2 * C₃ * (2 * (r : ℝ) + 2) ^ 2 * (2 * (p₀ : ℝ) + n₀) ≤
            2 * C₃ * (3 * C₀ + 10) * (2 * (r : ℝ) + 2) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * C₃ * (2 * (r : ℝ) + 2) ^ 2)
          linarith
        linarith
section dec
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end dec
end
end Formalism.FourierDecayAlt.P.CutBP2
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
open scoped ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP2
theorem _root_.solution (C₃ CΛ C₀ C₂ Cκ : ℝ) (hC₃ : 0 ≤ C₃) (hCΛ : 0 ≤ CΛ) (hC₀ : 1 / 2 ≤ C₀) (hC₂ : 0 < C₂) :
    ∃ C₄ : ℝ, ∀ (P : M.Par) (Wp Wq Wqp Wqm : Type)
      [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
      [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
      [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp]
      [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm]
      (up up' um um' : ℕ → ℝ) (p : KB.Pl P Wp Wq) (pp : KB.Pl (shP P up up') Wp Wqp)
      (pm : KB.Pl (shP P um um') Wp Wqm) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
      (Fp : B.Mat P.k P.r → (Wqp →L[ℂ] Wp)) (Fm : B.Mat P.k P.r → (Wqm →L[ℂ] Wp)) (b Λ κ₀ : ℝ) (n₀ p₀ : ℕ),
      3 ≤ b → 1 ≤ Λ → Λ ≤ b ^ (CΛ * ((2 * P.r + 2 : ℕ) : ℝ)) → 0 < κ₀ →
      κ₀ ≤ b ^ (Cκ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2) → 1 ≤ Tq p →
      n₀ ≤ 30 * (P.r + 1) ^ 2 + 6 → (p₀ : ℝ) ≤ C₀ * (3 * ((P.r : ℝ) + 1)) + 1 →
      TTp pp = TTp p → TTp pm = TTp p →
      NormAtSh p pp pm f Fp Fm b n₀ p₀ → PtBound pp Fp (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) →
      PtBound pm Fm (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) → RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → ThmBpAt p f b C₄ n₀ p₀ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C₂ (by norm_num : (1 : ℝ) < 3)
  refine ⟨37 + |Cκ| + m + 2 * CΛ + 2 * C₃ * (3 * C₀ + 10), ?_⟩
  intro P Wp Wq Wqp Wqm _ _ _ _ _ _ _ _ _ _ _ _ up up' um um' p pp pm f Fp Fm b Λ κ₀ n₀ p₀
    hb hΛ hΛb hκ hκb hT hn hp hpp hpm hNA hPp hPm hR
  unfold ThmBpAt
  intro γ hγ hG
  have hGp : Gp pp γ = Gp p γ := gp_eq p pp hpp γ
  have hGm : Gp pm γ = Gp p γ := gp_eq p pm hpm γ
  have hb0 : 0 < b := by linarith
  have hT0 : 0 < Tq p := by linarith
  have hK : 0 ≤ κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1) := by positivity
  have hTn : 0 ≤ (Tq p)⁻¹ ^ n₀ := by positivity
  have hA : 0 ≤ (3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀) := by positivity
  have hDN := hR (2 * p₀ + n₀) le_rfl
  have hJp := (norm_sq_le_shifted p pp f Fp n₀ p₀ hT hNA.2.1).trans (mul_le_mul_right hDN _)
  have hJm := (norm_sq_le_shifted p pm f Fm n₀ p₀ hT hNA.2.2).trans (mul_le_mul_right hDN _)
  have hEp := (hPp γ hγ (by rw [hGp]; exact hG)).trans (mul_le_mul_right hJp _)
  have hEm := (hPm γ hγ (by rw [hGm]; exact hG)).trans (mul_le_mul_right hJm _)
  have key := pow_mul_le_pow_of_param_bounds C₃ CΛ C₀ C₂ Cκ hC₃ hCΛ hC₀ hC₂ m hm.le P.r n₀ p₀ b Λ κ₀ hb hΛ hΛb hκ hκb hn hp
  calc ENNReal.ofReal (Ew p (fun _ => 1) f (P.r + 1) [] γ)
      ≤ ENNReal.ofReal ((3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀) *
          (Ew pp (fun _ => 1) Fp (P.r + 1) [] γ + Ew pm (fun _ => 1) Fm (P.r + 1) [] γ)) :=
        ENNReal.ofReal_le_ofReal (hNA.1 γ hγ hG)
    _ ≤ ENNReal.ofReal ((3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀)) *
          (ENNReal.ofReal (Ew pp (fun _ => 1) Fp (P.r + 1) [] γ) +
            ENNReal.ofReal (Ew pm (fun _ => 1) Fm (P.r + 1) [] γ)) := by
        rw [ENNReal.ofReal_mul hA]
        gcongr
        exact ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ((3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀)) *
          (ENNReal.ofReal (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) *
              (ENNReal.ofReal ((Tq p)⁻¹ ^ n₀) *
                (ENNReal.ofReal (b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ))) *
                  jN2 p f)) +
            ENNReal.ofReal (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) *
              (ENNReal.ofReal ((Tq p)⁻¹ ^ n₀) *
                (ENNReal.ofReal (b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ))) *
                  jN2 p f))) := by
        gcongr
        · exact hEp
        · exact hEm
    _ = ENNReal.ofReal ((3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀) *
          (2 * (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1) * ((Tq p)⁻¹ ^ n₀ *
            b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ)))))) * jN2 p f := by
        conv_rhs =>
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hK,
            ENNReal.ofReal_mul hTn, ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (b ^ ((37 + |Cκ| + m + 2 * CΛ + 2 * C₃ * (3 * C₀ + 10)) *
          ((2 * P.r + 2 : ℕ) : ℝ) ^ 4) * (Gp p γ)⁻¹ ^ (2 * p₀ + n₀)) * jN2 p f := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hx : (Tq p / Gp p γ) ^ n₀ * (Tq p)⁻¹ ^ n₀ = (Gp p γ)⁻¹ ^ n₀ := by
          rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hT0.ne', one_div]
        have e : (3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ * (Gp p γ)⁻¹ ^ (2 * p₀) *
            (2 * (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1) * ((Tq p)⁻¹ ^ n₀ *
              b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ))))) =
            ((3 * b) ^ (2 * n₀) * 2 * (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) *
              b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * ((2 * p₀ + n₀ : ℕ) : ℝ))) *
              (Gp p γ)⁻¹ ^ (2 * p₀ + n₀) := by
          rw [pow_add (Gp p γ)⁻¹ (2 * p₀) n₀, ← hx]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right key (by positivity)
end Formalism.FourierDecayAlt.P.CutBP2
