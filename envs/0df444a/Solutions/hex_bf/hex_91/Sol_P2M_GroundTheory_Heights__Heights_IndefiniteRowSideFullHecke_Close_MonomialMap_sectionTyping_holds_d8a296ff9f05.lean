-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_sectionTyping_holds_d8a296ff9f05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:26.351823+00:00
-- url     : https://prove2.me/submissions/9a9af04d-d602-4da8-bc2b-41353850342d

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
import Theorems.hex_f8.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_toFun_mul_13863559e016
import Theorems.hex_62.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_toFun_pow_47e382d296df
import Theorems.hex_7b.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_toFun_cast_8f065be4224e
import Theorems.hex_9a.hex_67.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_bound_c1675dc826b8
import Theorems.hex_d4.hex_56.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_chart_bound_8c253a51c749
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_78.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
import Theorems.hex_69.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_exists_chart_da5014d82c1f
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
theorem _root_.solution : GroundTheory.Heights₂.Heights.MonomialMap.Statement := by
  intro ι _ _ n P L _ q m r hr g h hg hgs hh hhs
  have hX0 : g.toFun ^ (q - r) * h.toFun ^ (m + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hh)
  have hdeg : (L.pow (q * m + r)).deg + (q - r) • L.deg + (m + 1) • (HermLine.standard n).deg =
      (((L.pow q).mul (HermLine.standard n)).pow (m + 1)).deg := by
    funext k
    simp only [HermLine.pow, HermLine.mul, HermLine.standard, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast [Nat.cast_sub hr.le]
    ring
  refine ⟨fun s hs ↦ ?_, fun s₁ s₂ h12 ↦ ?_⟩
  · refine ⟨((s.mul (g.pow (q - r))).mul (h.pow (m + 1))).cast hdeg, ?_, ?_⟩
    · rw [toFun_cast, toFun_mul, toFun_mul, toFun_pow, toFun_pow]
    · refine ((GroundTheory.Heights₂.Heights.SectionSmall.proof ι n P _ _).2).mpr ?_
      intro p p' δp δp' _ _ _ hpp' z hz
      rw [toFun_cast, toFun_mul, toFun_mul, toFun_pow, toFun_pow] at hpp'
      obtain ⟨c, hc⟩ := GroundTheory.Heights₂.Heights.SectionSmall.exists_chart hz
      obtain ⟨dg, eg, hegF, heg⟩ := chart_bound hgs hz hc
      obtain ⟨dh, eh, hehF, heh⟩ := chart_bound hhs hz hc
      have hrep : P.mkF (p * chartMonomial c dg ^ (q - r) * chartMonomial c dh ^ (m + 1)) =
          s.toFun * P.mkF (p' * eg ^ (q - r) * eh ^ (m + 1)) := by
        simp only [map_mul, map_pow, hpp', hegF, hehF]
        ring
      have hb := bound hs hrep hz
      have hgm := GroundTheory.Heights₂.Heights.SectionSmall.evalCone_chartMonomial_ne_zero hc dg
      have hhm := GroundTheory.Heights₂.Heights.SectionSmall.evalCone_chartMonomial_ne_zero hc dh
      have hmul : ∀ f f' : MvPolynomial (Coord n) ℤ, evalCone z (f * f') = evalCone z f * evalCone z f' := by
        intro f f'; simp [evalCone, eval₂_mul]
      have hpow : ∀ (f : MvPolynomial (Coord n) ℤ) (j : ℕ), evalCone z (f ^ j) = evalCone z f ^ j := by
        intro f j; simp [evalCone, eval₂_pow]
      rw [hmul, hmul, hpow, hpow, hmul, hmul, hpow, hpow] at hb
      simp only [norm_mul, norm_pow] at hb
      set Mg := ‖evalCone z (chartMonomial c dg)‖
      set Mh := ‖evalCone z (chartMonomial c dh)‖
      set Eg := ‖evalCone z eg‖
      set Eh := ‖evalCone z eh‖
      set Q := ‖evalCone z p'‖
      set P0 := ‖evalCone z p‖
      have hMg : 0 < Mg := norm_pos_iff.mpr hgm
      have hMh : 0 < Mh := norm_pos_iff.mpr hhm
      have ha : 0 < L.metric z := L.metric_pos z hz.1
      change P0 * Mg ^ (q - r) * Mh ^ (m + 1) ≤ Q * Eg ^ (q - r) * Eh ^ (m + 1) * L.metric z ^ (q * m + r) at hb
      change Eg ≤ Mg * L.metric z at heg
      change Eh ≤ Mh * (HermLine.standard n).metric z at heh
      change P0 ≤ Q * (L.metric z ^ q * (HermLine.standard n).metric z) ^ (m + 1)
      have hexp : L.metric z ^ (q - r) * L.metric z ^ (q * m + r) = (L.metric z ^ q) ^ (m + 1) := by
        rw [← pow_add, ← pow_mul]
        congr 1
        rw [Nat.mul_succ]
        omega
      have key : Q * Eg ^ (q - r) * Eh ^ (m + 1) * L.metric z ^ (q * m + r) ≤
          Q * (Mg * L.metric z) ^ (q - r) * (Mh * (HermLine.standard n).metric z) ^ (m + 1) *
            L.metric z ^ (q * m + r) := by
        have h1 : Eg ^ (q - r) ≤ (Mg * L.metric z) ^ (q - r) := pow_le_pow_left₀ (norm_nonneg _) heg _
        have h2 : Eh ^ (m + 1) ≤ (Mh * (HermLine.standard n).metric z) ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) heh _
        have hQ : 0 ≤ Q := norm_nonneg _
        have hL : 0 ≤ L.metric z ^ (q * m + r) := (pow_pos ha _).le
        have hE : 0 ≤ Eg ^ (q - r) := pow_nonneg (norm_nonneg _) _
        have hF : 0 ≤ (Mg * L.metric z) ^ (q - r) := pow_nonneg (mul_nonneg hMg.le ha.le) _
        have hE' : 0 ≤ Eh ^ (m + 1) := pow_nonneg (norm_nonneg _) _
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 hQ) h2 hE'
          (mul_nonneg hQ hF)) hL
      have heq : Q * (Mg * L.metric z) ^ (q - r) * (Mh * (HermLine.standard n).metric z) ^ (m + 1) *
            L.metric z ^ (q * m + r) =
          Q * (L.metric z ^ q * (HermLine.standard n).metric z) ^ (m + 1) * (Mg ^ (q - r) * Mh ^ (m + 1)) := by
        calc _ = Q * Mg ^ (q - r) * Mh ^ (m + 1) * (HermLine.standard n).metric z ^ (m + 1) *
              (L.metric z ^ (q - r) * L.metric z ^ (q * m + r)) := by ring
          _ = _ := by rw [hexp]; ring
      refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos hMg (q - r)) (pow_pos hMh (m + 1)))
      calc P0 * (Mg ^ (q - r) * Mh ^ (m + 1)) = P0 * Mg ^ (q - r) * Mh ^ (m + 1) := by ring
        _ ≤ _ := hb.trans key
        _ = _ := heq
  · rw [mul_assoc, mul_assoc] at h12
    exact mul_right_cancel₀ hX0 h12
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
