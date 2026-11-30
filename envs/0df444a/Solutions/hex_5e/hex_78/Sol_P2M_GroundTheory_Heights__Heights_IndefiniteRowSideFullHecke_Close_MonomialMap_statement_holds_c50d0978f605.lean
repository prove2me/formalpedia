-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_statement_holds_c50d0978f605
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:31.158412+00:00
-- url     : https://prove2.me/submissions/c6d012e3-36a5-47e0-89f8-2f8e5c7dee5c

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf
import Theorems.hex_8b.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_val_mul_f31c246803d4
import Theorems.hex_84.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_val_pow_702062011085
import Theorems.hex_a4.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_isWeightedHomogeneous_monomialOf_cdd32b4140df
import Theorems.hex_e7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_norm_evalCone_monomialOf_le_af0b4c9875d4
import Theorems.hex_f8.hex_85.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_monomial_mul_mem_3fdac34d615e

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
theorem _root_.solution : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap.Statement := by
  intro ι _ _ n P L a _ hmono q m r hr μg μh hμg hμh hg0 hh0
  have hX0 : val P (monomialOf μg) ^ (q - r) * val P (monomialOf μh) ^ (m + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hh0)
  refine ⟨fun s₁ _ s₂ _ h12 ↦ ?_, fun s hs hsmall ↦ ⟨?_, ?_⟩⟩
  · simp only at h12
    rw [mul_assoc, mul_assoc] at h12
    exact mul_right_cancel₀ hX0 h12
  · intro c hc
    have hs' := hs c hc
    have hG := monomial_mul_mem P μg a hμg c
    have hH := monomial_mul_mem P μh (fun _ ↦ 1) hμh c
    have key : s * val P (monomialOf μg) ^ (q - r) * val P (monomialOf μh) ^ (m + 1) *
          ∏ k, genPt P ⟨k, c k⟩ ^ (-(((m + 1 : ℕ) : ℤ) * ((q * a k + 1 : ℕ) : ℤ))) =
        (s * ∏ k, genPt P ⟨k, c k⟩ ^ (-(((q * m + r : ℕ) : ℤ) * (a k : ℤ)))) *
          (val P (monomialOf μg) * ∏ k, genPt P ⟨k, c k⟩ ^ (-(a k : ℤ))) ^ (q - r) *
          (val P (monomialOf μh) * ∏ k, genPt P ⟨k, c k⟩ ^ (-(((fun _ ↦ 1 : ι → ℕ) k : ℕ) : ℤ))) ^ (m + 1) := by
      have hy : ∏ k, genPt P ⟨k, c k⟩ ^ (-(((m + 1 : ℕ) : ℤ) * ((q * a k + 1 : ℕ) : ℤ))) =
          (∏ k, genPt P ⟨k, c k⟩ ^ (-(((q * m + r : ℕ) : ℤ) * (a k : ℤ)))) *
            (∏ k, genPt P ⟨k, c k⟩ ^ (-(a k : ℤ))) ^ (q - r) *
            (∏ k, genPt P ⟨k, c k⟩ ^ (-(((fun _ ↦ 1 : ι → ℕ) k : ℕ) : ℤ))) ^ (m + 1) := by
        rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (hc k),
          ← zpow_add₀ (hc k)]
        congr 1
        push_cast [Nat.cast_sub hr.le]
        ring
      rw [hy]
      ring
    simp only at hs'
    rw [key]
    have mem : ∀ x ∈ chartRingZ (genPt P) c, x ∈ integralClosure (chartRingZ (genPt P) c) (FunField P) :=
      fun x hx ↦ Subalgebra.algebraMap_mem (integralClosure (chartRingZ (genPt P) c) (FunField P))
        (⟨x, hx⟩ : chartRingZ (genPt P) c)
    exact mul_mem (mul_mem hs' (pow_mem (mem _ hG) _)) (pow_mem (mem _ hH) _)
  · intro p p' dp dp' hp hp' hdeg hval z hz
    have hGh : IsWeightedHomogeneous (coordDeg n) (monomialOf μg) a := by
      convert isWeightedHomogeneous_monomialOf μg using 1
      funext k
      exact (hμg k).symm
    have hHh : IsWeightedHomogeneous (coordDeg n) (monomialOf μh) (fun _ ↦ 1) := by
      convert isWeightedHomogeneous_monomialOf μh using 1
      funext k
      exact (hμh k).symm
    have h1 := hsmall p (p' * monomialOf μg ^ (q - r) * monomialOf μh ^ (m + 1)) dp
      (dp' + (q - r) • a + (m + 1) • fun _ ↦ 1) hp ((hp'.mul (hGh.pow _)).mul (hHh.pow _))
      (fun k ↦ by
        have := hdeg k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]
        push_cast [Nat.cast_sub hr.le]
        ring)
      (by rw [val_mul, val_mul, val_pow, val_pow, hval]; ring) z hz
    have ha : 0 < L.metric z := L.metric_pos z hz.1
    have hG := hmono z hz μg hμg
    have hH := norm_evalCone_monomialOf_le z μh hμh
    have hmul : ∀ f f' : MvPolynomial (Coord n) ℤ, evalCone z (f * f') = evalCone z f * evalCone z f' := by
      intro f f'; simp [evalCone, eval₂_mul]
    have hpow : ∀ (f : MvPolynomial (Coord n) ℤ) (j : ℕ), evalCone z (f ^ j) = evalCone z f ^ j := by
      intro f j; simp [evalCone, eval₂_pow]
    rw [hmul, hmul, hpow, hpow] at h1
    simp only [norm_mul, norm_pow] at h1
    have hexp : L.metric z ^ (q - r) * L.metric z ^ (q * m + r) = (L.metric z ^ q) ^ (m + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      rw [Nat.mul_succ]
      omega
    refine h1.trans ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hG (q - r)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hH (m + 1)
    have hL : 0 ≤ L.metric z ^ (q * m + r) := (pow_pos ha _).le
    have hQ : 0 ≤ ‖evalCone z p'‖ := norm_nonneg _
    calc _ ≤ ‖evalCone z p'‖ * L.metric z ^ (q - r) * (HermLine.standard n).metric z ^ (m + 1) *
            L.metric z ^ (q * m + r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2 hQ) h3
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg hQ (pow_pos ha _).le)) hL
      _ = ‖evalCone z p'‖ * (HermLine.standard n).metric z ^ (m + 1) *
            (L.metric z ^ (q - r) * L.metric z ^ (q * m + r)) := by ring
      _ = _ := by rw [hexp]; ring
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
