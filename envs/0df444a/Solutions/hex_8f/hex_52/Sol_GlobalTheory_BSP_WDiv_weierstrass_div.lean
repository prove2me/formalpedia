-- Prove2me | solution 1 for GlobalTheory.BSP.WDiv.weierstrass_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:15.859181+00:00
-- url     : https://prove2.me/submissions/ae2b3f0b-6ddb-42f0-91b6-14019cb8dc44

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
import Theorems.hex_91.hex_65.Thm_GlobalTheory_BSP_WDiv_div_monomial
import Theorems.hex_83.hex_b0.Thm_GlobalTheory_BSP_WDiv_div_disc_poly
import Theorems.hex_5d.hex_5c.Thm_GlobalTheory_BSP_WDiv_eq_X_pow_add
import Theorems.hex_e1.hex_36.Thm_GlobalTheory_BSP_WDiv_exists_div
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5c.hex_8c.Thm_GlobalTheory_T_closedDiscGaugeCompletion_zero_one_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDiv
namespace GlobalTheory.BSP.WDiv
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), bk.ρ₀ ≤ ρ → ρ < 1 →
    ∀ y : bk.DS ρ, ∃ (q : bk.DS ρ) (k : ℕ) (r : Polynomial (Wq l bk.a)), r.degree < bk.Ep.degree ∧
      ((l : ℕ) : bk.DS ρ) ^ k * y = toDisc l (X : bk.S) ρ bk.E * q + toDisc l (X : bk.S) ρ (r : bk.S) := by
  intro l hl K bk ρ hρ hρ1 y
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl.out.pos
  have hl1 : (1 : ℝ) < l := Nat.one_lt_cast.2 hl.out.one_lt
  have he := bk.deg_pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le (NNReal.rpow_pos (Nat.cast_pos.2 hl.out.pos)) hρ
  have hρe : 1 ≤ (ρ : ℝ) ^ bk.Ep.natDegree * l := by
    have h1 : (bk.ρ₀ : ℝ) ^ bk.Ep.natDegree = (l : ℝ)⁻¹ := by
      have : (bk.Ep.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
      rw [BK.ρ₀, NNReal.coe_rpow, NNReal.coe_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le,
        neg_mul, one_div_mul_cancel this, Real.rpow_neg_one]
    have h2 : (bk.ρ₀ : ℝ) ^ bk.Ep.natDegree ≤ (ρ : ℝ) ^ bk.Ep.natDegree := by gcongr
    rw [h1] at h2
    rwa [← inv_le_iff_one_le_mul₀ hl0]
  have hdist : bk.Ep.IsDistinguishedAt (Ideal.span {(l : Wq l bk.a)}) :=
    ⟨⟨fun hn => Ideal.mem_span_singleton.2 (bk.dvd_coeff _ hn)⟩, bk.monic⟩
  have hI : Ideal.span {(l : Wq l bk.a)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (WittVector.irreducible l).not_isUnit
  obtain ⟨z, hz⟩ := eq_X_pow_add bk.monic bk.dvd_coeff
  rw [Polynomial.degree_eq_natDegree bk.monic.ne_zero]
  exact div_disc_poly hρ0 (div_monomial hl.out.pos he hρ0 hρ1.le hρe z hz (exists_div hdist hI))
    (GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties l K bk).2.1 y
end GlobalTheory.BSP.WDiv
