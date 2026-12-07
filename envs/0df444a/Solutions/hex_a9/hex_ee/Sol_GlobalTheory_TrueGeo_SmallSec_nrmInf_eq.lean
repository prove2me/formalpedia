-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.nrmInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:51:19.718171+00:00
-- url     : https://prove2.me/submissions/68c6c64c-5938-43c2-97f9-5a0d1ba567fa

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_ba.hex_dc.Thm_GlobalTheory_TrueGeo_SmallSec_real_norm
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_TrueGeo_SmallSec_unitAt_quot
import Theorems.hex_93.hex_cc.Thm_GlobalTheory_TrueGeo_SmallSec_mul_pow_eq
import Theorems.hex_42.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_iff
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_5a.hex_6d.Thm_GlobalTheory_ProjVar_Var_pn_mPow
import Theorems.hex_99.hex_88.Thm_GlobalTheory_ProjVar_Var_pn_mul
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_TrueGeo_SmallSec_ratVal_eq_valAt
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_pow
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_24.hex_d1.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
variable {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn}
namespace GlobalTheory.TrueGeo.SmallSec
theorem _root_.solution (σ : F →+* ℂ) (y : Pts Y σ) {g : Y.Fnˣ} (hg : (k • A.D).IsEqn (under y) g) {φ : ℝ}
    (hφ : ∀ f : Y.Fn, (k • A.D).RegularAt (under y) f →
      Real.exp (-(2 * k * (A.n : ℕ) * A.ci (InfinitePlace.mk σ))) *
          C.pn Y σ _ (C.mPow Y σ A.D k (A.m σ)) (C.cx Y σ f) y =
        ‖ratVal (f * (g : Y.Fn)) y‖ ^ 2 * Real.exp (-φ))
    (hf : RegAt (under y) (f * g ^ τ)) :
    A.nrmInf σ (τ * k * A.n) f y =
      Real.sqrt (‖valAt y.1 (f * g ^ τ)‖ ^ 2 * Real.exp (-(τ * φ))) := by
  obtain ⟨u, hu⟩ := A.D.exists_isEqn (under y)
  have hw := unitAt_quot hu hg
  have hb := (regAt_iff hu hg).2 hf
  have hgen := CartierDiv.isEqn_iff_generatesAt_inv.1 hu
  have hreg (N : ℕ) : (N • A.D).RegularAt (under y) ((u : Y.Fn)⁻¹ ^ N) := by
    have := (CartierDiv.isEqn_iff_generatesAt_inv.1 (hu.nsmul N)).regularAt
    rwa [Units.val_pow_eq_pow_val, ← inv_pow] at this
  have h₁ := hφ _ (hreg k)
  rw [C.pn_mPow Y σ A.D k _ _ y hgen, ratVal_eq_valAt y hw.regAt] at h₁
  have h₂ := C.pn_mul Y σ _ (C.mPow Y σ A.D (τ * k * A.n) (A.m σ)) _ _ y (regAt_pow hb A.n)
    (hreg (τ * k * A.n))
  have e : (f * (u : Y.Fn) ^ (τ * k)) ^ (A.n : ℕ) * (u : Y.Fn)⁻¹ ^ (τ * k * A.n) = f ^ (A.n : ℕ) := by
    rw [mul_pow, ← pow_mul, mul_assoc, ← mul_pow, mul_inv_cancel₀ u.ne_zero, one_pow, mul_one]
  rw [e, C.pn_mPow Y σ A.D _ _ _ y hgen, ratVal_eq_valAt y (regAt_pow hb _), valAt_pow hb,
    norm_pow] at h₂
  rw [Adl.nrmInf, h₂]
  refine real_norm A.n.pos (by positivity) ?_
  rw [h₁, mul_pow_eq f u g k τ, valAt_mul hb (regAt_pow hw.regAt _), valAt_pow hw.regAt, norm_mul,
    norm_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, mul_neg]
  ring
end GlobalTheory.TrueGeo.SmallSec
