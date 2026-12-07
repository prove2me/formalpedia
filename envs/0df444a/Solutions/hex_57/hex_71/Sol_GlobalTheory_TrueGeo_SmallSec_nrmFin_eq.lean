-- Prove2me | solution 1 for GlobalTheory.TrueGeo.SmallSec.nrmFin_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:49:42.923511+00:00
-- url     : https://prove2.me/submissions/56a9e361-2d91-4841-8828-0016b1273101

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_TrueGeo_SmallSec_unitAt_quot
import Theorems.hex_93.hex_cc.Thm_GlobalTheory_TrueGeo_SmallSec_mul_pow_eq
import Theorems.hex_42.hex_17.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_iff
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_TrueGeo_SmallSec_regAt_pow
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) {g : Y.Fnˣ}
    (hg : (k • A.D).IsEqn (below y.1) g)
    (hl : k * A.lg v e y =
      Real.log (e.w (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ k * g : Y.Fnˣ) : Y.Fn))))
    (hf : RegAt (below y.1) (f * g ^ τ)) :
    A.nrmFin v (τ * k * A.n) f e y = e.w (valAt y.1 (f * g ^ τ)) := by
  have hu : A.D.IsEqn _ (eqn A.D (below y.1)) := (A.D.exists_isEqn (below y.1)).choose_spec
  have hw := unitAt_quot hu hg
  have hb := (regAt_iff hu hg).2 hf
  have hn : ((A.n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast A.n.ne_zero
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at hl
  have h₁ : ((τ * k * A.n : ℕ) : ℝ) * A.lg v e y / ((A.n : ℕ) : ℝ) = τ * (k * A.lg v e y) := by
    push_cast
    field_simp
  rw [Adl.nrmFin, pow_mul, ← mul_pow, valAt_pow hb, map_pow, one_div,
    Real.pow_rpow_inv_natCast (e.w.nonneg _) A.n.ne_zero, h₁, hl, Real.exp_nat_mul,
    Real.exp_log (e.w.pos (valAt_ne_zero hw)), mul_pow_eq f (eqn A.D (below y.1)) g k τ,
    valAt_mul hb (regAt_pow hw.regAt _), valAt_pow hw.regAt, map_mul, map_pow]
end GlobalTheory.TrueGeo.SmallSec
