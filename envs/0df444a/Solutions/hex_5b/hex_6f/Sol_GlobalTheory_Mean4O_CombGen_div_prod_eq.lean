-- Prove2me | solution 1 for GlobalTheory.Mean4O.CombGen.div_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:41:52.655644+00:00
-- url     : https://prove2.me/submissions/2a28b990-4082-4997-9c15-6671107b7498

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelation
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombGen
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.Mean4O.CombGen
theorem _root_.solution {ι : Type} [Fintype ι] (q : ℕ) (b : ι → ℤ) (fM gM : Y.Fn) (f g : ι → Y.Fn) (hgM : gM ≠ 0)
    (hg : ∀ i, g i ≠ 0) :
    fM ^ q / ∏ i, f i ^ b i = (gM ^ q / ∏ i, g i ^ b i) * (fM * gM⁻¹) ^ q / ∏ i, (f i * (g i)⁻¹) ^ b i := by
  have hG : ∏ i, g i ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hg i)
  have e : ∏ i, (f i * (g i)⁻¹) ^ b i = (∏ i, f i ^ b i) * (∏ i, g i ^ b i)⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_zpow, inv_zpow]
  rw [e, mul_pow, inv_pow]
  have hq : gM ^ q ≠ 0 := pow_ne_zero _ hgM
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  calc fM ^ q * (∏ i, f i ^ b i)⁻¹
      = fM ^ q * (∏ i, f i ^ b i)⁻¹ * (gM ^ q * (gM ^ q)⁻¹) * ((∏ i, g i ^ b i)⁻¹ * ∏ i, g i ^ b i) := by
        rw [mul_inv_cancel₀ hq, inv_mul_cancel₀ hG, mul_one, mul_one]
    _ = _ := by ring
end GlobalTheory.Mean4O.CombGen
