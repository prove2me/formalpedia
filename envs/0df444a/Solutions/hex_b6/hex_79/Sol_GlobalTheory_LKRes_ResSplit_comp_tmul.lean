-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.comp_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:13.401591+00:00
-- url     : https://prove2.me/submissions/9bfce056-f227-457e-9edf-f7a22bec4db2

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_2e.hex_85.Thm_GlobalTheory_LKRes_ResSplit_coe_incQ
import Theorems.hex_dd.hex_db.Thm_GlobalTheory_LKRes_ResSplit_coe_incK
import Theorems.hex_c1.hex_7d.Thm_GlobalTheory_LKRes_ResSplit_coe_frobQ_pow
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (a : K) (b : Qr p r) :
    ((comp p K hq r i (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) =
      (a : PadicAlgCl p) * (frobK p (Q0 p) ^ i) (b : PadicAlgCl p) := by
  have h : comp p K hq r i (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) =
      incK p K _ a * incQ p K hq r ((frobQ p r ^ i) b) :=
    Algebra.TensorProduct.productMap_apply_tmul _ _ a b
  rw [h, MulMemClass.coe_mul, coe_incK, coe_incQ, coe_frobQ_pow]
end GlobalTheory.LKRes.ResSplit
