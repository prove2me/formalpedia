-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.tMod_mul_tModInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:50.303856+00:00
-- url     : https://prove2.me/submissions/e5aea73a-ff9d-4631-a38a-65845f7f1dca

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_aa.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_twist_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_gpart_ne_zero
import Theorems.hex_98.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_natFp_ne_zero
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_BridgeLemma_oth_ne_zero
import Theorems.hex_2f.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_tMod_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (p : PlF D) (hδ : δ p ≠ 0) (ν s : ℕ) (t : D.host.E) (ht : t ≠ 0) :
    tMod δ p ν s t * tModInv δ p ν s t⁻¹ = 1 := by
  have ho := natFp_ne_zero p _ (oth_ne_zero p)
  have hg := natFp_ne_zero p _ (gpart_ne_zero p)
  have hb : (δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν ≠ 0 := pow_ne_zero _ (mul_ne_zero hδ (inv_ne_zero ho))
  rw [tMod_eq δ p hδ, tModInv]
  have e1 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν)⁻¹) *
      algebraMap _ _ ((δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  have e2 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((gpart p : ℕ) : (D.s.atP p).Fp)⁻¹) *
      algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hg, map_one]
  have e3 : twist p s ((D.s.atP p).ιE t) * twist p s ((D.s.atP p).ιE t⁻¹) = 1 := by
    rw [twist_mul, ← map_mul, mul_inv_cancel₀ ht, map_one]
  calc _ = (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν)⁻¹) *
        algebraMap _ _ ((δ p * ((oth p : ℕ) : (D.s.atP p).Fp)⁻¹) ^ ν)) *
      (twist p s ((D.s.atP p).ιE t) * twist p s ((D.s.atP p).ιE t⁻¹)) *
      (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (((gpart p : ℕ) : (D.s.atP p).Fp)⁻¹) *
        algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp)) := by ring
    _ = 1 := by rw [e1, e2, e3]; ring
end Formalism.MainNotions.BridgeLemma
