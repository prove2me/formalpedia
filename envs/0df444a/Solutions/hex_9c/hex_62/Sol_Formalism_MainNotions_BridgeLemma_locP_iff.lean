-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.locP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:57.957325+00:00
-- url     : https://prove2.me/submissions/1ef52c4c-d08e-415a-abfe-91e4d943586d

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_76.hex_d6.Thm_P2M_Formalism_MainNotions_BridgeLemma_cond_gen__c88b7fd51c3d
import Theorems.hex_25.hex_df.Thm_Formalism_MainNotions_BridgeLemma_twist_membership_iff_integral_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_01.hex_30.Thm_Formalism_MainNotions_BridgeLemma_R_scal
import Theorems.hex_0e.hex_62.Thm_Formalism_MainNotions_BridgeLemma_agree_split
import Theorems.hex_cc.hex_dd.Thm_Formalism_MainNotions_BridgeLemma_gpart_mul_oth
import Theorems.hex_8d.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_gpart_ne_zero
import Theorems.hex_98.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_natFp_ne_zero
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_BridgeLemma_oth_ne_zero
import Theorems.hex_72.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_oth_not_dvd
import Theorems.hex_7e.hex_ef.Thm_Formalism_MainNotions_BridgeLemma_scal_iff
import Theorems.hex_e3.hex_90.Thm_Formalism_MainNotions_BridgeLemma_tw_gen
import Theorems.hex_b7.hex_34.Thm_Formalism_MainNotions_BridgeLemma_twist_alg
import Theorems.hex_f2.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_v_nat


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
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (hA : Agree δ M p) (c : D.host.F) (hc : c ≠ 0)
    (hv : valuation (D.s.atP p).Fp ((D.s.atP p).ιF c) = valuation (D.s.atP p).Fp (δ p)) (ν s : ℕ) (x : D.host.E) :
    tModInv δ p ν s x ∈ (M p).R ↔
      (D.s.atP p).ιE (x * algebraMap D.host.F D.host.E (((Lat.gS D : ℕ) : D.host.F) ^ 1 * c ^ ν)) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE ((x - (-1) ^ s * D.conjF x) *
        algebraMap D.host.F D.host.E (((Lat.gS D : ℕ) : D.host.F) ^ 0 * c ^ ν)) ∈ (D.s.atP p).O := by
  have ho := natFp_ne_zero p _ (oth_ne_zero p)
  have hg := natFp_ne_zero p _ (gpart_ne_zero p)
  have hvo := v_nat p _ (oth_not_dvd p)
  have hδ := hA.2.1
  have hιc : (D.s.atP p).ιF c ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hc
  have e1 : tModInv δ p ν s x ∈ (M p).R ↔
      twist p s (algebraMap _ _ (((D.s.atP p).ιF c) ^ ν) * (D.s.atP p).ιE x) *
        algebraMap _ _ ((gpart p : ℕ) : (D.s.atP p).Fp) ∈ (M p).R := by
    rw [tModInv, twist_alg, mul_assoc]
    refine scal_iff (D.s.atP p) ((M p).R : Set (D.s.atP p).Ep) (R_scal (M p)) _ _
      (pow_ne_zero _ (mul_ne_zero hδ (inv_ne_zero ho))) (pow_ne_zero _ hιc) ?_ _
    rw [map_pow, map_pow, map_mul, map_inv₀, hvo, inv_one, mul_one, hv]
  rw [e1, ← gpart_mul_oth p,
    cond_gen' (D.s.atP p) c ν (gpart p) (oth p) hg ho hvo 1 x,
    cond_gen' (D.s.atP p) c ν (gpart p) (oth p) hg ho hvo 0 (x - (-1) ^ s * D.conjF x),
    tw_gen (D.s.atP p), pow_one, pow_zero, map_one, one_mul]
  exact twist_membership_iff_integral_inv p (M p) hA.2.2.2.1 (agree_split δ M p hA) s _
end Formalism.MainNotions.BridgeLemma
