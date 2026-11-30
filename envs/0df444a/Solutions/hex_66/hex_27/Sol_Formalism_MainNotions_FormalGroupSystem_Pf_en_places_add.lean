-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_places_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:47:16.356217+00:00
-- url     : https://prove2.me/submissions/7bccc141-a727-455a-b55b-734556a0865a

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
import Theorems.hex_16.hex_a7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_X
import Theorems.hex_41.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_pow
import Theorems.hex_42.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_30.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_eq_atP
import Theorems.hex_85.hex_02.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_prod
import Theorems.hex_35.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_rename
import Theorems.hex_ac.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_subst_expand
import Theorems.hex_4e.hex_34.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PI_eq_prod
import Theorems.hex_a3.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PIvS_congr
import Theorems.hex_56.hex_1b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_hs
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_inParamK
import Theorems.hex_4f.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_supp
import Theorems.hex_fd.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_zero
import Theorems.hex_53.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_F_supp
import Theorems.hex_e1.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_ThZA_mul
import Theorems.hex_0e.hex_cb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_ThZA_pow
import Theorems.hex_7b.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_ThZA_prod
import Theorems.hex_8d.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_ThZA_supp
import Theorems.hex_df.hex_20.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_applyD_eq
import Theorems.hex_d7.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_coordZA_hs
import Theorems.hex_32.hex_9d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_coordZA_zero
import Theorems.hex_d5.hex_bc.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_inParamK_Ec
import Theorems.hex_25.hex_b2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_inParamK_pow
import Theorems.hex_37.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_inParamK_prod
import Theorems.hex_27.hex_0f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_mapP_PIvS
import Theorems.hex_71.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_valuation_coeff_ge_prod_rat
import Theorems.hex_2d.hex_9e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_valuation_coeff_ge_smul
import Theorems.hex_60.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_valuation_coeff_ge_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (j : ℕ) (i0 : X.Pl → ℕ) (gP : X.Pl → ℚ) (hLow : ∀ v, LowAtI X Y j v (i0 v) (gP v))
    (U1 : MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc) (hU1 : IntR Y.Oc (inParamK p Y.Kc U1)) (I : X.ColCh j) :
    geP Y (applyD (X.PI j I i0) (X.ThZA Y.Kc j ((∏ v, en_F X Y j v) * U1))) ((∑ v, gP v : ℚ) : ℝ) := by
  classical
  have e1 : X.ThZA Y.Kc j ((∏ v, en_F X Y j v) * U1) = (∏ v, X.ThZA Y.Kc j (en_F X Y j v)) *
      MvPowerSeries.subst (fun i => X.ThZA Y.Kc j (en_Ec p Y.Kc i)) (inParamK p Y.Kc U1) := by
    rw [en_ThZA_mul, en_ThZA_prod]
    congr 1
    conv_lhs => rw [← en_Ec_inParamK p Y.Kc U1]
    unfold Sys.ThZA
    rw [MvPowerSeries.subst_comp_subst_apply (en_Ec_hs p Y.Kc) (en_coordZA_hs X Y.Kc j)]
  have ha : MvPowerSeries.HasSubst (fun i => X.ThZA Y.Kc j (en_Ec p Y.Kc i)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      MvPowerSeries.constantCoeff_subst_eq_zero (en_coordZA_hs X Y.Kc j) (en_coordZA_zero X Y.Kc j)
        (en_Ec_zero p Y.Kc i)
  rw [en_applyD_eq, e1]
  obtain ⟨B, hB⟩ := Gen.jp_subst_expand (en_mapP Y.Kc (X.ZA j) (X.FrI j) (X.PI j I i0))
    (∏ v, X.ThZA Y.Kc j (en_F X Y j v)) (fun i => X.ThZA Y.Kc j (en_Ec p Y.Kc i)) ha (inParamK p Y.Kc U1)
  rw [hB]
  refine valuation_coeff_ge_sum Y _ _ _ fun β _ => valuation_coeff_ge_smul Y (hU1 β) ?_
  set Ub : X.Pl → MvPowerSeries (X.EA j ⊕ X.EA j) Y.Kc := fun v =>
    ∏ i ∈ β.support.filter (fun i => en_pi X j i = v), (en_Ec p Y.Kc i) ^ (β i) with hUb
  have e2 : (β.prod fun i e => X.ThZA Y.Kc j (en_Ec p Y.Kc i) ^ e) = ∏ v, X.ThZA Y.Kc j (Ub v) := by
    unfold Finsupp.prod
    rw [← Finset.prod_fiberwise β.support (en_pi X j)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hUb, en_ThZA_prod]
    exact Finset.prod_congr rfl fun i _ => (en_ThZA_pow X Y.Kc j _ _).symm
  have e3 : (∏ v, X.ThZA Y.Kc j (en_F X Y j v)) * ∏ v, X.ThZA Y.Kc j (Ub v) =
      ∏ v, X.ThZA Y.Kc j (en_F X Y j v * Ub v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (en_ThZA_mul X Y.Kc j _ _).symm
  have hG : ∀ v, X.ThZA Y.Kc j (en_F X Y j v * Ub v) ∈ Gen.SuppOn (Sigma.fst : X.ZA j → X.Pl) v := fun v =>
    en_ThZA_supp X Y.Kc j v (Subring.mul_mem _ (en_F_supp X Y j v) (Subring.prod_mem _ fun i hi =>
      Subring.pow_mem _ (by
        have := en_Ec_supp p Y.Kc (en_pi X j) i
        rw [(Finset.mem_filter.1 hi).2] at this
        exact this) _))
  have e4 : ∏ v, X.ThZA Y.Kc j (en_F X Y j v * Ub v) =
      ∏ v, Gen.atP v (Gen.resP v (X.ThZA Y.Kc j (en_F X Y j v * Ub v))) :=
    Finset.prod_congr rfl fun v _ => Gen.eq_atP v _ (hG v)
  have e5 : en_mapP Y.Kc (X.ZA j) (X.FrI j) (X.PI j I i0) =
      ∏ v, MvPolynomial.rename (Sigma.mk v) (en_Ploc X Y j I i0 v) := by
    rw [PI_eq_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ => en_mapP_PIvS X Y j I i0 v
  rw [e2, e3, e4, e5, Gen.jp_prod]
  refine valuation_coeff_ge_prod_rat Y _ _ _ fun v _ => ?_
  have e6 : Gen.jp (en_Ploc X Y j I i0 v) (Gen.resP v (X.ThZA Y.Kc j (en_F X Y j v * Ub v))) =
      applyD (PIvS X j I (fun _ => i0 v) v) (X.ThZA Y.Kc j (en_F X Y j v * Ub v)) := by
    rw [en_applyD_eq, ← PIvS_congr, en_mapP_PIvS]
    conv_rhs => rw [Gen.eq_atP v _ (hG v)]
    rw [Gen.jp_rename]
  rw [e6]
  have hint : IntR Y.Oc (inParamK p Y.Kc (Ub v)) := by
    rw [hUb, en_inParamK_prod]
    refine en_IntR_prod _ _ fun i _ => ?_
    rw [en_inParamK_pow, en_inParamK_Ec]
    exact en_IntR_pow (en_IntR_X i) _
  exact fun n => hLow v (Ub v) hint I n
end Formalism.MainNotions.FormalGroupSystem.Pf
