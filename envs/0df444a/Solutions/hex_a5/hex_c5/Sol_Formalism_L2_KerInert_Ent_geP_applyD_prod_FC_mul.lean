-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.geP_applyD_prod_FC_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:10:46.695153+00:00
-- url     : https://prove2.me/submissions/a6258a57-3821-46f8-9bc6-c399c1f941b4

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_77.hex_09.Thm_Formalism_L2_KerInert_Ent_geZ_iff
import Theorems.hex_49.hex_a8.Thm_Formalism_L2_KerInert_Ent_geP_prod
import Theorems.hex_55.hex_e5.Thm_Formalism_L2_KerInert_Ent_geP_sum
import Theorems.hex_df.hex_36.Thm_Formalism_L2_KerInert_Ent_geP_smul
import Theorems.hex_88.hex_6e.Thm_Formalism_L2_KerInert_Ent_FC_supp
import Theorems.hex_98.hex_7f.Thm_Formalism_L2_KerInert_Ent_mapP_PIvS
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_30.hex_07.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_eq_atP
import Theorems.hex_85.hex_02.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_prod
import Theorems.hex_35.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_rename
import Theorems.hex_ac.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_jp_subst_expand
import Theorems.hex_4e.hex_34.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PI_eq_prod
import Theorems.hex_f8.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_PIvS_zero
import Theorems.hex_56.hex_1b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_hs
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_inParamK
import Theorems.hex_4f.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_supp
import Theorems.hex_fd.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_zero
import Theorems.hex_16.hex_a7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_X
import Theorems.hex_41.hex_7d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_pow
import Theorems.hex_42.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_prod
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


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution (j : ℕ) (hLow : ∀ v, LowZC X be j v)
    (U1 : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p]) (hU1 : IntR (Formalism.L2.G.Pend.OcC p) (inParamK p ℂ_[p] U1))
    (I : X.ColCh j) :
    GeP (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j ((∏ v, FC X be j v) * U1))) := by
  classical
  have e1 : X.ThZA ℂ_[p] j ((∏ v, FC X be j v) * U1) = (∏ v, X.ThZA ℂ_[p] j (FC X be j v)) *
      MvPowerSeries.subst (fun i => X.ThZA ℂ_[p] j (en_Ec p ℂ_[p] i)) (inParamK p ℂ_[p] U1) := by
    rw [en_ThZA_mul, en_ThZA_prod]
    congr 1
    conv_lhs => rw [← en_Ec_inParamK p ℂ_[p] U1]
    unfold Sys.ThZA
    rw [MvPowerSeries.subst_comp_subst_apply (en_Ec_hs p ℂ_[p]) (en_coordZA_hs X ℂ_[p] j)]
  have ha : MvPowerSeries.HasSubst (fun i => X.ThZA ℂ_[p] j (en_Ec p ℂ_[p] i)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i =>
      MvPowerSeries.constantCoeff_subst_eq_zero (en_coordZA_hs X ℂ_[p] j) (en_coordZA_zero X ℂ_[p] j)
        (en_Ec_zero p ℂ_[p] i)
  rw [en_applyD_eq, e1]
  obtain ⟨B, hB⟩ := Gen.jp_subst_expand (en_mapP ℂ_[p] (X.ZA j) (X.FrI j) (X.PI j I fun _ => 0))
    (∏ v, X.ThZA ℂ_[p] j (FC X be j v)) (fun i => X.ThZA ℂ_[p] j (en_Ec p ℂ_[p] i)) ha (inParamK p ℂ_[p] U1)
  rw [hB]
  refine geP_sum _ _ fun β _ => geP_smul (hU1 β) ?_
  set Ub : X.Pl → MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p] := fun v =>
    ∏ i ∈ β.support.filter (fun i => en_pi X j i = v), (en_Ec p ℂ_[p] i) ^ (β i) with hUb
  have e2 : (β.prod fun i e => X.ThZA ℂ_[p] j (en_Ec p ℂ_[p] i) ^ e) = ∏ v, X.ThZA ℂ_[p] j (Ub v) := by
    unfold Finsupp.prod
    rw [← Finset.prod_fiberwise β.support (en_pi X j)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hUb, en_ThZA_prod]
    exact Finset.prod_congr rfl fun i _ => (en_ThZA_pow X ℂ_[p] j _ _).symm
  have e3 : (∏ v, X.ThZA ℂ_[p] j (FC X be j v)) * ∏ v, X.ThZA ℂ_[p] j (Ub v) =
      ∏ v, X.ThZA ℂ_[p] j (FC X be j v * Ub v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (en_ThZA_mul X ℂ_[p] j _ _).symm
  have hG : ∀ v, X.ThZA ℂ_[p] j (FC X be j v * Ub v) ∈ Gen.SuppOn (Sigma.fst : X.ZA j → X.Pl) v := fun v =>
    en_ThZA_supp X ℂ_[p] j v (Subring.mul_mem _ (FC_supp X be j v) (Subring.prod_mem _ fun i hi =>
      Subring.pow_mem _ (by
        have := en_Ec_supp p ℂ_[p] (en_pi X j) i
        rw [(Finset.mem_filter.1 hi).2] at this
        exact this) _))
  have e4 : ∏ v, X.ThZA ℂ_[p] j (FC X be j v * Ub v) =
      ∏ v, Gen.atP v (Gen.resP v (X.ThZA ℂ_[p] j (FC X be j v * Ub v))) :=
    Finset.prod_congr rfl fun v _ => Gen.eq_atP v _ (hG v)
  have e5 : en_mapP ℂ_[p] (X.ZA j) (X.FrI j) (X.PI j I fun _ => 0) =
      ∏ v, MvPolynomial.rename (Sigma.mk v) (ploc X j I (fun _ => 0) v) := by
    rw [PI_eq_prod, map_prod]
    exact Finset.prod_congr rfl fun v _ => mapP_PIvS X j I _ v
  rw [e2, e3, e4, e5, Gen.jp_prod]
  refine geP_prod _ _ fun v _ => ?_
  have e6 : Gen.jp (ploc X j I (fun _ => 0) v) (Gen.resP v (X.ThZA ℂ_[p] j (FC X be j v * Ub v))) =
      applyD (X.PIv j I v) (X.ThZA ℂ_[p] j (FC X be j v * Ub v)) := by
    rw [← PIvS_zero X j I v, en_applyD_eq, mapP_PIvS]
    conv_rhs => rw [Gen.eq_atP v _ (hG v)]
    rw [Gen.jp_rename]
  rw [e6]
  have hint : IntR (Formalism.L2.G.Pend.OcC p) (inParamK p ℂ_[p] (Ub v)) := by
    rw [hUb, en_inParamK_prod]
    refine en_IntR_prod _ _ fun i _ => ?_
    rw [en_inParamK_pow, en_inParamK_Ec]
    exact en_IntR_pow (en_IntR_X i) _
  exact fun n => (geZ_iff _).1 (hLow v (Ub v) hint I n)
end Formalism.L2.KerInert.Ent
