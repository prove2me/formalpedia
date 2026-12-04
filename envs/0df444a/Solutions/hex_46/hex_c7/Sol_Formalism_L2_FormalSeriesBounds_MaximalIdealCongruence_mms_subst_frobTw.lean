-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_subst_frobTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:50.554599+00:00
-- url     : https://prove2.me/submissions/4d56b5c9-9322-44d3-98b1-dba9df6a2f1a

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_35.hex_df.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_add
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_neg
import Theorems.hex_dc.hex_11.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_pow_frobTw
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
private theorem ge_finsum_lemma_8 {ι : Type} {g : ι → C} (h : ∀ i, V.Ge 0 (g i)) : V.Ge 0 (∑ᶠ i, g i) := by
  rw [finsum_def]
  split_ifs
  · exact Finset.sum_induction _ (V.Ge 0) (fun _ _ ha hb => VF.Ge.add ha hb)
      (by unfold VF.Ge; rw [AddValuation.map_zero]; exact le_top) (fun i _ => h i)
  · unfold VF.Ge
    rw [AddValuation.map_zero]
    exact le_top
private theorem intS_subst_lemma_7 [Finite σ] {a : σ → MvPowerSeries τ C}
    (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (ha : ∀ s, IntS V (a s)) {f : MvPowerSeries σ C}
    (hf : IntS V f) : IntS V (MvPowerSeries.subst a f) := by
  have hs := hasSubst_lemma_2 ha0
  intro μ
  rw [MvPowerSeries.coeff_subst hs]
  apply ge_finsum_lemma_8
  intro d
  rw [smul_eq_mul]
  exact VF.Ge.mul_int (hf d) (intS_fprod_lemma_4 ha d μ)
end MaximalIdealCongruence
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ C}
    (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (ha : ∀ s, IntS V (a s)) {f : MvPowerSeries σ C}
    (hf : IntS V f) :
    MMS V (MvPowerSeries.subst a (frobTw V.l f) - frobTw V.l (MvPowerSeries.subst a f)) := by
  have hs := hasSubst_lemma_2 ha0
  have hpow : MvPowerSeries.subst a (f ^ V.l) = (MvPowerSeries.subst a f) ^ V.l := by
    first
      | exact MvPowerSeries.subst_pow hs _ _
      | (rw [← MvPowerSeries.coe_substAlgHom hs]; exact map_pow _ _ _)
  have hsub : MvPowerSeries.subst a (f ^ V.l - frobTw V.l f) =
      MvPowerSeries.subst a (f ^ V.l) - MvPowerSeries.subst a (frobTw V.l f) := by
    first
      | exact MvPowerSeries.subst_sub hs _ _
      | (rw [← MvPowerSeries.coe_substAlgHom hs]; exact map_sub _ _ _)
  have e : MvPowerSeries.subst a (frobTw V.l f) - frobTw V.l (MvPowerSeries.subst a f) =
      -(MvPowerSeries.subst a (f ^ V.l - frobTw V.l f)) +
        ((MvPowerSeries.subst a f) ^ V.l - frobTw V.l (MvPowerSeries.subst a f)) := by
    rw [hsub, hpow]
    ring
  rw [e]
  exact MMS.add (MMS.neg (MMS.subst ha0 ha (mms_pow_frobTw hf)))
    (mms_pow_frobTw (intS_subst_lemma_7 ha0 ha hf))
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
