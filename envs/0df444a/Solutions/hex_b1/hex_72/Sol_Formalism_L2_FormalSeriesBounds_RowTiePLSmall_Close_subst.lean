-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:23.701543+00:00
-- url     : https://prove2.me/submissions/4133c0de-5503-4509-8e36-b338ffe37216

import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Main
import Definitions.hex_c9.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BoundedSums
import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Theorems.hex_7a.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_fprod
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_58.hex_00.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_fprod
import Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
import Theorems.hex_36.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_coeff_subst_eq_sum
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_78.hex_a3.Thm_UpperTheory_Reformulated_B_BoundedSums_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] {V : VF C}
variable {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePLSmall
namespace Close
theorem _root_.solution [Finite σ] {τ : Type} {a b : ℕ → σ → MvPowerSeries τ C}
    (ha0 : ∀ n s, constantCoeff (a n s) = 0) (hb0 : ∀ n s, constantCoeff (b n s) = 0)
    (ha : ∀ s, BddS V (fun n => a n s)) (hb : ∀ s, BddS V (fun n => b n s))
    (h : ∀ s, Close V (fun n => a n s) (fun n => b n s)) (f : MvPowerSeries σ C) :
    Close V (fun n => MvPowerSeries.subst (a n) f) (fun n => MvPowerSeries.subst (b n) f) := fun μ => by
  show Tends V (fun n => coeff μ (MvPowerSeries.subst (a n) f - MvPowerSeries.subst (b n) f)) (coeff μ 0)
  have e : (fun n => coeff μ (MvPowerSeries.subst (a n) f - MvPowerSeries.subst (b n) f)) = fun n =>
      ∑ d ∈ (Finsupp.finite_of_degree_le (σ := σ) (Finsupp.degree μ)).toFinset,
        coeff d f * coeff μ ((d.prod fun s e => a n s ^ e) - (d.prod fun s e => b n s ^ e)) := funext fun n => by
    rw [map_sub, coeff_subst_eq_sum (ha0 n), coeff_subst_eq_sum (hb0 n), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [map_sub, mul_sub]
  rw [e, map_zero]
  have h2 := Tends.sum (V := V) (Finsupp.finite_of_degree_le (σ := σ) (Finsupp.degree μ)).toFinset
    (s := fun d n => coeff d f * coeff μ ((d.prod fun s e => a n s ^ e) - (d.prod fun s e => b n s ^ e)))
    (x := fun _ => 0) fun d _ => by
      have h3 := (tends_const (V := V) (coeff d f)).mul (Close.fprod d ha hb h μ)
      simpa using h3
  simpa using h2
end Close
end Formalism.L2.FormalSeriesBounds.RowTiePLSmall
