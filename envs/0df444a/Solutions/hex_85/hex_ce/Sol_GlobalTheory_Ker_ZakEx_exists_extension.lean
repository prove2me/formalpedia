-- Prove2me | solution 1 for GlobalTheory.Ker.ZakEx.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:05:28.393454+00:00
-- url     : https://prove2.me/submissions/3b04996b-b256-49a2-9f0a-36381ce1e6c2

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussRMulFactor
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisGFixOfMemLattice
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Theorems.hex_58.hex_a6.Thm_GlobalTheory_Ker_ZakEx_sym_sub_left
import Theorems.hex_a4.hex_8e.Thm_GlobalTheory_Ker_ZakEx_sym_sub_right
import Theorems.hex_42.hex_72.Thm_GlobalTheory_Ker_ZakEx_psi_rat
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_WeilVacMove_contDiff_additive
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_WeilVacMove_exists_log
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_WeilVacMove_snd_symplOH
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ZakEx
open GlobalTheory.WeilVacMove
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.ZakEx
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : WO S T →+ V) (hp : Continuous p) (F : V → ℂ) (hF : ContDiff ℝ ∞ F)
    (O : AddSubgroup (WO S T)) (hO : IsOpen (O : Set (WO S T))) (hre : ∀ w, IsRealPt w → w ∈ O)
    (hcov : ∀ w, ∃ γ ∈ ratL T S, w - γ ∈ O)
    (hq : ∀ δ ∈ ratL T S, δ ∈ O → ∀ w ∈ O, F (p (w + δ)) = ψ (-symplOH S T δ w) * F (p w))
    (hl : ∀ u ∈ O, IsFinPt u → p u = 0 ∧ ∀ w ∈ O, ψ (symplOH S T w u) = 1) :
    ∃ f, IsThetaFunO ψ S T f ∧ ∀ w, IsRealPt w → f w = F (p w) := by
  haveI : IsTopologicalAddGroup (Formalism.L2.Theta.AE D) := IsTopologicalRing.to_topologicalAddGroup
  haveI : IsTopologicalAddGroup (WO S T) := Pi.topologicalAddGroup
  haveI : ContinuousSub (WO S T) := IsTopologicalAddGroup.to_continuousSub
  choose c hc hcO using hcov
  let f : WO S T → ℂ := fun w => ψ (-symplOH S T (c w) w) * F (p (w - c w))
  have key : ∀ γ ∈ ratL T S, ∀ w, w - γ ∈ O → f w = ψ (-symplOH S T γ w) * F (p (w - γ)) := by
    intro γ hγ w hw
    have h1 : γ - c w ∈ O := by
      have := O.sub_mem (hcO w) hw
      rwa [sub_sub_sub_cancel_left] at this
    have h2 := hq _ ((ratL T S).sub_mem hγ (hc w)) h1 _ hw
    rw [sub_add_sub_cancel] at h2
    have h3 := psi_rat hψ ((ratL T S).sub_mem hγ (hc w)) hγ
    show ψ (-symplOH S T (c w) w) * F (p (w - c w)) = _
    rw [h2, ← mul_assoc, ← AddChar.map_add_eq_mul, ← one_mul (ψ (-symplOH S T γ w)), ← h3,
      ← AddChar.map_add_eq_mul, sym_sub_right, sym_sub_left γ (c w) w]
    congr 2
    ring
  refine ⟨f, ⟨fun γ w => ?_, ⟨O, hO, fun u hu hu' => ?_⟩, ?_, fun k L hL hL' w => ?_⟩, fun w hw => ?_⟩
  · have hγ : ratW T S γ ∈ ratL T S := ⟨γ, rfl⟩
    have h3 := psi_rat hψ hγ ((ratL T S).add_mem hγ (hc w))
    rw [key _ ((ratL T S).add_mem hγ (hc w)) _ (by rw [add_sub_add_left_eq_sub]; exact hcO w),
      add_sub_add_left_eq_sub, symplOH_add_right]
    rw [symplOH_skew] at h3
    show _ = _ * (ψ (-symplOH S T (c w) w) * F (p (w - c w)))
    rw [neg_add, AddChar.map_add_eq_mul, h3, one_mul, symplOH_add_left, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  · funext w
    obtain ⟨h1, h2⟩ := hl u hu hu'
    have h3 : w + u - c w ∈ O := by
      rw [add_sub_right_comm]; exact O.add_mem (hcO w) hu
    show ψ (symplOH S T w u) * f (w + u) = ψ (-symplOH S T (c w) w) * F (p (w - c w))
    rw [key _ (hc w) _ h3, add_sub_right_comm, map_add, h1, add_zero, ← mul_assoc, ← AddChar.map_add_eq_mul,
      ← one_mul (ψ (-symplOH S T (c w) w)), ← h2 _ (hcO w), ← AddChar.map_add_eq_mul, sym_sub_left,
      symplOH_add_right]
    congr 2
    ring
  · refine continuous_iff_continuousAt.2 fun w₀ => ?_
    have h1 : Continuous fun w => ψ (-symplOH S T (c w₀) w) * F (p (w - c w₀)) :=
      (hψ.1.1.comp (continuous_symplOH S T continuous_const continuous_id).neg).mul
        (hF.continuous.comp (hp.comp (continuous_id.sub continuous_const)))
    refine h1.continuousAt.congr ?_
    have h2 : {w : WO S T | w - c w₀ ∈ O} ∈ 𝓝 w₀ :=
      (hO.preimage (continuous_id.sub continuous_const)).mem_nhds (hcO w₀)
    exact Filter.mem_of_superset h2 fun w hw => (key _ (hc w₀) w hw).symm
  · obtain ⟨lam, hlam, hlam'⟩ := exists_log hψ
    let φ : (Fin k → ℝ) →+ ℂ := lam.comp
      ((AddMonoidHom.mk' (fun v => symplOH S T v (c w)) fun a b => symplOH_add_left S T a b _).comp L)
    have hφ : ContDiff ℝ ∞ φ := contDiff_additive φ (hlam.comp (continuous_symplOH S T hL continuous_const))
    have hpL : ContDiff ℝ ∞ (p.comp L) := ((p.comp L).toRealLinearMap (hp.comp hL)).contDiff
    have e : (fun t => f (w + L t)) =
        fun t => ψ (-symplOH S T (c w) w) * cexp (φ t) * F (p (w - c w) + p.comp L t) := by
      funext t
      rw [key _ (hc w) _ (by rw [add_sub_right_comm]; exact O.add_mem (hcO w) (hre _ (hL' t))), add_sub_right_comm,
        map_add, symplOH_add_right, neg_add, AddChar.map_add_eq_mul, ← symplOH_skew S T (c w) (L t),
        hlam' _ (snd_symplOH S T _ _ (Or.inl (hL' t)))]
      rfl
    rw [e]
    exact (contDiff_const.mul hφ.cexp).mul (hF.comp (contDiff_const.add hpL))
  · rw [key 0 (ratL T S).zero_mem w (by rw [sub_zero]; exact hre w hw), symplOH_zero_left, neg_zero,
      AddChar.map_zero_eq_one, one_mul, sub_zero]
end GlobalTheory.Ker.ZakEx
