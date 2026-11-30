-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS.red_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:05:52.781827+00:00
-- url     : https://prove2.me/submissions/531d2dd3-19fd-4a26-a9b1-2f9d343e5945

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_be.hex_ee.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_uniformizer_mem_delta_invariants
import Theorems.hex_b7.hex_03.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evalZero_C
import Theorems.hex_e6.hex_e7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evalZero_X_eq_pi0
import Theorems.hex_8b.hex_1e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evalZero_mul
import Theorems.hex_2d.hex_44.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ShB_evaluation_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_fd.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ__D_smulA_f36fb5a3786a
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) (hz : PowerSeries.constantCoeff W.π₀₁ = 0)
    (hπu : IsUnit (algebraMap (LetA O n) W.EE W.π₀)) {r : ℕ} (e : Fin r → W.DD T)
    (he : Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsBas W T i e) :
    ∃ red : ↥(NDl W T i) →ₗ[O] (Fin r → O), IsRed W T i red ∧
      ∀ (x : ↥(NDl W T i)) (a : Fin r → PowerSeries O),
        (x : W.DD T) = ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a k) • e k → red x = fun k => PowerSeries.constantCoeff (a k) := by
  classical
  have hinjπ : ∀ y : W.DD T, W.π₀ • y = 0 → y = 0 := by
    intro y hy
    rw [← algebraMap_smul W.EE W.π₀ y] at hy
    obtain ⟨u, hu⟩ := hπu
    have := congrArg (fun z => (↑u⁻¹ : W.EE) • z) hy
    simp only [smul_zero, ← hu, smul_smul, Units.inv_mul, one_smul] at this
    exact this
  have hex : ∀ x : ↥(NDl W T i), ∃! a : Fin r → PowerSeries O,
      (x : W.DD T) = ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a k) • e k := fun x => he.2 x x.2.1 x.2.2
  let coord : ↥(NDl W T i) → Fin r → PowerSeries O := fun x => (hex x).exists.choose
  have hcoord : ∀ x : ↥(NDl W T i), (x : W.DD T) = ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (coord x k) • e k :=
    fun x => (hex x).exists.choose_spec
  have huniq : ∀ (x : ↥(NDl W T i)) (a : Fin r → PowerSeries O),
      (x : W.DD T) = ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a k) • e k → coord x = a :=
    fun x a ha => (hex x).unique (hcoord x) ha
  let red : ↥(NDl W T i) →ₗ[O] (Fin r → O) :=
    { toFun := fun x k => PowerSeries.constantCoeff (coord x k)
      map_add' := by
        intro x y
        have h := huniq (x + y) (coord x + coord y) (by
          rw [Submodule.coe_add, hcoord x, hcoord y, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Pi.add_apply, ShB.evaluation_add W hz, add_smul])
        funext k; rw [h]; simp
      map_smul' := by
        intro c x
        have h := huniq (c • x) (fun k => PowerSeries.C c * coord x k) (by
          rw [Submodule.coe_smul, hcoord x, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ShB.evalZero_mul W hz, ShB.evalZero_C, mul_smul, algebraMap_smul])
        funext k; rw [h]; simp }
  refine ⟨red, ⟨?_, ?_⟩, fun x a ha => by
    funext k; show PowerSeries.constantCoeff (coord x k) = _; rw [huniq x a ha]⟩
  · intro lam
    have hmem : (∑ k, lam k • e k : W.DD T) ∈ NDl W T i := Submodule.sum_mem _ fun k _ =>
      (NDl W T i).smul_mem (lam k) (show e k ∈ NDl W T i from ⟨(he.1 k).1, (he.1 k).2⟩)
    refine ⟨⟨_, hmem⟩, ?_⟩
    have h := huniq ⟨_, hmem⟩ (fun k => PowerSeries.C (lam k)) (by
      show (∑ k, lam k • e k : W.DD T) = _
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ShB.evalZero_C, algebraMap_smul])
    funext k
    show PowerSeries.constantCoeff (coord ⟨_, hmem⟩ k) = lam k
    rw [h]; simp
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx0
      have hdv : ∀ k, ∃ a', coord x k = PowerSeries.X * a' := fun k =>
        PowerSeries.X_dvd_iff.mpr (congrFun hx0 k)
      choose a' ha' using hdv
      let y : W.DD T := ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a' k) • e k
      have hxy : (x : W.DD T) = W.π₀ • y := by
        rw [hcoord x, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ha' k, ShB.evalZero_mul W hz, ShB.evalZero_X_eq_pi0 W hz, mul_smul]
      have hyN : y ∈ W.N T := Submodule.sum_mem _ fun k _ => (W.N T).smul_mem _ (he.1 k).1
      have hyl : (letE i : LetA O n) • y = y := by
        simp only [y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_comm, (he.1 k).2.1]
      have hyΔ : ∀ δ ∈ W.DelF, W.γD T δ y = y := by
        intro δ hδ
        have h2 := Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.γD_smulA W T δ W.π₀ y
        rw [uniformizer_mem_delta_invariants W δ hδ, ← hxy, x.2.2.2 δ hδ, hxy] at h2
        have h1 : W.π₀ • (W.γD T δ y - y) = 0 := by rw [smul_sub, ← h2, sub_self]
        exact sub_eq_zero.mp (hinjπ _ h1)
      exact ⟨y, ⟨hyN, hyl, hyΔ⟩, by simp [hxy]⟩
    · rintro ⟨y, hy, hxy⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at hxy
      have h := huniq x (fun k => PowerSeries.X * coord ⟨y, hy⟩ k) (by
        rw [Submodule.subtype_apply] at hxy
        have hy' : y = ∑ k, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (coord ⟨y, hy⟩ k) • e k := hcoord ⟨y, hy⟩
        rw [← hxy]
        conv_lhs => rw [hy']
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ShB.evalZero_mul W hz, ShB.evalZero_X_eq_pi0 W hz, mul_smul])
      funext k
      show PowerSeries.constantCoeff (coord x k) = 0
      rw [h]; simp
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS
