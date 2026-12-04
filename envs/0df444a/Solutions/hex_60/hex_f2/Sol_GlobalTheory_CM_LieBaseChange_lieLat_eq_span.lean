-- Prove2me | solution 1 for GlobalTheory.CM.LieBaseChange.lieLat_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:18:35.223716+00:00
-- url     : https://prove2.me/submissions/0341f0db-4960-4e17-a2a0-0cbe71ebeeb0

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinatesStatement
import Definitions.hex_5c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescriptionStatement
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_3e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegLatticeNumberFieldExtensionEqStatement
import Definitions.hex_65.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EigenLatticeNumberFieldBaseChangeStatement
import Definitions.hex_68.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticeHermitianInvariantStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
import Theorems.hex_ea.hex_c8.Thm_GlobalTheory_CM_LieBaseChange_vec_comp
import Theorems.hex_ee.hex_9c.Thm_GlobalTheory_CM_LieBaseChange_image_subset_lieLat
import Theorems.hex_0c.hex_84.Thm_GlobalTheory_CM_LieBaseChange_exists_pow_smul_mem
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_PolFibre_vec_iff
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_64.hex_32.Thm_GlobalTheory_T_lieLattice_localization_modelLieAlgebra
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_T_lie_lattice_local_basis_description
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_67.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_baseChange
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieBaseChange
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {j : K →+* K'}
variable {P : Out.PolAV (Sp (𝓞 K))} {P' : Out.PolAV (Sp (𝓞 K'))} {ξ : P'.A.left ⟶ P.A.left} {F : GenFib P}
  {Q : Out.PolAV (Sp K')} {hd : SmoothOfRelativeDimension F.P₀.g Q.A.hom} {φ' : Q.A.left ⟶ P'.A.left}
  {fib : IsPolFibre (algebraMap (𝓞 K') K') P' (withDim Q F.P₀.g hd) φ'} {v' : Fin F.P₀.g → (epsR K' ⟶ Q.A)}
  {basis : IsLieBasis v'} {ψ : Q.A.left ⟶ F.P₀.A.left}
local notation "F₁" => (GenFib.mk (withDim Q (Out.PolAV.g (GenFib.P₀ F)) hd) φ' fib v' basis : GenFib P')
namespace GlobalTheory.CM.LieBaseChange
theorem _root_.solution (hB : Out.PolBaseChangeSt) (hξ : IsPolFibre (RingOfIntegers.mapRingHom j) P P' ξ)
    (hψ : IsGrpPullback Q.A F.P₀.A (spMap j) ψ) (w : ψ ≫ F.φ = φ' ≫ ξ) (hv : ∀ i, IsVecOver j ψ (F.v i) (v' i)) :
    (F₁).lieLat = Submodule.span (𝓞 K') ((fun c i => j (c i)) '' (F.lieLat : Set (Fin F.P₀.g → K))) := by
  refine le_antisymm (fun c' hc' => ?_) (Submodule.span_le.2 ?_)
  swap
  · rintro _ ⟨c, hc, rfl⟩
    exact image_subset_lieLat hξ.2.1 hψ w hv hc
  obtain ⟨n, r, M, hr, hM, -, hloc⟩ := GlobalTheory.T.lie_lattice_local_basis_description K P F
  have hr' : Ideal.span (Set.range fun i => RingOfIntegers.mapRingHom j (r i)) = ⊤ := by
    have := congrArg (Ideal.map (RingOfIntegers.mapRingHom j)) hr
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hr' c' ?_
  rintro ⟨_, i, rfl⟩
  have h0 : RingOfIntegers.mapRingHom j (r i) ≠ 0 := fun h => (hM i).1 (by
    have := congrArg (algebraMap (𝓞 K') K') h
    exact RingOfIntegers.coe_injective (j.injective (this.trans (by simp))))
  let R := Localization.subalgebra.ofField K (Submonoid.powers (r i)) (powers_le_nonZeroDivisors_of_noZeroDivisors (hM i).1)
  let R' := Localization.subalgebra.ofField K' (Submonoid.powers (RingOfIntegers.mapRingHom j (r i)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  let θ : R →+* R' := IsLocalization.Away.map R R' (RingOfIntegers.mapRingHom j) (r i)
  have hθ : θ.comp (algebraMap (𝓞 K) R) = (algebraMap (𝓞 K') R').comp (RingOfIntegers.mapRingHom j) :=
    IsLocalization.map_comp _
  have e₁ : (algebraMap R K).comp (algebraMap (𝓞 K) R) = algebraMap (𝓞 K) K := (IsScalarTower.algebraMap_eq _ _ _).symm
  have e₂ : (algebraMap R' K').comp (algebraMap (𝓞 K') R') = algebraMap (𝓞 K') K' :=
    (IsScalarTower.algebraMap_eq _ _ _).symm
  have hθ' : (algebraMap R' K').comp θ = j.comp (algebraMap R K) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (r i)) ?_
    rw [RingHom.comp_assoc, hθ, ← RingHom.comp_assoc, e₂, RingHom.comp_assoc, e₁]
    rfl
  obtain ⟨G, κ, hκ⟩ := exists_isPolFibre hB (algebraMap (𝓞 K) R) P
  obtain ⟨G', κ', hκ'⟩ := exists_isPolFibre hB (algebraMap (𝓞 K') R') P'
  obtain ⟨ζ, hζ, hζκ⟩ := PolFibre.cancel (g := algebraMap R K) hκ (by rw [e₁]; exact F.fib)
  obtain ⟨ζ', hζ', hζκ'⟩ := PolFibre.cancel (g := algebraMap R' K') hκ' (by rw [e₂]; exact fib)
  obtain ⟨χ, hχ, hχκ⟩ := PolFibre.cancel (g := θ) hκ (by rw [hθ]; exact PolFibre.comp hξ hκ')
  have hsq : ψ ≫ ζ = ζ' ≫ χ := by
    refine hκ.2.1.1.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hζκ, hχκ, w, ← hζκ', Category.assoc]
    · rw [Category.assoc, Category.assoc, hζ.2.1.1.w, hχ.2.1.1.w, ← Category.assoc, ← Category.assoc, hψ.1.w,
        hζ'.2.1.1.w, Category.assoc, Category.assoc, spMap_comp_spMap, spMap_comp_spMap, hθ']
  obtain ⟨e, he, hx⟩ := hloc i R G.A κ ζ
    (IsLocalization.map_units R (⟨r i, Submonoid.mem_powers _⟩ : Submonoid.powers (r i))) hκ.2.1 hζ.2.1 hζκ
  choose x hx hxM using hx
  haveI := G.isAb.comm
  haveI := G'.isAb.comm
  haveI := G.smoothDim
  obtain ⟨e', he', hee'⟩ := exists_isLieBasis_baseChange R R' θ G.A G'.A χ hχ.2.1
    (SmoothOfRelativeDimension.smooth G.g _) _ e he
  choose x' hx' using fun k => (existsUnique_isVecOver hζ'.2.1.1 (e' k)).exists
  have hxM' : ∀ k, IsLieComb ((M i).map j k) v' (x' k) := fun k => by
    refine Chart.comb_baseChange j hψ (hxM k) hv ?_
    refine (PolFibre.vec_iff hζ.2.1.1 hψ.1.w (hx k)).2 ?_
    rw [hsq, ← hθ']
    exact vec_comp (hee' k) (hx' k)
  obtain ⟨a, ha⟩ := (GlobalTheory.T.lieLattice_localization_modelLieAlgebra K' P' F₁ R' (Submonoid.powers (RingOfIntegers.mapRingHom j (r i))) G'.A κ' ζ' e' x'
    ((M i).map j) hκ'.2.1 hζ'.2.1 hζκ' he' fun k => ⟨hx' k, hxM' k⟩).2 c' hc'
  have hin := (GlobalTheory.T.lieLattice_localization_modelLieAlgebra K P F R (Submonoid.powers (r i)) G.A κ ζ e x (M i) hκ.2.1 hζ.2.1 hζκ he
    fun k => ⟨hx k, hxM k⟩).1
  rw [ha]
  refine exists_pow_smul_mem (RingOfIntegers.mapRingHom j (r i)) _ _ (fun k => ?_) a
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hin k
  refine ⟨l, Submodule.subset_span ⟨_, hl, funext fun t => ?_⟩⟩
  simp only [Pi.smul_apply, Algebra.smul_def, map_mul, map_pow, Matrix.map_apply]
  rfl
end GlobalTheory.CM.LieBaseChange
