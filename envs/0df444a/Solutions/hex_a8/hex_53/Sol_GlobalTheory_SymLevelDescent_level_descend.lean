-- Prove2me | solution 1 for GlobalTheory.SymLevelDescent.level_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:44:28.433651+00:00
-- url     : https://prove2.me/submissions/ece934dc-a827-448f-8035-f3efabb58241

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendField
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibre
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Theorems.hex_36.hex_1e.Thm_GlobalTheory_SymLevelDescent_unitOn_zpow
import Theorems.hex_12.hex_26.Thm_GlobalTheory_SymLevelDescent_isPrimitiveRoot_unitOn_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_2b.Thm_GlobalTheory_T_weilPairing_fieldExtension_iff
import Theorems.hex_c8.hex_43.Thm_GlobalTheory_ThetaDescent_epi_spMap
import Theorems.hex_f2.hex_47.Thm_GlobalTheory_ThetaDescent_map_prod_pow
import Theorems.hex_b4.hex_12.Thm_GlobalTheory_ThetaDescent_preHom_injective
import Theorems.hex_e6.hex_36.Thm_GlobalTheory_ThetaDescent_pushHom_bijective
import Theorems.hex_be.hex_f2.Thm_GlobalTheory_ThetaDescent_weilIs_congr
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_exists_algClosed_join_of_two_field_extensions
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SymLevelDescent
open GlobalTheory.ThetaDescent
namespace GlobalTheory.SymLevelDescent
theorem _root_.solution {K₀ K : Type} [Field K₀] [Field K] (i : K₀ →+* K) (Q : Out.PolAV (Sp K))
    (A₀ : Over (Sp K₀)) [GrpObj A₀] (hab : IsAbelianScheme A₀) (hdim : SmoothOfRelativeDimension Q.g A₀.hom)
    (L₀ : LB A₀.left) (hL : L₀.IsLB) (hr : Out.Rigidified A₀ L₀) (hs : Out.Sym A₀ L₀) (hamp : Out.RelAmple A₀ L₀)
    (hk : Out.KTriv A₀ L₀) {φ : Q.A.left ⟶ A₀.left} (hp : IsGrpPullback Q.A A₀ (spMap i) φ)
    (hw : LBIso Q.L (L₀.pull φ)) (k : ℕ) (z : K₀ˣ) (t : Out.Level Q k (unitOn (Units.map i.toMonoidHom z)))
    (pt₀ : Fin (2 * Q.g) → (Out.baseOver (Sp K₀) ⟶ A₀)) (hpt : ∀ a, (t.pt a).left ≫ φ = spMap i ≫ (pt₀ a).left) :
    Nonempty (Out.Level ⟨A₀, hab, Q.g, hdim, L₀, hL, hr, hs, hamp, hk⟩ k (unitOn z)) := by
  let U : Over.mk ((Out.baseOver (Sp K)).hom ≫ spMap i) ⟶ Out.baseOver (Sp K₀) := Over.homMk (spMap i) (by simp)
  haveI : Epi U.left := epi_spMap i
  have hU : ∀ a, pushHom hp _ (t.pt a) = preHom U (pt₀ a) := fun a => Over.OverMorphism.ext (hpt a)
  have key : ∀ (K' : Type) [Field K'] (x : Sp K' ⟶ Sp K₀), ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (s : Sp Ω ⟶ Sp K) (N : Type) (_ : Monoid N) (P : (Over.mk s ⟶ Q.A) →* N) (R : (Over.mk x ⟶ A₀) →* N),
      Function.Bijective P ∧ Function.Injective R ∧
      ∀ a, P ((Over.homMk s (by simp) : Over.mk s ⟶ Out.baseOver _) ≫ t.pt a) =
        R ((Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver _) ≫ pt₀ a) := by
    intro K' _ x
    obtain ⟨x', rfl⟩ := Spec.map_surjective x
    obtain ⟨Ω, _, _, j, j', hj⟩ := GlobalTheory.exists_algClosed_join_of_two_field_extensions K₀ K K' i x'.hom
    have hc : spMap j' ≫ Spec.map x' = spMap j ≫ spMap i := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hj.symm
    let V : Over.mk ((Over.mk (spMap j)).hom ≫ spMap i) ⟶ Over.mk (Spec.map x') := Over.homMk (spMap j') hc
    haveI : Epi V.left := epi_spMap j'
    refine ⟨Ω, inferInstance, inferInstance, spMap j, _, inferInstance, pushHom hp (Over.mk (spMap j)), preHom V,
      pushHom_bijective hp _, preHom_injective V, fun a => ?_⟩
    apply Over.OverMorphism.ext
    show (spMap j ≫ (t.pt a).left) ≫ φ = spMap j' ≫ Spec.map x' ≫ (pt₀ a).left
    rw [Category.assoc, hpt, ← Category.assoc, ← hc, Category.assoc]
  refine ⟨{ pt := pt₀, prim := ?_, torsion := fun a => ?_, indep := ?_, span := ?_, pairing := fun a a' => ?_ }⟩
  · exact (isPrimitiveRoot_unitOn_iff _ _).2 (((isPrimitiveRoot_unitOn_iff _ _).1 t.prim).of_map_of_injective
      (Units.map_injective i.injective))
  · apply preHom_injective U
    rw [map_pow, ← hU, ← map_pow, t.torsion, map_one, map_one]
  · intro K' _ _ x c c' hc
    obtain ⟨Ω, _, _, s, N, _, P, R, hP, hR, H⟩ := key K' x
    refine t.indep Ω s c c' (hP.1 ?_)
    have := congrArg R hc
    unfold Out.linComb at this ⊢
    rw [map_prod_pow, map_prod_pow] at this ⊢
    simpa only [H] using this
  · intro K' _ _ x y₀ hy
    obtain ⟨Ω, _, _, s, N, _, P, R, hP, hR, H⟩ := key K' x
    obtain ⟨y, hy'⟩ := hP.2 (R y₀)
    obtain ⟨c, hc⟩ := t.span Ω s y (hP.1 (by rw [map_pow, hy', ← map_pow, hy, map_one, map_one]))
    refine ⟨c, hR ?_⟩
    have := (congrArg P hc).trans hy'
    unfold Out.linComb at this ⊢
    rw [map_prod_pow] at this ⊢
    simpa only [H] using this
  · haveI := hab.comm
    have h₁ := (GlobalTheory.weilIs_grpPullback_of_comm _ _ A₀ Q.A (spMap i) φ L₀ Q.L hL Q.isLB hp hw _ k (t.pt a) (t.pt a')
      (U ≫ pt₀ a) (U ≫ pt₀ a') _ (hpt a).symm (hpt a').symm).1 (t.pairing a a')
    rw [unitOn_zpow] at h₁ ⊢
    refine (GlobalTheory.T.weilPairing_fieldExtension_iff _ A₀ K₀ K i (𝟙 _) L₀ k (pt₀ a) (pt₀ a') _ hab hL).1 ?_
    rw [map_zpow]
    exact (weilIs_congr (by simp) L₀ k _ _ _ _ rfl rfl _).1 h₁
end GlobalTheory.SymLevelDescent
