-- Prove2me | solution 1 for GlobalTheory.PicAffineSpace.exists_local_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:24.542708+00:00
-- url     : https://prove2.me/submissions/cd37060f-6d35-4c80-bb90-2031efc0a915

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_8c.hex_d0.Thm_GlobalTheory_PicAffineSpace_exists_generator_away
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_af.hex_08.Thm_GlobalTheory_AbLaw_SecOnR_chart_apply
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_AbLaw_SecOnR_invertible
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_AbLaw_SecOn_chart_apply
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_restrict
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_AbLaw_SecOn_invertible
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PicAffineSpace
variable {X Y : Scheme.{0}}
namespace GlobalTheory.PicAffineSpace
theorem _root_.solution (p : Y ⟶ X) {N : LB Y} (hN : N.IsLB) {V : X.Opens}
    (hV : IsAffineOpen (p ⁻¹ᵁ V)) [IsDomain Γ(X, V)] [IsIntegrallyClosed Γ(X, V)] {σ : Type}
    (E : MvPolynomial σ Γ(X, V) ≃+* Γ(Y, p ⁻¹ᵁ V)) (hE : ∀ a, E (MvPolynomial.C a) = (p.app V).hom a)
    {x : X} (hx : x ∈ V) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : ∀ i, Γ(Y, p ⁻¹ᵁ U ⊓ N.U i)ˣ,
      ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (i j : N.ι), p (f z) ∈ U → f z ∈ N.U i → f z ∈ N.U j →
        gm f z _ (s i) = gm f z _ (N.g i j) * gm f z _ (s j) := by
  haveI := SecOn.invertible hN hV
  obtain ⟨s, a, ha, hs⟩ := exists_generator_away (M := SecOn N (p ⁻¹ᵁ V)) E
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.germ V x hx).hom)
    (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  rw [hE] at hs
  have l : ∀ i, p ⁻¹ᵁ X.basicOpen a ⊓ N.U i ≤ p ⁻¹ᵁ V ⊓ N.U i := fun i =>
    inf_le_inf_right _ (p.preimage_mono (X.basicOpen_le a))
  have hu : ∀ i, IsUnit (rs Y (l i) (GlobalTheory.LB.coord s i)) := fun i =>
    Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      obtain ⟨b, hb, hyb⟩ := hV.exists_basicOpen_le (V := p ⁻¹ᵁ X.basicOpen a ⊓ N.U i) ⟨y, hy⟩ (l i hy).1
      have hi : Y.basicOpen b ≤ N.U i := hb.trans inf_le_right
      obtain ⟨n, t, ht⟩ := SecOn.exists_pow_smul_eq_restrict hN hV.isCompact hV.isQuasiSeparated b
        (Y.basicOpen_le b) rfl ((SecOn.chart hN i hi).symm 1)
      obtain ⟨r, hr⟩ := hs t
      have h₁ := congrArg (fun m => SecOn.chart hN i hi (SecOn.restrict N (Y.basicOpen_le b) m)) hr
      simp only [LinearMap.map_smulₛₗ, ← ht, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
        _root_.mul_one] at h₁
      have u₁ : IsUnit (rs Y (Y.basicOpen_le b) b) := Y.toRingedSpace.isUnit_res_basicOpen b
      have u₂ : IsUnit (rs Y (Y.basicOpen_le b) ((p.app V).hom a)) := by
        have hle : Y.basicOpen b ≤ Y.basicOpen ((p.app V).hom a) := by
          rw [← Scheme.preimage_basicOpen]
          exact hb.trans inf_le_left
        have := (Y.toRingedSpace.isUnit_res_basicOpen ((p.app V).hom a)).map (rs Y hle)
        exact (congrArg IsUnit (rs_rs (Y.basicOpen_le _) hle _)).mp this
      have u₃ := isUnit_of_mul_isUnit_right (h₁ ▸ u₂.mul (u₁.pow n))
      have e₁ : SecOn.chart hN i hi (SecOn.restrict N (Y.basicOpen_le b) s) =
          rs Y hb (rs Y (l i) (GlobalTheory.LB.coord s i)) := by
        rw [SecOn.chart_apply, SecOn.coord_restrict, rs_rs, rs_rs]
      rw [e₁] at u₃
      exact (congrArg IsUnit (TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hb) y hyb _)).mp
        (u₃.map (Y.presheaf.germ _ y hyb).hom)
  refine ⟨X.basicOpen a, (X.mem_basicOpen a x hx).2 (IsLocalRing.notMem_maximalIdeal.1 ha),
    fun i => (hu i).unit, fun Z f z i j h hi hj => ?_⟩
  let O := p ⁻¹ᵁ X.basicOpen a ⊓ N.U i ⊓ N.U j
  have hz : f z ∈ O := ⟨⟨h, hi⟩, hj⟩
  have l₁ : O ≤ p ⁻¹ᵁ X.basicOpen a ⊓ N.U i := inf_le_left
  have l₂ : O ≤ p ⁻¹ᵁ X.basicOpen a ⊓ N.U j := inf_le_inf_right _ inf_le_left
  have l₃ : O ≤ N.U i ⊓ N.U j := inf_le_inf_right _ inf_le_right
  have : res l₁ (hu i).unit = res l₃ (N.g i j) * res l₂ (hu j).unit := Units.ext <|
    (rs_rs (l i) l₁ _).trans ((SecOn.compat s i j _ (l₂.trans (l j)) l₃).trans
      (congrArg _ (rs_rs (l j) l₂ _).symm))
  rw [← gm_res f z l₁ hz, this, map_mul, gm_res f z _ hz, gm_res f z _ hz]
end GlobalTheory.PicAffineSpace
