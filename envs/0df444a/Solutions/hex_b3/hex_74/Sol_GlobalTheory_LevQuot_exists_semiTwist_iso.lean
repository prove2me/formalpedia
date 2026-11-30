-- Prove2me | solution 1 for GlobalTheory.LevQuot.exists_semiTwist_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:02:50.121242+00:00
-- url     : https://prove2.me/submissions/a2c58b26-540e-43a4-8e8e-cd4ffb7a5a38

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_61.hex_78.Thm_GlobalTheory_LevQuot_SemiTwist_eq_id
import Theorems.hex_5e.hex_71.Thm_GlobalTheory_LevQuot_exists_semiTwist
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_b6.hex_b9.Thm_GlobalTheory_Moduli_LevelAction_etaA_congr
import Theorems.hex_77.hex_78.Thm_GlobalTheory_Moduli_LevelAction_exists_comp_sabMap
import Theorems.hex_d2.hex_bd.Thm_GlobalTheory_Moduli_LevelAction_mem_of_modN
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3e.hex_f1.Thm_GlobalTheory_SimAlg_dvd_mult_tower
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_SimAlg_exists_form_eq_one
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_ca.hex_b5.Thm_GlobalTheory_SimAlg_modN_neg
import Theorems.hex_08.hex_40.Thm_GlobalTheory_SimAlg_modN_of_mul
import Theorems.hex_44.hex_3f.Thm_GlobalTheory_SimLift_exists_inv
import Theorems.hex_47.hex_27.Thm_GlobalTheory_SimMult_exists_scalar
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_exists_sim_lift
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LevQuot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H}
namespace GlobalTheory.LevQuot
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) (l₀ : Level H) (hA : l₀.A = 1) (hM : l.M = l₀.M)
    (hMb : l.Mb = l₀.Mb) (Xo : Moduli D l) (σ : KA l ≃+* KA l) (hρ : σ (baseKA l).ρ = (baseKA l).ρ) :
    ∃ (ρ : Xo.X ≅ Xo.X) (m : SABMap Xo.univ.t Xo.univ.t ρ.hom) (g : D.La →ₗ[𝓞 E] D.La),
      SemiTwist Xo ρ.hom m.φ g σ.toRingHom := by
  obtain ⟨a₀, b₀, hab⟩ := GlobalTheory.SimAlg.exists_form_eq_one hpq
  have hA0 : NeZero l.A := ⟨l.A_pos.ne'⟩
  have hprim := (baseKA l).ζ_prim
  have hz : (baseKA l).ζ ≠ 0 := hprim.ne_zero l.A_pos.ne'
  have hcong : ∀ a b : ℤ, (l.A : ℤ) ∣ a - b → (baseKA l).ζ ^ a = (baseKA l).ζ ^ b := by
    rintro a b ⟨k, hk⟩
    rw [show a = b + l.A * k by linarith, zpow_add₀ hz, zpow_mul, zpow_natCast, hprim.pow_eq_one, one_zpow,
      _root_.mul_one]
  have hσp : IsPrimitiveRoot (σ (baseKA l).ζ) l.A := hprim.map_of_injective σ.injective
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hσp.pow_eq_one
  have hcop : i.Coprime l.A := (hprim.pow_iff_coprime l.A_pos i).1 (hi ▸ hσp)
  have hMpos : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hN : 0 < l.M * l.A := Nat.mul_pos hMpos l.A_pos
  have hN0 : NeZero (l.M * l.A) := ⟨hN.ne'⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (m := l.M * l.A) (n := l.A) (dvd_mul_left _ _)
    (ZMod.unitOfCoprime i hcop)
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℤ, ν = ((v : ZMod (l.M * l.A)).val : ℤ) := ⟨_, rfl⟩
  have hνN : IsCoprime ν ((l.M * l.A : ℕ) : ℤ) := by
    rw [hνdef]
    exact Nat.isCoprime_iff_coprime.2 (ZMod.val_coe_unit_coprime v)
  have hνi : (l.A : ℤ) ∣ ν - i := by
    have h2 := congrArg (fun w : (ZMod l.A)ˣ => (w : ZMod l.A)) hv
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_eq_val] at h2
    have h3 : ((i : ℤ) : ZMod l.A) = ((ν : ℤ) : ZMod l.A) := by
      rw [hνdef]
      push_cast
      exact h2.symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
  obtain ⟨c, hcN, hcM, -⟩ := GlobalTheory.SimMult.exists_scalar H l₀ (l.M * l.A) hN
    (by rw [← hM]; exact dvd_mul_right _ _) (by rw [hA]; exact one_dvd _) ν hνN
    (by rw [hA, Nat.cast_one]; exact one_dvd _)
  let fc : D.La →ₗ[𝓞 E] D.La := c • LinearMap.id
  have hfc : ∀ a b, ((l.M * l.A : ℕ) : ℤ) ∣ D.EF (fc a) (fc b) - ν * D.EF a b := by
    intro a b
    obtain ⟨t, ht⟩ := hcN
    have hc' : H.bar c * c = (ν : 𝓞 E) + ((l.M * l.A : ℕ) : 𝓞 E) * t := by linear_combination ht
    refine ⟨D.EF a (t • b), ?_⟩
    simp only [fc, LinearMap.smul_apply, LinearMap.id_apply]
    rw [D.adj, smul_smul, hc', add_smul, mul_smul]
    simp only [map_add, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, map_zsmul, map_nsmul, zsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hgl⟩ := GlobalTheory.exists_sim_lift E H D (l.M * l.A) fc ν hN hνN hfc
  have hgA : (l.A : ℤ) ∣ g.ν l.A - i := by
    have t1 := GlobalTheory.SimAlg.dvd_mult_tower g l.A_pos hMpos hab
    rw [Nat.mul_comm] at t1
    have t2 : (l.A : ℤ) ∣ g.ν (l.M * l.A) - ν :=
      (Int.natCast_dvd_natCast.2 (Nat.dvd_mul_left l.A l.M)).trans hgl.2
    have := dvd_add (dvd_add (dvd_neg.2 t1) t2) hνi
    rw [show g.ν l.A - (i : ℤ) = -(g.ν (l.M * l.A) - g.ν l.A) + (g.ν (l.M * l.A) - ν) + (ν - i) by ring]
    exact this
  have hζ : σ.toRingHom (baseKA l).ζ = (baseKA l).ζ ^ g.ν l.A := by
    show σ (baseKA l).ζ = _
    rw [← hi, ← zpow_natCast]
    exact hcong _ _ (by rw [← neg_sub]; exact dvd_neg.2 hgA)
  have hgM : ∀ a, g.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro a
    have t1 := GlobalTheory.Moduli.LevelAction.mem_of_modN (D := D) l
      (GlobalTheory.SimAlg.modN_neg (g.tower l.M l.A hMpos l.A_pos a))
    have t2 := GlobalTheory.Moduli.LevelAction.mem_of_modN (D := D) l (GlobalTheory.SimAlg.modN_of_mul (hgl.1 a))
    have t3 : (c - 1) • a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) :=
      Submodule.smul_mem_smul (by rw [hMb]; exact hcM) Submodule.mem_top
    have := add_mem (add_mem t1 t2) t3
    convert this using 1
    simp only [fc, LinearMap.smul_apply, LinearMap.id_apply, sub_smul, one_smul]
    abel
  obtain ⟨f, m, h⟩ := exists_semiTwist hpq Xo σ.toRingHom g hρ hζ hgM
  obtain ⟨g', hg'⟩ := GlobalTheory.SimAlg.exists_inv g hab
  have hρ' : σ.symm.toRingHom (baseKA l).ρ = (baseKA l).ρ :=
    σ.injective (by rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hρ])
  have hζ' : σ.symm.toRingHom (baseKA l).ζ = (baseKA l).ζ ^ g'.ν l.A := by
    apply σ.injective
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, map_zpow₀,
      ← RingEquiv.coe_toRingHom, ← RingEquiv.toRingHom_eq_coe, hζ, ← zpow_mul, ← zpow_one (baseKA l).ζ,
      ← zpow_mul, _root_.one_mul]
    exact hcong _ _ (by rw [← neg_sub]; exact dvd_neg.2 (hg' l.A l.A_pos).2)
  have hg'M : ∀ a, g'.f l.M a - a ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) := by
    intro a
    have := sub_mem (GlobalTheory.Moduli.LevelAction.mem_of_modN (D := D) l ((hg' l.M hMpos).1 a).2)
      (hgM (g'.f l.M a))
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨f', m', h'⟩ := exists_semiTwist hpq Xo σ.symm.toRingHom g' hρ' hζ' hg'M
  obtain ⟨n₁, hn₁⟩ := GlobalTheory.Moduli.LevelAction.exists_comp_sabMap m m' (rfl : f ≫ f' = f ≫ f')
  obtain ⟨n₂, hn₂⟩ := GlobalTheory.Moduli.LevelAction.exists_comp_sabMap m' m (rfl : f' ≫ f = f' ≫ f)
  have e₁ : f ≫ f' = 𝟙 _ := by
    refine SemiTwist.eq_id n₁ (by rw [hn₁]; exact SemiTwist.comp h h') ?_ fun a => ?_
    · exact RingHom.ext fun x => by simp
    · exact GlobalTheory.Moduli.LevelAction.etaA_congr Xo.univ ((hg' l.A l.A_pos).1 a).2
  have e₂ : f' ≫ f = 𝟙 _ := by
    refine SemiTwist.eq_id n₂ (by rw [hn₂]; exact SemiTwist.comp h' h) ?_ fun a => ?_
    · exact RingHom.ext fun x => by simp
    · exact GlobalTheory.Moduli.LevelAction.etaA_congr Xo.univ ((hg' l.A l.A_pos).1 a).1
  exact ⟨⟨f, f', e₁, e₂⟩, m, g.f l.A, h⟩
end GlobalTheory.LevQuot
