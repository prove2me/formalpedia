-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HF.torsion_of_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:14:40.994788+00:00
-- url     : https://prove2.me/submissions/5641c8ae-d717-4028-840b-42daf908d831

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Definitions.hex_50.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoPullbackEquiv
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModuleModNBasisStatement
import Definitions.hex_b8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCpt
import Theorems.hex_21.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_HF_pow_val_intCast
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_83.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_ef_dvd
import Theorems.hex_01.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_epi_spMap_field
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_PtTie_IsTransPull_pow_eq_one
import Theorems.hex_7f.hex_da.Thm_GlobalTheory_T_projective_module_mod_N_basis
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HF
namespace GlobalTheory.CompanionTheory.Ar.HF
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    {X : Scheme.{0}} (t : SAB H X) {Ω : Type} [Field Ω] (ξ : Sp Ω ⟶ X) (N : ℕ) (hN0 : 0 < N) (ζ : Ωˣ)
    (hζ : IsPrimitiveRoot ζ N) (k : Type) [Field k] [IsAlgClosed k] (iK : Ω →+* k)
    (I : XR.TateIsoAt D t (spMap iK ≫ ξ)) (hFT : FullTorsion t.G ξ N)
    (ew : (Over.mk ξ ⟶ t.G) → (Over.mk ξ ⟶ t.G) → Ωˣ) (hew : GenWeil t.G t.PP.L ξ N ew) :
    ∃ (τ : (Fin (D.p + D.q) → 𝓞 E) → (Over.mk ξ ⟶ t.G))
      (e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod N),
      (∀ x x', τ (x + x') = τ x * τ x') ∧ (∀ (a : 𝓞 E) x, τ (a • x) = τ x ≫ t.act.act a) ∧
      (∀ g, g ^ N = 1 ↔ ∃ x, τ x = g) ∧ (∀ x x', ew (τ x) (τ x') = ζ ^ (e x x').val) ∧ (∀ x, e x x = 0) ∧
      (∀ (a : 𝓞 E) x x', e (a • x) x' = e x (RingOfIntegers.mapRingEquiv (HT.cmConj E) a • x')) ∧
      (∀ φ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod N, ∃ x, e x = φ) ∧ ∀ x, e x = 0 → ∃ x', x = N • x' := by
  classical
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : Epi (spMap iK) := WeilObj.epi_spMap_field Ω k iK
  have inj : ∀ x x' : Over.mk ξ ⟶ t.G, WeilObj.extPt ξ iK ≫ x = WeilObj.extPt ξ iK ≫ x' → x = x' :=
    fun x x' h => by
      have h' : spMap iK ≫ x.left = spMap iK ≫ x'.left := congrArg CommaMorphism.left h
      exact Over.OverMorphism.ext ((cancel_epi (spMap iK)).1 h')
  have lift : ∀ a, ∃ x : Over.mk ξ ⟶ t.G, x ^ N = 1 ∧ WeilObj.extPt ξ iK ≫ x = I.ev N a := by
    intro a
    have ht : (I.ev N a) ^ N = 1 := (I.onto N hN0 _).2 ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hFT k iK (I.ev N a) ht
    have hxe : WeilObj.extPt ξ iK ≫ x = I.ev N a := Over.OverMorphism.ext hx.symm
    refine ⟨x, inj _ _ ?_, hxe⟩
    rw [MonObj.comp_pow, hxe, ht, MonObj.comp_one]
  choose ev hevN hev using lift
  have hadd : ∀ a b, ev (a + b) = ev a * ev b := fun a b => inj _ _ (by
    rw [MonObj.comp_mul, hev, hev, hev, I.add])
  have hlin : ∀ (c : 𝓞 E) a, ev (c • a) = ev a ≫ t.act.act c := fun c a => inj _ _ (by
    rw [← Category.assoc, hev, hev]; exact I.lin N c a)
  obtain ⟨φ, hφ1, hφ2⟩ := GlobalTheory.T.projective_module_mod_N_basis E D.La D.fin D.proj (D.p + D.q) N D.rank hN0

  have hζΩ : IsPrimitiveRoot (ζ : Ω) N := hζ.map_of_injective (f := Units.coeHom Ω) Units.val_injective
  have hζK : IsPrimitiveRoot (iK ζ) N := hζΩ.map_of_injective iK.injective
  have hIK : IsPrimitiveRoot ((I.ζ N : kˣ) : k) N :=
    (I.ζ_prim N hN0).map_of_injective (f := Units.coeHom k) Units.val_injective
  obtain ⟨u, -, hu⟩ := hζK.eq_pow_of_pow_eq_one (ξ := ((I.ζ N : kˣ) : k)) hIK.pow_eq_one
  have hcop : u.Coprime N := by
    have h1 : IsPrimitiveRoot (iK ζ ^ u) N := by rw [hu]; exact hIK
    exact (hζK.pow_iff_coprime hN0 u).1 h1
  obtain ⟨v, hv⟩ : ∃ v : ZMod N, (u : ZMod N) * v = 1 := by
    obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime u N).2 hcop
    exact ⟨((w⁻¹ : (ZMod N)ˣ) : ZMod N), by rw [← hw]; exact w.mul_inv⟩
  let e : (Fin (D.p + D.q) → 𝓞 E) →+ (Fin (D.p + D.q) → 𝓞 E) →+ ZMod N :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun x' => (u : ZMod N) * ((D.EF (φ x) (φ x') : ℤ) : ZMod N))
      fun a b => by simp only [map_add, Int.cast_add, mul_add]) fun a b => by
      ext y
      simp [map_add, mul_add, LinearMap.add_apply]
  have he : ∀ x x', e x x' = (u : ZMod N) * ((D.EF (φ x) (φ x') : ℤ) : ZMod N) := fun _ _ => rfl
  have hevk : ∀ a, (I.ev N a).left = spMap iK ≫ (ev a).left := fun a => by rw [← hev a]; rfl
  have hkill : ∀ (x : Fin (D.p + D.q) → 𝓞 E), ∀ b, ev (φ x + N • b) = ev (φ x) := by
    intro x b
    refine inj _ _ ?_
    rw [hev, hev, I.add, ((I.ker N hN0 (N • b)).2 ⟨b, rfl⟩), _root_.mul_one]
  have hcast : ∀ x c, ∃ y, ((D.EF x c : ℤ) : ZMod N) = ((D.EF x (φ y) : ℤ) : ZMod N) ∧ ∃ b, c = φ y + N • b := by
    intro x c
    obtain ⟨y, b, hb⟩ := hφ1 c
    refine ⟨y, ?_, b, hb⟩
    rw [hb, map_add, map_nsmul]
    simp
  have hcastL : ∀ x b c, ((D.EF (x + N • b) c : ℤ) : ZMod N) = ((D.EF x c : ℤ) : ZMod N) := by
    intro x b c
    rw [map_add, map_nsmul]
    simp
  have hwell : ∀ (ψ₀ : (Fin (D.p + D.q) → 𝓞 E) →+ ZMod N) x b, φ x = N • b → ψ₀ x = 0 := by
    intro ψ₀ x b h
    obtain ⟨x', rfl⟩ := hφ2 x b h
    rw [map_nsmul]
    simp
  refine ⟨fun x => ev (φ x), e, fun x x' => by
    show ev (φ (x + x')) = ev (φ x) * ev (φ x')
    rw [map_add, hadd], fun a x => by
    show ev (φ (a • x)) = ev (φ x) ≫ t.act.act a
    rw [map_smul, hlin], ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      have h1 : (WeilObj.extPt ξ iK ≫ g) ^ N = 1 := by rw [← MonObj.comp_pow, hg, MonObj.comp_one]
      obtain ⟨a, ha⟩ := (I.onto N hN0 _).1 h1
      obtain ⟨x, b, hb⟩ := hφ1 a
      refine ⟨x, inj _ _ ?_⟩
      show WeilObj.extPt ξ iK ≫ ev (φ x) = _
      rw [← hkill x b, ← hb, hev, ha]
    · rintro ⟨x, rfl⟩
      exact hevN _
  · intro x x'
    show ew (ev (φ x)) (ev (φ x')) = ζ ^ (e x x').val
    have h1 : ((I.ζ N ^ D.EF (φ x) (φ x') : kˣ) : k) = iK (ew (ev (φ x)) (ev (φ x'))) :=
      (hew.weil _ _ (hevN _) (hevN _) k iK (I.ev N (φ x)) (I.ev N (φ x')) (I.ζ N ^ D.EF (φ x) (φ x'))
        (hevk _) (hevk _)).1 (I.isom N hN0 _ _)
    have hζN : ζ ^ N = 1 := hζ.pow_eq_one
    have h2 : e x x' = (((u : ℤ) * D.EF (φ x) (φ x') : ℤ) : ZMod N) := by
      rw [he]; push_cast; rfl
    rw [h2, pow_val_intCast ζ N hζN]
    have h3 : I.ζ N = Units.map iK.toMonoidHom ζ ^ u := Units.ext (by simpa using hu.symm)
    apply Units.map_injective (f := iK.toMonoidHom) iK.injective
    rw [map_zpow, zpow_mul, zpow_natCast, ← h3]
    exact Units.ext (by simpa using h1.symm)
  · intro x
    rw [he, D.alt]
    simp
  · intro a x x'
    have hbar : RingOfIntegers.mapRingEquiv (HT.cmConj E) a = H.bar a := by
      ext
      rw [H.bar_eq]
      rfl
    rw [he, he, hbar, φ.map_smul, φ.map_smul, D.adj]
  · intro ψ₀
    choose s b hsb using hφ1
    have hsub : ∀ x x' c, φ x = φ x' + N • c → ψ₀ x = ψ₀ x' := by
      intro x x' c h
      have h0 : ψ₀ (x - x') = 0 := hwell ψ₀ _ c (by rw [map_sub, h]; abel)
      rw [map_sub] at h0
      exact sub_eq_zero.1 h0
    let ψ : D.La →+ ZMod N := AddMonoidHom.mk' (fun m => ψ₀ (s m)) fun m m' => by
      rw [← map_add]
      refine hsub _ _ (b m + b m' - b (m + m')) ?_
      have h1 := hsb (m + m')
      have h2 := hsb m
      have h3 := hsb m'
      rw [map_add]
      rw [smul_sub, smul_add]
      have h4 : φ (s (m + m')) = m + m' - N • b (m + m') := by rw [eq_sub_iff_add_eq]; exact h1.symm
      rw [h4]
      nth_rw 1 [h2]
      nth_rw 1 [h3]
      abel
    have hψφ : ∀ y, ψ (φ y) = ψ₀ y := fun y => hsub _ _ (-(b (φ y))) (by
      have h1 := hsb (φ y)
      rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact h1.symm)
    haveI : Module.Projective (𝓞 E) D.La := D.proj
    haveI : Module.Finite (𝓞 E) D.La := D.fin
    haveI : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
    haveI : Module.Flat ℤ D.La := Module.Flat.trans ℤ (𝓞 E) D.La
    haveI : Module.Free ℤ D.La := inferInstance
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (Int.castAddHom (ZMod N)).toIntLinearMap
      ((AddMonoidHom.mulLeft v).comp ψ).toIntLinearMap (fun z => by
        obtain ⟨w, hw⟩ := ZMod.intCast_surjective z
        exact ⟨w, hw⟩)
    obtain ⟨a, ha⟩ := D.unimod.2 h
    obtain ⟨x, hx⟩ : ∃ x, a = φ x + N • b a := ⟨s a, hsb a⟩
    refine ⟨s a, AddMonoidHom.ext fun y => ?_⟩
    have h1 : ((h (φ y) : ℤ) : ZMod N) = v * ψ₀ y := by
      have := LinearMap.congr_fun hh (φ y)
      simpa [hψφ] using this
    have h2 := hcastL (φ (s a)) (b a) (φ y)
    rw [← hsb a, ha, h1] at h2
    rw [he, ← h2, ← _root_.mul_assoc, hv, _root_.one_mul]
  · intro x hx
    have hd : ∀ c, (N : ℤ) ∣ D.EF (φ x) c := by
      intro c
      obtain ⟨y, hy, -⟩ := hcast (φ x) c
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hy]
      have h1 : e x y = 0 := by rw [hx]; rfl
      rw [he] at h1
      linear_combination v * h1 - ((D.EF (φ x) (φ y) : ℤ) : ZMod N) * hv
    obtain ⟨a', ha'⟩ := (WeilObj.ef_dvd E H D N).1 (φ x) hd
    exact hφ2 x a' ha'
end GlobalTheory.CompanionTheory.Ar.HF
