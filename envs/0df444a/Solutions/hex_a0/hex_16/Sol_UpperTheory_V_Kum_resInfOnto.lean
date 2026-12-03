-- Prove2me | solution 1 for UpperTheory.V.Kum.resInfOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T20:13:50.328165+00:00
-- url     : https://prove2.me/submissions/ebba3da9-d501-45cb-8a81-a4d1260e14fc

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_83.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExtCocycle
import Definitions.hex_86.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CobOfGen
import Definitions.hex_cb.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ExistsGen
import Definitions.hex_84.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfMem
import Definitions.hex_86.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_PlaceDict
import Definitions.hex_f7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_QzBasic
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
import Definitions.hex_53.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ResInfOnto
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_43.Thm_GlobalTheory_CycDec_exists_mem_Dec_cycZ_zpow_ne_one
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_30.hex_32.Thm_GlobalTheory_CycInertial_val_eq_one
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec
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
import Theorems.hex_29.hex_05.Thm_UpperTheory_Reformulated_B_CoboundaryOfGenerator_cobOfGen
import Theorems.hex_4c.hex_15.Thm_UpperTheory_V_Kum_cobOfGen
import Theorems.hex_be.hex_3b.Thm_UpperTheory_V_Kum_existsGen
import Theorems.hex_b5.hex_23.Thm_UpperTheory_V_Kum_extCocycle
import Theorems.hex_87.hex_bb.Thm_UpperTheory_V_Kum_placeDict
import Theorems.hex_56.hex_5e.Thm_UpperTheory_V_Kum_qzBasic
import Theorems.hex_7e.hex_c5.Thm_UpperTheory_V_Kum_resInfMem
import Theorems.hex_7a.hex_19.Thm_UpperTheory_V_Kum_resInf_mk
import Theorems.hex_7e.hex_ae.Thm_UpperTheory_V_LDataCardLeFinrank_contAction_qzG
import Theorems.hex_3b.hex_e8.Thm_UpperTheory_V_LDataCardLeFinrank_contTw
import Theorems.hex_17.hex_e6.Thm_UpperTheory_V_LDataCardLeFinrank_isOpen_decImage
import Theorems.hex_d0.hex_30.Thm_UpperTheory_V_LDataCardLeFinrank_mk_mem_ShaAbs
import Theorems.hex_b0.hex_64.Thm_UpperTheory_V_LDataCardLeFinrank_qzG_apply
import Theorems.hex_9a.hex_67.Thm_UpperTheory_V_LDataCardLeFinrank_qzTw_comp_toGS
import Theorems.hex_78.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaInfl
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
private theorem UpperTheory.V.Kum.decCob {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] {e : ℤ} (he : e ≠ 0) (hP : Procyc F Ω l) {v : HeightOneSpectrum (𝓞 F)}
    {A : ValuationSubring Ω} (hv : v ∈ Above F l) (hA : IsPlaceOver A v) {z : G F Ω → QZ l}
    (hz : z ∈ Z1 (qzG F Ω l e)) (h0 : ∀ g ∈ Dec (F := F) A, cycZ F Ω l g = 1 → z g = 0) :
    ∃ m, ∀ g ∈ Dec (F := F) A, z g = qzG F Ω l e g m - m := by
  haveI : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.mp (isClosed_Dec A).isCompact
  let χ : Dec (F := F) A →* ℤ_[l]ˣ := (cycZ F Ω l).comp (Dec (F := F) A).subtype
  let ρ : Representation ℤ_[l] (Dec (F := F) A) (QZ l) := (qzG F Ω l e).comp (Dec (F := F) A).subtype
  have hV : IsClosed (decImage F l A : Set ℤ_[l]ˣ) := Subgroup.isClosed_of_isOpen _ (isOpen_decImage hv hA)
  have hVp : l ≠ 2 ∨ decImage F l A ≤ KStar.TotallyRealRoots.princ l 2 := by
    rcases hP with h | h
    · exact Or.inl h
    · right
      rintro _ ⟨g, -, rfl⟩
      have h1 := h g
      simp only [cycR, MonoidHom.comp_apply, Units.ext_iff, Units.coe_map, Units.val_one] at h1
      rw [KStar.TotallyRealRoots.mem_princ]
      have h2 : PadicInt.toZModPow 2 ((cycZ F Ω l g : ℤ_[l]) - 1) = 0 := by
        rw [map_sub, map_one]
        simpa using sub_eq_zero.mpr h1
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
      exact_mod_cast h2
  obtain ⟨γ', hγ'V, hgen'⟩ := existsGen l (decImage F l A) hV hVp
  obtain ⟨γ, hγ, hγχ⟩ := Subgroup.mem_map.mp hγ'V
  have hq : Continuous fun p : G F Ω × QZ l => qzG F Ω l e p.1 p.2 := contAction_qzG e
  have hpm : Continuous fun p : Dec (F := F) A × QZ l => ((p.1 : G F Ω), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hρc0 := hq.comp hpm
  have hρc : ReciprocityTheory.Gal.ContAction ρ := by
    unfold ReciprocityTheory.Gal.ContAction
    refine hρc0.congr fun p => ?_
    simp only [ρ, Function.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
  have hχc0 := (continuous_cycZ F Ω l).comp (continuous_subtype_val (p := fun g : G F Ω => g ∈ Dec (F := F) A))
  have hχc : Continuous χ := by
    refine hχc0.congr fun g => ?_
    simp only [χ, Function.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
  have htriv : ∀ g, χ g = 1 → ∀ m, ρ g m = m := by
    intro g hg m
    simp only [χ, MonoidHom.comp_apply, Subgroup.coe_subtype] at hg
    simp only [ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, qzG_apply, hg, one_zpow, Units.val_one, one_smul]
  have hgen : ∀ g, χ g ∈ (Subgroup.zpowers (χ ⟨γ, hγ⟩)).topologicalClosure := by
    intro g
    have h1 : χ ⟨γ, hγ⟩ = γ' := by
      simp only [χ, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact hγχ
    rw [h1]
    apply hgen'
    simp only [χ, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact Subgroup.mem_map_of_mem _ g.2
  have hne : (cycZ F Ω l γ) ^ (-e) ≠ 1 := by
    intro h1
    obtain ⟨g, hg, hg1⟩ := GlobalTheory.CycDec.exists_mem_Dec_cycZ_zpow_ne_one F Ω l v A hv hA (-e) (neg_ne_zero.mpr he)
    let K : Subgroup ℤ_[l]ˣ := (zpowGroupHom (-e) : ℤ_[l]ˣ →* ℤ_[l]ˣ).ker
    have hK : IsClosed (K : Set ℤ_[l]ˣ) := by
      have : (K : Set ℤ_[l]ˣ) = {x : ℤ_[l]ˣ | x ^ (-e) = 1} := by
        ext x
        simp [K]
      rw [this]
      exact isClosed_eq (continuous_zpow (-e)) continuous_const
    have hzK : Subgroup.zpowers γ' ≤ K := by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker, zpowGroupHom_apply, ← hγχ]
      exact h1
    have hmem := Subgroup.topologicalClosure_minimal _ hzK hK (hgen' (Subgroup.mem_map_of_mem _ hg))
    rw [MonoidHom.mem_ker, zpowGroupHom_apply] at hmem
    exact hg1 hmem
  have hsurj : Function.Surjective fun m => ρ ⟨γ, hγ⟩ m - m := by
    intro y
    have hu : ((cycZ F Ω l γ ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1 ≠ 0 := by
      intro h0'
      exact hne (Units.val_eq_one.mp (sub_eq_zero.mp h0'))
    obtain ⟨x, hx⟩ := (qzBasic l).1 _ hu y
    refine ⟨x, ?_⟩
    simp only [ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, qzG_apply]
    rw [← hx]
    simp only [sub_smul, one_smul]
  have hzr : (fun g : Dec (F := F) A => z g) ∈ Z1 ρ := by
    refine ⟨hz.1.comp continuous_subtype_val, fun a b => ?_⟩
    have := hz.2 a b
    simp only [ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_mul]
    exact this
  have hB := cobOfGen l (Dec (F := F) A) χ ℤ_[l] (QZ l) ρ ⟨γ, hγ⟩ hχc hρc htriv hgen hsurj _ hzr
    (fun g hg => h0 g g.2 (by simpa [χ] using hg))
  obtain ⟨m, hm⟩ := (mem_coboundaries1 ρ _).mp hB
  refine ⟨m, fun g hg => ?_⟩
  have := hm ⟨g, hg⟩
  simpa [ρ] using this
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (D : LData F Ω l) (e : ℤ), e ≠ 0 → Procyc F Ω l → (Sha D e).map (resInf D e) = EqHom l (Uinf F Ω l) (qzG F Ω l e) := by
  intro F Ω _ _ _ _ _ l _ D e he hP
  apply le_antisymm (resInfMem F Ω l D e)
  intro φ hφ
  have hX := (Submodule.mem_inf.mp hφ).1
  have hC := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hφ).2
  have hlc : IsLocallyConstant φ := hX.1
  have hadd : ∀ a b, φ (a * b) = φ a + φ b := hX.2.1
  have hIne : ∀ (A : ValuationSubring Ω) (u : Uinf F Ω l), (u : G F Ω) ∈ Ine A → φ u = 0 := hX.2.2.1
  have hDec : ∀ (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 →
      ∀ u : Uinf F Ω l, (u : G F Ω) ∈ Dec A → φ u = 0 := hX.2.2.2
  have hmemU : ∀ g : G F Ω, cycZ F Ω l g = 1 → g ∈ Uinf F Ω l := by
    intro g hg
    simp only [Uinf, cycU, Subgroup.mem_inf, MonoidHom.mem_ker]
    exact ⟨Subgroup.mem_top g, hg⟩
  have htriv : ∀ u ∈ Uinf F Ω l, ∀ m, qzG F Ω l e u m = m := by
    intro u hu m
    simp only [Uinf, cycU, Subgroup.mem_inf, MonoidHom.mem_ker] at hu
    rw [qzG_apply, hu.2, one_zpow, Units.val_one, one_smul]
  obtain ⟨z, hz, hzφ⟩ := extCocycle F Ω l ℤ_[l] (QZ l) (qzG F Ω l e) φ hP (contAction_qzG e) htriv
    (qzBasic l).2.1 hlc hadd hC
  have hρ' : ∀ g m, ((qzTw D e).comp (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))))) g m = qzG F Ω l e g m := by
    intro g m
    rw [qzTw_comp_toGS]
  have hz' : z ∈ Z1 ((qzTw D e).comp (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))))) := by
    rw [qzTw_comp_toGS]
    exact hz
  have hsha := shaInfl F Ω D.S D.A D.hA ℤ_[l] (QZ l) (qzTw D e) (contTw F Ω l D e).1
  have hmk : (Submodule.Quotient.mk ⟨z, hz'⟩ : H1 ((qzTw D e).comp (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))))) ∈
      ShaAbs ((qzTw D e).comp (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))))) (D.S : Set (HeightOneSpectrum (𝓞 F))) := by
    rw [mk_mem_ShaAbs]
    refine ⟨fun v hv A hA => ?_, fun v hv A hA => ⟨0, fun g hg => ?_⟩⟩
    · rw [D.hS] at hv
      have hAl : A.valuation (l : Ω) < 1 := ((placeDict F Ω).2.2.2 A v l hA).mpr hv
      obtain ⟨m, hm⟩ := decCob he hP hv hA hz (fun g hg hg1 => by
        rw [show z g = φ ⟨g, hmemU g hg1⟩ from hzφ ⟨g, hmemU g hg1⟩]
        exact hDec A hAl ⟨g, hmemU g hg1⟩ hg)
      refine ⟨m, fun g hg => ?_⟩
      rw [hρ']
      exact hm g hg
    · have hgN : g ∈ NS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))) :=
        Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
          (Set.mem_biUnion (x := v) hv (Set.mem_biUnion (x := A) hA hg)))
      have hg1 : cycZ F Ω l g = 1 := by
        rw [← DFunLike.congr_fun D.hchi g, MonoidHom.comp_apply]
        have : toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F))) g = 1 := (QuotientGroup.eq_one_iff g).mpr hgN
        rw [this, map_one]
      simp only [map_zero, sub_zero]
      show z g = 0
      rw [show z g = φ ⟨g, hmemU g hg1⟩ from hzφ ⟨g, hmemU g hg1⟩]
      exact hIne A ⟨g, hmemU g hg1⟩ hg
  rw [← hsha] at hmk
  obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.mp hmk
  refine Submodule.mem_map.mpr ⟨y, hy, ?_⟩
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change Submodule.Quotient.mk (restrictCocycles1 (qzTw D e) (toGS Ω (D.S : Set (HeightOneSpectrum (𝓞 F)))) _ w) =
    Submodule.Quotient.mk ⟨z, hz'⟩ at hyz
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, mem_coboundaries1] at hyz
  obtain ⟨m, hm⟩ := hyz
  funext u
  have h1 := hm u
  rw [hρ', htriv u u.2, sub_self, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at h1
  rw [resInf_mk, ← hzφ u]
  exact h1
end UpperTheory.V.Kum
