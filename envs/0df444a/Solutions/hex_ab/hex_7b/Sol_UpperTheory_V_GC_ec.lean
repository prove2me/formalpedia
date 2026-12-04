-- Prove2me | solution 1 for UpperTheory.V.GC.ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:12:52.654497+00:00
-- url     : https://prove2.me/submissions/c4457293-f462-4308-bbe4-226ab9360fb9

import Definitions.hex_ee.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_GLinkQuot
import Definitions.hex_c5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ConeCount
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientEq
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_H2GaloisQuotientSurjective
import Definitions.hex_7d.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_LocEuler
import Definitions.hex_97.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisCochains_ResH1SurjectiveOfIsomorphism
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_39.hex_4a.Thm_UpperTheory_V_B5_InPow_mem
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_8c.hex_a2.Thm_UpperTheory_V_GC_H2_galois_quotient_eq
import Theorems.hex_c7.hex_e7.Thm_UpperTheory_V_GC_H2_galois_quotient_surjective
import Theorems.hex_7f.hex_3b.Thm_UpperTheory_V_GC_coneCount
import Theorems.hex_78.hex_80.Thm_UpperTheory_V_GC_locEuler
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
private theorem cast_toZModPow_one (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (x : ℤ_[l]) :
    ZMod.castHom (dvd_pow_self l one_ne_zero) k (PadicInt.toZModPow 1 x) =
      ZMod.castHom (dvd_refl l) k (PadicInt.toZMod x) := by
  have hx : x - (PadicInt.zmodRepr x : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := PadicInt.sub_zmodRepr_mem x
  have h1 : PadicInt.toZMod (x - (PadicInt.zmodRepr x : ℤ_[l])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact hx
  have h2 : PadicInt.toZModPow 1 (x - (PadicInt.zmodRepr x : ℤ_[l])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]; exact hx
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]
  simp only [map_natCast]
private theorem sum_deg (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] {V : Type} [Fintype V]
    (pl : V → HeightOneSpectrum (𝓞 F)) (hi : Function.Injective pl) (hm : ∀ v, ((l : ℕ) : 𝓞 F) ∈ (pl v).asIdeal) :
    ∑ v, locDeg (pl v) ≤ finrank ℚ F := by
  classical
  have hl : l.Prime := Fact.out
  have hmax : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(l : ℤ)}) (𝓞 F)
  rw [RingOfIntegers.rank] at hsum
  have hover : ∀ v, (pl v).asIdeal ∈ (Ideal.span {(l : ℤ)}).primesOver (𝓞 F) := fun v => by
    refine ⟨(pl v).isPrime, ⟨hmax.eq_of_le (Ideal.comap_ne_top _ (pl v).isPrime.ne_top) ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hm v
  let e : V → (Ideal.span {(l : ℤ)}).primesOver (𝓞 F) := fun v => ⟨(pl v).asIdeal, hover v⟩
  have he : Function.Injective e := fun a b h => hi (HeightOneSpectrum.ext (congrArg Subtype.val h))
  rw [← hsum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)))
  rw [Finset.sum_map]
  rfl
section
variable {k G H M : Type} [CommRing k] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [AddCommGroup M] [Module k M] [TopologicalSpace M] [DiscreteTopology M]
private theorem resH1_surjective_of_isomorphism (τ : Representation k H M) (j : G →* H) (hj : Continuous j) (r : H →* G) (hr : Continuous r)
    (h1 : ∀ x, j (r x) = x) (h2 : ∀ x, r (j x) = x) : Function.Surjective (resH1 τ j hj) := by
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Submodule.Quotient.mk ⟨z.1 ∘ r, z.2.1.comp hr, fun g h => ?_⟩, ?_⟩
  · have := z.2.2 (r g) (r h)
    simp only [MonoidHom.comp_apply, h1] at this
    simp only [Function.comp_apply, map_mul, this]
  · refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => ?_))
    change z.1 (r (j g)) = z.1 g
    rw [h2]
private theorem ker_le {Γ W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup W] [Module k W] [TopologicalSpace W]
    [DiscreteTopology W] (ρ : Representation k Γ W) (τ : Representation k H M) (j : G →* H) (r : H →* G)
    (hr : Continuous r) (h1 : ∀ x, j (r x) = x) (a : G →* Γ) (ha : Continuous a) (b : H →* Γ) (hb : Continuous b)
    (hab : ∀ x, a x = b (j x)) (q : W →ₗ[k] M) (hq : Continuous q)
    (ea : ∀ s m, q (ρ (a s) m) = (τ.comp j) s (q m)) (eb : ∀ s m, q (ρ (b s) m) = τ s (q m)) :
    LinearMap.ker (compatiblePairH2 ρ (τ.comp j) a ha q hq ea) ≤ LinearMap.ker (compatiblePairH2 ρ τ b hb q hq eb) := by
  intro x hx
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc, hz⟩ := (separated_dvr_second_cohomology_mem _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  refine (Submodule.Quotient.mk_eq_zero _).2 ((separated_dvr_second_cohomology_mem _ _).2 ⟨c ∘ r, hc.comp hr, funext fun p => ?_⟩)
  have := congrFun hz (r p.1, r p.2)
  change τ (j (r p.1)) (c (r p.2)) - c (r p.1 * r p.2) + c (r p.1) = q (z.1 (a (r p.1), a (r p.2))) at this
  rw [hab, hab, h1, h1, ← map_mul] at this
  exact this
private theorem contAct [IsTopologicalGroup G] (ρ : Representation k G M) (h : IsOpen (ρ.ker : Set G)) :
    ContAction ρ := by
  refine continuous_prod_of_discrete_right.2 fun m => ?_
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (ρ.ker : Set G), h.preimage (by fun_prop), by simp, fun x hx => ?_⟩
  have hx' : ρ (g⁻¹ * x) = 1 := hx
  have : ρ x = ρ g := by rw [← mul_inv_cancel_left g x, map_mul, hx', mul_one]
  simp only [this]
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.Fr UpperTheory.V.GC
namespace UpperTheory.V.GC
theorem _root_.solution :
    Hypotheses₂ → ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] (Φ : Fr.Frame l k) (S : Finset (HeightOneSpectrum (𝓞 F))) (K : Subgroup (G F Ω)) (π : G F Ω →* Φ.Γ) (ι : ∀ v, Φ.Gv v →* G F Ω) (A : Φ.V → ValuationSubring Ω) (pl : Φ.V → HeightOneSpectrum (𝓞 F)) (e : Φ.Inf ≃ InfinitePlace F) (c : Φ.Inf → G F Ω), FLink l Φ S K π ι A pl e c → Φ.EC := by
  intro hP F Ω _ _ _ _ _ l _ k _ _ Φ S K π ι A pl e c hL E W _ _ _ _ _ _ ρ b hop hb hdual
  classical
  letI : TopologicalSpace W := ⊥
  haveI : DiscreteTopology W := ⟨rfl⟩
  letI : ∀ v, TopologicalSpace (W ⧸ b v) := fun _ => ⊥
  haveI : ∀ v, DiscreteTopology (W ⧸ b v) := fun _ => ⟨rfl⟩
  have hρ : ContAction ρ := contAct ρ hop
  have hpl : ∀ v, ((l : ℕ) : 𝓞 F) ∈ (pl v).asIdeal := fun v => (hL.loc.mem _).1 ⟨v, rfl⟩
  let u0 : Φ.V → S := fun v => ⟨pl v, hL.g.above _ (hpl v)⟩
  have hu0 : Function.Bijective u0 := ⟨fun x y h => hL.loc.inj (congrArg Subtype.val h), fun w => by
    obtain ⟨v, hv⟩ := (hL.loc.mem w.1).2 (hL.only w.1 w.2)
    exact ⟨v, Subtype.ext hv⟩⟩
  let u : S ≃ Φ.V := (Equiv.ofBijective u0 hu0).symm
  have hu : ∀ w : S, pl (u w) = w.1 := fun w => congrArg Subtype.val (u.symm_apply_apply w)
  have hA : ∀ w : S, IsPlaceOver (A (u w)) w.1 := fun w => hu w ▸ hL.loc.isOver (u w)
  have hc : ∀ w : InfinitePlace F, IsCCAt w (c (e.symm w)) := fun w => by
    simpa using hL.cc (e.symm w)
  have hcyc : ∀ g, Φ.om E (π g) = cycF F Ω l E g := fun g => by
    apply Units.ext
    have := cast_toZModPow_one l E (cycZ F Ω l g : ℤ_[l])
    simp only [Frame.om, cycF, cycMod, MonoidHom.comp_apply, hL.eps, Units.coe_map]
    exact this.symm
  have hD : Loc.H0dual (cycF F Ω l E) (ρ.comp π) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => hdual f fun g X => ?_
    obtain ⟨g, rfl⟩ := hL.g.onto g
    rw [hcyc]
    exact hf g X
  let j : ∀ v, Φ.Gv v →* Dec (F := F) (A v) := fun v =>
    (ι v).codRestrict _ fun s => by rw [← hL.loc.range]; exact ⟨s, rfl⟩
  have hjc : ∀ v, Continuous (j v) := fun v => (hL.loc.cont v).subtype_mk _
  have hjb : ∀ v, Function.Bijective (j v) := fun v =>
    ⟨fun x y h => hL.loc.ι_inj v (congrArg Subtype.val h), fun x => by
      have hx : x.1 ∈ (ι v).range := by rw [hL.loc.range]; exact x.2
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, Subtype.ext hs⟩⟩
  let r : ∀ v, Dec (F := F) (A v) →* Φ.Gv v := fun v => (MulEquiv.ofBijective (j v) (hjb v)).symm.toMonoidHom
  have hrc : ∀ v, Continuous (r v) := fun v =>
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (MulEquiv.ofBijective (j v) (hjb v)).toEquiv) (hjc v)
  have h1 : ∀ v x, j v (r v x) = x := fun v => (MulEquiv.ofBijective (j v) (hjb v)).apply_symm_apply
  have h2 : ∀ v x, r v (j v x) = x := fun v => (MulEquiv.ofBijective (j v) (hjb v)).symm_apply_apply
  let d : ∀ v, Dec (F := F) (A v) →* Φ.Γ := fun v => π.comp (Dec (F := F) (A v)).subtype
  have hdc : ∀ v, Continuous (d v) := fun v => hL.g.cont.comp continuous_subtype_val
  have hdj : ∀ v s, Φ.loc v s = d v (j v s) := hL.loc_eq
  have hlc : ∀ v, Continuous (Φ.loc v) := fun v => ((hdc v).comp (hjc v)).congr fun s => (hdj v s).symm
  let τ : ∀ v, Representation E (Dec (F := F) (A v)) (W ⧸ b v) := fun v =>
    Representation.quotient (ρ.comp (d v)) (b v) fun g X hX => by
      have := hb v (r v g) X hX
      rw [hdj, h1] at this
      exact this
  have hτq : ∀ v s m, (b v).mkQ (ρ (d v s) m) = τ v s ((b v).mkQ m) := fun _ _ _ => rfl
  have hσq : ∀ v s m, (b v).mkQ (ρ (Φ.loc v s) m) = ((τ v).comp (j v)) s ((b v).mkQ m) := fun v s m => by
    rw [hdj]; rfl
  have hτ : ∀ v, ContAction (τ v) := fun v => by
    refine continuous_prod_of_discrete_right.2 fun m => ?_
    obtain ⟨m, rfl⟩ := (b v).mkQ_surjective m
    exact (continuous_of_discreteTopology (f := (b v).mkQ)).comp (hρ.comp ((hdc v).prodMk continuous_const))
  have hE := fun v => locEuler hP.lf hP.lt hP.le F Ω l (pl v) (A v) (hL.loc.isOver v) E (W ⧸ b v) (τ v) (hτ v)
  have hon := fun v => resH1_surjective_of_isomorphism (τ v) (j v) (hjc v) (r v) (hrc v) (h1 v) (h2 v)
  obtain ⟨f1, f2, -⟩ := H2_galois_quotient_eq hP F Ω l hL.real S K Φ.Γ π hL.g E W ρ hρ _ hc _ hA
  have hO := H2_galois_quotient_surjective hP F Ω l hL.real S K Φ.Γ π hL.g E W ρ hρ _ hc _ hA hD (fun w => W ⧸ b (u w))
    (fun w => τ (u w)) (fun w => (b (u w)).mkQ) (fun w => hτq (u w)) fun w => (b (u w)).mkQ_surjective
  have hC := coneCount l Φ.Γ Φ.V Φ.Gv Φ.loc hlc E W ρ hρ (fun v => W ⧸ b v) (fun v => (τ v).comp (j v))
    (fun v => (b v).mkQ) hσq (fun v => (b v).mkQ_surjective) f1 f2
    fun v => haveI := (hE v).1; Module.Finite.of_surjective _ (hon v)
  have hbq : (fun v => LinearMap.ker (b v).mkQ) = b := funext fun v => Submodule.ker_mkQ _
  rw [hbq] at hC
  obtain ⟨-, g2, hC⟩ := hC
  refine ⟨g2, ?_⟩
  have hK := Submodule.finrank_mono (s := ⨅ v, LinearMap.ker (compatiblePairH2 ρ ((τ v).comp (j v)) (Φ.loc v) (hlc v) (b v).mkQ
      continuous_of_discreteTopology (hσq v)))
    (t := ⨅ w : S, LinearMap.ker (compatiblePairH2 ρ (τ (u w)) (π.comp (Dec (F := F) (A (u w))).subtype) (hdc (u w)) (b (u w)).mkQ
      continuous_of_discreteTopology (hτq (u w))))
    (le_iInf fun w => (iInf_le _ (u w)).trans
      (ker_le ρ _ (j _) (r _) (hrc _) (h1 _) _ _ _ _ (hdj _) _ _ _ _))
  have s2 : ∑ w : S, finrank E (H2 (τ (u w))) = ∑ v, finrank E (H2 (τ v)) :=
    u.sum_comp fun v => finrank E (H2 (τ v))
  have sR : ∑ w : InfinitePlace F, finrank E (LinearMap.ker (ρ (π (c (e.symm w))) - 1)) =
      ∑ w, finrank E (LinearMap.ker (ρ (Φ.cw w) - 1)) := by
    rw [e.symm.sum_comp fun w => finrank E (LinearMap.ker (ρ (π (c w)) - 1))]
    exact Finset.sum_congr rfl fun w _ => by rw [hL.cw]
  have hloc : ∀ v, finrank E (H1 ((τ v).comp (j v))) + Φ.dv v * finrank E (b v) ≤
      finrank E (H0 ((τ v).comp (j v))) + finrank E (H2 (τ v)) + locDeg (pl v) * finrank E W := fun v => by
    haveI := (hE v).1
    have a1 := LinearMap.finrank_le_finrank_of_surjective (hon v)
    have a2 := (hE v).2.2.1 (hpl v)
    have a3 : H0 ((τ v).comp (j v)) = H0 (τ v) := le_antisymm
      (fun m hm g => by have := hm (r v g); rwa [MonoidHom.comp_apply, h1] at this) fun m hm g => hm (j v g)
    rw [a3, hL.dv, ← (b v).finrank_quotient_add_finrank, mul_add]
    omega
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hloc v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hdeg := Nat.mul_le_mul_right (finrank E W) (sum_deg l F pl hL.loc.inj hpl)
  rw [s2, sR] at hO
  omega
end UpperTheory.V.GC
