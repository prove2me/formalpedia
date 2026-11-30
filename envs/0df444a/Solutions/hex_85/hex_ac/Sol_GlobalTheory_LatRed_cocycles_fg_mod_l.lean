-- Prove2me | solution 1 for GlobalTheory.LatRed.cocycles_fg_mod_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:26.899296+00:00
-- url     : https://prove2.me/submissions/10d4a19e-12ec-46f5-a0b2-e1cc70464c88

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2LocalStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_09.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCocyclesFinitelyGeneratedModPrime
import Theorems.hex_26.hex_e9.Thm_GlobalTheory_LatRed_mk_surjective
import Theorems.hex_a0.hex_0c.Thm_GlobalTheory_LatRed_mk_eq_zero_iff
import Theorems.hex_01.hex_6b.Thm_GlobalTheory_LatRed_act_mk
import Theorems.hex_28.hex_1e.Thm_GlobalTheory_LatRed_isOpen_smul
import Theorems.hex_da.hex_05.Thm_GlobalTheory_LatRed_isLocallyConstant_mk
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_LatRed_lift_of_mod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_dc.Thm_GlobalTheory_Cyc_isOpen_of_fg_of_span_eq_top
import Theorems.hex_e7.hex_24.Thm_GlobalTheory_T_coefficient_ring_integers_compact_adic_properties
import Theorems.hex_09.hex_7d.Thm_GlobalTheory_T_finite_H1_H2_local
import Theorems.hex_90.hex_91.Thm_GlobalTheory_fixingSubgroupEquiv_bicontinuous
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
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.LatRed
namespace GlobalTheory.LatRed
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O → ∀ (A : GRep ↥(GK K) ℚ_[l] LL O) (LA : Lattice (O := O) A.ρ), ∃ s : Finset ↥(latticeCocycles LA), ∀ c : ↥(latticeCocycles LA), ∃ (a : ↥(latticeCocycles LA) → O) (c' : ↥(latticeCocycles LA)), ((c : ↥(GK K) → A.V) - ∑ i ∈ s, a i • (i : ↥(GK K) → A.V) - ((l : ℕ) : O) • (c' : ↥(GK K) → A.V)) ∈ latticeCoboundaries LA := by
  intro hT l _ K LL _ _ _ O _ _ hO A LA
  classical
  haveI : IsTopologicalRing LL := hO.2.2.2.1
  haveI hK : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  set ϖ : O := ((l : ℕ) : O) with hϖdef
  have hϖ : algebraMap O LL ϖ ≠ 0 := by
    rw [hϖdef, map_natCast, ← map_natCast (algebraMap ℚ_[l] LL) l]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hTo : IsOpen (LA.T : Set A.V) :=
    GlobalTheory.Cyc.isOpen_of_fg_of_span_eq_top hO.2.2.2.2 LA.T LA.fg LA.span
  have hS := isOpen_smul (LL := LL) (ϖ := ϖ) hTo hϖ
  have hl1 : ∀ m : Red LA.T ϖ, (l ^ 1) • m = 0 := by
    intro m
    obtain ⟨t, rfl⟩ := mk_surjective m
    rw [pow_one, ← map_nsmul, mk_eq_zero_iff]
    exact ⟨t, by rw [hϖdef, Nat.cast_smul_eq_nsmul]⟩
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : Module (ZMod (l ^ 1)) (Red LA.T ϖ) := AddCommGroup.zmodModule hl1
  haveI hfin : Finite (Red LA.T ϖ) := by
    haveI : Module.Finite O ↥LA.T := Module.Finite.iff_fg.2 LA.fg
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O ↥LA.T
    haveI : Finite (O ⧸ Ideal.span {ϖ}) := by
      have := (GlobalTheory.T.coefficient_ring_integers_compact_adic_properties l LL O hO).2.2.1 1
      simpa [pow_one] using this
    have hqs : Function.Surjective (Ideal.Quotient.mk (Ideal.span {ϖ})) :=
      Ideal.Quotient.mk_surjective
    refine Finite.of_surjective
      (fun v : Fin n → O ⧸ Ideal.span {ϖ} => mk LA.T ϖ (f (fun k => Function.surjInv hqs (v k)))) ?_
    intro m
    obtain ⟨t, rfl⟩ := mk_surjective m
    obtain ⟨c, rfl⟩ := hf t
    refine ⟨fun k => Ideal.Quotient.mk (Ideal.span {ϖ}) (c k), ?_⟩
    show mk LA.T ϖ (f _) = mk LA.T ϖ (f c)
    rw [← sub_eq_zero, ← map_sub (mk LA.T ϖ), ← map_sub f, mk_eq_zero_iff]
    have he : ∀ k, ∃ e, Function.surjInv hqs (Ideal.Quotient.mk (Ideal.span {ϖ}) (c k)) - c k = ϖ * e := by
      intro k
      have h0 : Ideal.Quotient.mk (Ideal.span {ϖ})
          (Function.surjInv hqs (Ideal.Quotient.mk (Ideal.span {ϖ}) (c k)) - c k) = 0 := by
        rw [map_sub, Function.surjInv_eq hqs, sub_self]
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
      exact ⟨e, by rw [← he, mul_comm]⟩
    choose e he using he
    refine ⟨f e, ?_⟩
    rw [← map_smul]
    congr 1
    funext k
    simp [he]
  let Φ : ↥(GK K) ≃* Formalism.GaloisCohomology.GK l K.1 := IntermediateField.fixingSubgroupEquiv K.1
  have hΦ : Continuous Φ ∧ Continuous Φ.symm :=
    GlobalTheory.fixingSubgroupEquiv_bicontinuous ℚ_[l] (Om l) K.1
  let ρT : ↥(GK K) → A.V →ₗ[O] A.V := fun g => (A.ρ g).restrictScalars O
  have hρT : ∀ g, ∀ x ∈ LA.T, ρT g x ∈ LA.T := LA.stable
  let a : Formalism.GaloisCohomology.GK l K.1 → Red LA.T ϖ →+ Red LA.T ϖ :=
    fun g' => (act ϖ (ρT (Φ.symm g')) (hρT _)).toAddMonoidHom
  have ha1 : ∀ m, a 1 m = m := by
    intro m
    obtain ⟨t, rfl⟩ := mk_surjective m
    change act ϖ (ρT (Φ.symm 1)) (hρT _) (mk LA.T ϖ t) = mk LA.T ϖ t
    rw [act_mk]
    congr 1
    apply Subtype.ext
    simp [ρT]
  have hamul : ∀ g h m, a (g * h) m = a g (a h m) := by
    intro g h m
    obtain ⟨t, rfl⟩ := mk_surjective m
    change act ϖ (ρT (Φ.symm (g * h))) (hρT _) (mk LA.T ϖ t) =
      act ϖ (ρT (Φ.symm g)) (hρT _) (act ϖ (ρT (Φ.symm h)) (hρT _) (mk LA.T ϖ t))
    rw [act_mk, act_mk, act_mk]
    congr 1
    apply Subtype.ext
    simp [ρT, map_mul]
  let ρb : Representation (ZMod (l ^ 1)) (Formalism.GaloisCohomology.GK l K.1) (Red LA.T ϖ) :=
    ofAction (l ^ 1) a ha1 hamul
  have hρb : ReciprocityTheory.Gal.ContAction ρb := by
    refine continuous_prod_of_discrete_right.2 fun m => ?_
    obtain ⟨t, rfl⟩ := mk_surjective m
    exact (isLocallyConstant_mk hS (fun g => A.ρ g t) (A.cont _)
      (fun g => hρT g t t.2)).continuous.comp hΦ.2
  have hH1 : Finite (ReciprocityTheory.Gal.H1 ρb) :=
    (GlobalTheory.T.finite_H1_H2_local hT l K.1 K.2 1 (Red LA.T ϖ) ρb one_pos hρb).1
  have hcT : ∀ (c : ↥(latticeCocycles LA)) (g : ↥(GK K)), (c : ↥(GK K) → A.V) g ∈ LA.T :=
    fun c g => Submodule.mem_pi.1 (Submodule.mem_inf.1 c.2).2 g (Set.mem_univ g)
  let ev : ↥(latticeCocycles LA) → ↥(GK K) → ↥LA.T := fun c g => ⟨(c : ↥(GK K) → A.V) g, hcT c g⟩
  have hred : ∀ c : ↥(latticeCocycles LA), (fun g' => mk LA.T ϖ (ev c (Φ.symm g'))) ∈ ReciprocityTheory.Gal.Z1 ρb := by
    intro c
    have hcZ : (c : ↥(GK K) → A.V) ∈ continuousCocycles A.ρ := (Submodule.mem_inf.1 c.2).1
    refine ⟨(isLocallyConstant_mk hS _ hcZ.1 (hcT c)).continuous.comp hΦ.2, fun g h => ?_⟩
    change mk LA.T ϖ (ev c (Φ.symm (g * h))) = mk LA.T ϖ (ev c (Φ.symm g)) +
      act ϖ (ρT (Φ.symm g)) (hρT _) (mk LA.T ϖ (ev c (Φ.symm h)))
    rw [act_mk, ← map_add]
    congr 1
    apply Subtype.ext
    simp [ev, ρT, map_mul, hcZ.2]
  let F : ↥(latticeCocycles LA) → ReciprocityTheory.Gal.H1 ρb := fun c => Submodule.Quotient.mk ⟨_, hred c⟩
  haveI : Nonempty ↥(latticeCocycles LA) := ⟨0⟩
  have hfr : (Set.range F).Finite := Set.toFinite _
  refine ⟨hfr.toFinset.image (Function.invFun F), fun c => ?_⟩
  set i := Function.invFun F (F c) with hi
  have hFi : F i = F c := Function.invFun_eq ⟨c, rfl⟩
  have hmem : i ∈ hfr.toFinset.image (Function.invFun F) :=
    Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨c, rfl⟩)
  have hB := (Submodule.Quotient.eq _).1 hFi.symm
  have hB' : (((⟨_, hred c⟩ : ReciprocityTheory.Gal.Z1 ρb) - ⟨_, hred i⟩ : ReciprocityTheory.Gal.Z1 ρb) :
      Formalism.GaloisCohomology.GK l K.1 → Red LA.T ϖ) ∈ ReciprocityTheory.Gal.B1 ρb := hB
  obtain ⟨m, hm⟩ := (ReciprocityTheory.Gal.mem_coboundaries1 ρb _).1 hB'
  obtain ⟨t, rfl⟩ := mk_surjective m
  have hd : ∀ g, ∃ u : ↥LA.T, ϖ • (u : A.V) =
      ((c - i : ↥(latticeCocycles LA)) : ↥(GK K) → A.V) g - (A.ρ g t - t) := by
    intro g
    have h1 := hm (Φ g)
    change mk LA.T ϖ (ev c (Φ.symm (Φ g))) - mk LA.T ϖ (ev i (Φ.symm (Φ g))) =
      act ϖ (ρT (Φ.symm (Φ g))) (hρT _) (mk LA.T ϖ t) - mk LA.T ϖ t at h1
    rw [MulEquiv.symm_apply_apply, act_mk, ← map_sub (mk LA.T ϖ), ← map_sub (mk LA.T ϖ),
      ← sub_eq_zero, ← map_sub (mk LA.T ϖ), mk_eq_zero_iff] at h1
    obtain ⟨u, hu⟩ := h1
    refine ⟨u, ?_⟩
    have := congrArg Subtype.val hu
    simpa [ev, ρT] using this
  obtain ⟨c', hc'⟩ := lift_of_mod LA A.cont ϖ hϖ (c - i) t t.2 hd
  refine ⟨fun j => if j = i then 1 else 0, c', ?_⟩
  have hsum : ∑ j ∈ hfr.toFinset.image (Function.invFun F),
      (if j = i then (1 : O) else 0) • (j : ↥(GK K) → A.V) = (i : ↥(GK K) → A.V) := by
    rw [Finset.sum_eq_single_of_mem i hmem (fun j _ hj => by rw [if_neg hj, zero_smul]), if_pos rfl,
      one_smul]
  rw [hsum]
  simpa using hc'
end GlobalTheory.LatRed
