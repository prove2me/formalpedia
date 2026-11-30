-- Prove2me | solution 1 for GlobalTheory.TateTop.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:47:36.719243+00:00
-- url     : https://prove2.me/submissions/0e22637d-6cfb-4170-a061-5b3f9b1fa950

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_TateTop_exists_dual_ne_zero
import Theorems.hex_28.hex_24.Thm_GlobalTheory_TateTop_eval_bijective
import Theorems.hex_20.hex_0b.Thm_GlobalTheory_TateTop_smul_eq_val
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_Cyc_TwistLift_continuous_toZModPow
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
open ReciprocityTheory.Gal
namespace GlobalTheory.TateTop
theorem _root_.solution (hχ : Continuous fun g => (χ g : ℤ_[l]))
    (h1 : Nonempty (H2 ((charRep (redChar χ r)).comp (MonoidHom.id G)) ≃ₗ[ZMod (l ^ r)] ZMod (l ^ r)))
    (h2 : ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ r)) M] [Finite M] [TopologicalSpace M]
      [DiscreteTopology M] (rho : Representation (ZMod (l ^ r)) G M), ContAction rho →
      Function.Bijective (cup20 (redChar χ r) rho (MonoidHom.id G))) :
    ∃ c, Gen χ r c := by
  have : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨e⟩ := h1
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (e.symm 1)
  refine ⟨fun p => (((c.1 p).val : ℕ) : ℤ_[l]), fun M _ _ _ hM => ?_⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod (l ^ r)) M) := ⟨AddCommGroup.zmodModule fun m => by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow, hM]⟩
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hs : ∀ (a : ℤ_[l]) (m : M), a • m = PadicInt.toZModPow r a • m := fun a m => by
    rw [smul_eq_val hM, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ r)), ZMod.natCast_zmod_val]
  let rho : Representation (ZMod (l ^ r)) G M := scalRep (redChar χ r) M
  have hrho : ∀ (g : G) (m : M), (χ g : ℤ_[l]) • m = rho g m := fun g m => hs _ _
  have hcont : ContAction rho :=
    (continuous_of_discreteTopology (f := fun q : ZMod (l ^ r) × M => q.1 • q.2)).comp
      ((((continuous_toZModPow r).comp hχ).comp continuous_fst).prodMk continuous_snd)
  have hbij := h2 M rho hcont
  have hZ : ∀ z : G × G → M, IsCoc χ z ↔ z ∈ Z2 (rho.comp (MonoidHom.id G)) := fun z => by
    simp only [IsCoc, IsLocallyConstant.iff_continuous, hrho]
    rfl
  have hd : ∀ (b : G → M) p, cob χ b p = d1 (rho.comp (MonoidHom.id G)) b p := fun b p => by
    rw [cob, hrho]
    rfl
  have hT : ∀ x : M, (fun p => c.1 p • x) ∈ Z2 (rho.comp (MonoidHom.id G)) := fun x => by
    refine ⟨(continuous_of_discreteTopology (f := fun a : ZMod (l ^ r) => a • x)).comp c.2.1,
      fun g k m => ?_⟩
    have h3 := congrArg (fun a : ZMod (l ^ r) => a • x) (c.2.2 g k m)
    simp only [sub_smul, add_smul, zero_smul] at h3
    rw [← h3]
    congr 3
    exact (mul_smul _ _ _).symm
  have hcup : ∀ (x : M) (φ : H0 ((twDual (redChar χ r) rho).comp (MonoidHom.id G))),
      e (cup20 (redChar χ r) rho (MonoidHom.id G) (Submodule.Quotient.mk ⟨_, hT x⟩) φ) = φ.1 x :=
    fun x φ => by
      have h3 : cup20 (redChar χ r) rho (MonoidHom.id G) (Submodule.Quotient.mk ⟨_, hT x⟩) φ =
          Submodule.Quotient.mk (φ.1 x • c) := by
        refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => ?_))
        change φ.1 (c.1 p • x) = φ.1 x * c.1 p
        rw [mul_comm]
        exact LinearMap.map_smul (show M →ₗ[ZMod (l ^ r)] ZMod (l ^ r) from φ.1) _ _
      rw [h3, Submodule.Quotient.mk_smul, hc, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
        mul_one]
  let inv : Module.Dual (ZMod (l ^ r)) M →ₗ[ZMod (l ^ r)]
      H0 ((twDual (redChar χ r) rho).comp (MonoidHom.id G)) :=
    { toFun := fun φ => ⟨TDual.mk φ, fun g => TDual.ext fun m => by
        change (redChar χ r g : ZMod (l ^ r)) * φ ((redChar χ r g⁻¹ : ZMod (l ^ r)) • m) = φ m
        rw [map_smul, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, one_mul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  simp only [hZ, hd, hs (_ : ℕ), map_natCast, ZMod.natCast_zmod_val, IsLocallyConstant.iff_continuous]
  refine ⟨hT, fun z hz => ?_, fun x b hb hx => ?_⟩
  · obtain ⟨x, hx⟩ := (eval_bijective (n := l ^ r) (M := M)).2 (e.toLinearMap ∘ₗ
      (cup20 (redChar χ r) rho (MonoidHom.id G) (Submodule.Quotient.mk ⟨z, hz⟩)) ∘ₗ inv)
    have h3 : (Submodule.Quotient.mk ⟨z, hz⟩ : H2 (rho.comp (MonoidHom.id G))) =
        Submodule.Quotient.mk ⟨_, hT x⟩ := by
      apply hbij.1
      ext φ
      apply e.injective
      rw [hcup]
      exact (DFunLike.congr_fun hx φ.1).symm
    obtain ⟨b, hb, hbz⟩ := (Submodule.Quotient.eq _).1 h3
    exact ⟨x, b, hb, fun p => eq_add_of_sub_eq' (congrFun hbz p).symm⟩
  · have h3 : (Submodule.Quotient.mk ⟨_, hT x⟩ : H2 (rho.comp (MonoidHom.id G))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hb, funext fun p => (hx p).symm⟩
    by_contra hx0
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (n := l ^ r) hx0
    have h4 := hcup x (inv φ)
    rw [h3, map_zero, LinearMap.zero_apply, map_zero] at h4
    exact hφ h4.symm
end GlobalTheory.TateTop
