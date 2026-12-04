-- Prove2me | solution 1 for GlobalTheory.HWL.EtMod.exists_et
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:30.684823+00:00
-- url     : https://prove2.me/submissions/4242fddc-c31c-4ee8-b420-774ca6f1982e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWachStatement
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResEqOneIff
import Theorems.hex_78.hex_9b.Thm_GlobalTheory_HWL_EtMod_jB_apply
import Theorems.hex_46.hex_21.Thm_GlobalTheory_HWL_EtMod_jB_smul
import Theorems.hex_00.hex_32.Thm_GlobalTheory_HWL_EtMod_jB_inj
import Theorems.hex_98.hex_9e.Thm_GlobalTheory_HWL_EtMod_jB_span
import Theorems.hex_73.hex_5c.Thm_GlobalTheory_HWL_EtMod_exists_lift
import Theorems.hex_2f.hex_4c.Thm_GlobalTheory_HWL_EtMod_repr_semi
import Theorems.hex_a1.hex_3c.Thm_GlobalTheory_HWL_EtMod_isUnit_of_span
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_HWL_EtMod_act_smul
import Theorems.hex_54.hex_72.Thm_GlobalTheory_HWL_EtMod_phi_smul
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_HWL_EtMod_act_mul
import Theorems.hex_f7.hex_44.Thm_GlobalTheory_HWL_EtMod_phi_act
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_HWL_EtMod_oneT_smul
import Theorems.hex_36.hex_79.Thm_GlobalTheory_HWL_EtMod_oneT_phi
import Theorems.hex_3a.hex_3f.Thm_GlobalTheory_HWL_EtMod_oneT_act
import Theorems.hex_a7.hex_ac.Thm_GlobalTheory_HWL_EtMod_oneT_id
import Theorems.hex_5d.hex_5a.Thm_GlobalTheory_HWL_EtMod_oneT_comp
import Theorems.hex_0a.hex_a9.Thm_GlobalTheory_HWL_EtMod_oneT_add
import Theorems.hex_32.hex_34.Thm_GlobalTheory_HWL_EtMod_oneT_latSmul
import Theorems.hex_1f.hex_5f.Thm_GlobalTheory_HWL_EtMod_span_phi
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.EtMod
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {RW : Type} [CommRing RW] [Algebra O RW]
variable {Γ : WGam PD LL O v n s} {R : WSer Γ} {RA : Type} [CommRing RA] [Algebra O RA]
  {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace GlobalTheory.HWL.EtMod
theorem _root_.solution (I : WIo R RA RW inclR φR gR πA)
    (hmul : ∀ g h x, gR (g * h) x = gR g (gR h x)) (hφ : ∀ g x, φR (gR g x) = gR g (φR x))
    (hinj : Function.Injective I.ioE) (hunit : ∀ x, IsUnit (I.ioE x) → IsUnit x)
    (hrat : ∀ (p q : ℕ) (A : Matrix (Fin p) (Fin p) R.EE) (A' : Matrix (Fin q) (Fin q) R.EE)
      (U : Matrix (Fin p) (Fin q) RW), IsUnit A → IsUnit A' →
      (∀ i j g, Γ.resΓ g = 1 → gR g (U i j) = U i j) →
      A.map I.ioE * U.map φR = U * A'.map I.ioE → ∀ i j, U i j ∈ Set.range I.ioE)
    (e : ∀ T : LocLat G Qp LL O, Module.Basis (Fin (Module.finrank O ↥T.L.T)) RW (TW RW T))
    (hfix : ∀ T g, Γ.resΓ g = 1 → ∀ i, TWact (gR g) T g (e T i) = e T i)
    (het : ∀ T i j, (e T).repr (TWmap φR T (e T j)) i ∈ Set.range I.ioE) : Nonempty (WEt I) := by
  classical
  choose A hA using het
  have hAu : ∀ T, IsUnit (Matrix.of (A T)) := fun T => by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply hunit
    have h := isUnit_of_span (e T) _ (span_phi φR T (e T))
    rw [AlgHom.map_det]
    convert h using 2
    ext i j
    exact hA T i j
  have key : ∀ (T : LocLat G Qp LL O) (q : ℕ) (x : Fin q → TW RW T) (Bm : Matrix (Fin q) (Fin q) R.EE),
      IsUnit Bm → (∀ g, Γ.resΓ g = 1 → ∀ j, TWact (gR g) T g (x j) = x j) →
      (∀ j, TWmap φR T (x j) = ∑ k, I.ioE (Bm k j) • x k) →
      ∀ j i, (e T).repr (x j) i ∈ Set.range I.ioE := by
    intro T q x Bm hB hx hφx j i
    refine hrat _ q (Matrix.of (A T)) Bm (Matrix.of fun i j => (e T).repr (x j) i) (hAu T) hB ?_ ?_ i j
    · intro i j g hg
      have h := repr_semi (e T) (TWact (gR g) T g) (gR g) (act_smul _ T g) (x j) i
      simp only [hx g hg, hfix T g hg, Module.Basis.repr_self, Finsupp.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h.symm
    · ext i j
      have h := repr_semi (e T) (TWmap φR T) φR (phi_smul _ T) (x j) i
      rw [hφx] at h
      simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul] at h
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hA]
      rw [← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hφe : ∀ T j, TWmap φR T (e T j) = ∑ k, I.ioE (A T k j) • e T k := fun T j => by
    simp only [hA, Module.Basis.sum_repr]
  have h1 := fun T => exists_lift I.ioE hinj (e T) (e T) (TWmap φR T) R.φE
    (fun a y => by rw [phi_smul, I.ioE_φ]) (fun j i => ⟨_, hA T i j⟩)
  choose φD hφD using h1
  have h2 := fun T g => exists_lift I.ioE hinj (e T) (e T) (TWact (gR g) T g) (R.γE (Γ.resΓ g))
    (fun a y => by rw [act_smul, I.ioE_γ])
    (key T _ _ ((R.γE (Γ.resΓ g)).mapMatrix (Matrix.of (A T))) ((hAu T).map _)
      (fun h hh j => by
        rw [← act_mul _ _ _ (hmul h g), show h * g = g * (g⁻¹ * h * g) by group,
          act_mul _ _ _ (hmul g _), hfix T _ (by simp [hh])])
      (fun j => by
        rw [phi_act _ _ (hφ g), hφe, map_sum]
        simp only [act_smul, ← I.ioE_γ]
        rfl))
  choose γG hγG using h2
  have h3 := fun (T T' : LocLat G Qp LL O) (f : LatHom T.L T'.L) =>
    exists_lift I.ioE hinj (e T) (e T') (oneT RW f) id
    (fun a y => oneT_smul f _ y)
    (key T' _ _ (Matrix.of (A T)) (hAu T)
      (fun h hh j => by rw [← oneT_act, hfix T h hh])
      (fun j => by
        rw [← oneT_phi, hφe, map_sum]
        simp only [oneT_smul]
        rfl))
  choose mp hmp using h3
  have hker : ∀ T h, Γ.resΓ h = 1 → ∀ x, TWact (gR h) T h (jB I.ioE (e T) x) = jB I.ioE (e T) x := by
    intro T h hh x
    simp only [jB_apply, map_sum, act_smul, ← I.ioE_γ, hh, hfix T h hh, map_one, AlgHom.one_apply]
  choose sec hsec using Γ.resΓ_onto
  have hact : ∀ T g x, jB I.ioE (e T) (γG T (sec (Γ.resΓ g)) x) =
      TWact (gR g) T g (jB I.ioE (e T) x) := by
    intro T g x
    rw [hγG, show sec (Γ.resΓ g) = g * (g⁻¹ * sec (Γ.resΓ g)) by group, act_mul _ _ _ (hmul g _),
      hker T _ (by simp [hsec])]
  have hj := fun T => jB_inj I.ioE hinj (e T)
  haveI : Nontrivial O := (algebraMap O LL).domain_nontrivial
  haveI : Nontrivial R.EE := R.EE_inj.nontrivial
  exact ⟨{
    DD := fun T => Fin (Module.finrank O ↥T.L.T) → R.EE
    φD := φD
    φD_smul := fun T a x => hj T (by rw [hφD, jB_smul, jB_smul, phi_smul, hφD, I.ioE_φ])
    γD := fun T g => γG T (sec g)
    γD_smul := fun T g a x => hj T (by
      rw [hγG, jB_smul, jB_smul, act_smul, hγG, ← I.ioE_γ, hsec])
    γD_one := fun T x => hj T (by rw [hγG, hker T _ (hsec 1)])
    γD_mul := fun T g h x => hj T (by
      rw [hγG T (sec g), hγG T (sec h), ← act_mul _ _ _ (hmul _ _), ← hact, map_mul, hsec, hsec])
    φγ_comm := fun T g x => hj T (by rw [hφD, hγG, hγG, hφD, phi_act _ _ (hφ _)])
    DD_free := fun T => ⟨inferInstance, Module.finrank_fin_fun _⟩
    map := fun {T T'} f =>
      { toFun := mp T T' f
        map_add' := map_add _
        map_smul' := fun a x => hj T' (by
          rw [hmp, jB_smul, RingHom.id_apply, jB_smul, oneT_smul, hmp]) }
    map_φ := fun {T T'} f x => hj T' (by
      change jB _ _ (mp T T' f _) = jB _ _ (φD T' (mp T T' f x))
      rw [hmp, hφD, hφD, hmp, oneT_phi])
    map_γ := fun {T T'} f g x => hj T' (by
      change jB _ _ (mp T T' f _) = jB _ _ (γG T' _ (mp T T' f x))
      rw [hmp, hγG, hγG, hmp, oneT_act])
    map_id := fun T x => hj T ((hmp _ _ _ x).trans (oneT_id T _))
    map_comp := fun {T T' T''} g f x => hj T'' (by
      change jB _ _ (mp T T'' _ x) = jB _ _ (mp T' T'' g (mp T T' f x))
      rw [hmp, hmp, hmp, oneT_comp])
    map_latAdd := fun {T T'} f g x => hj T' (by
      change jB _ _ (mp T T' _ x) = jB _ _ (mp T T' f x + mp T T' g x)
      rw [map_add, hmp, hmp, hmp, oneT_add])
    map_latSmul := fun T c x => hj T (by
      change jB _ _ (mp T T _ x) = _
      rw [hmp, oneT_latSmul, map_smul])
    jD := fun T => jB I.ioE (e T)
    jD_smul := fun T => jB_smul _ _
    jD_φ := hφD
    jD_act := hact
    jD_inj := hj
    jD_span := fun T => jB_span _ _
    jD_map := fun {T T'} f x => hmp T T' f x }⟩
end GlobalTheory.HWL.EtMod
