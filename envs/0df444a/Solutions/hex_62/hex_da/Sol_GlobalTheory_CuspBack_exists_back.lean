-- Prove2me | solution 1 for GlobalTheory.CuspBack.exists_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:51:58.276243+00:00
-- url     : https://prove2.me/submissions/e5b6481f-d54e-4422-91f2-233403c9286c

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_42.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroIntertwiningMapFromUnitarySupercusp
import Theorems.hex_aa.hex_04.Thm_GlobalTheory_CuspBack_form_inv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
namespace GlobalTheory.CuspBack
variable {G W V : Type} [Group G] [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
private theorem exists_intertwiningMap_bound (π : Representation ℂ G W) (ρ : Representation ℂ G V) (H : Subgroup G)
    (F : V → G → W) (hH : ∀ v g h, h ∈ H → F v (g * h) = F v g)
    (hfin : ∀ v, ∃ t : Finset G, ∀ g, F v g ≠ 0 → ∃ c ∈ t, c⁻¹ * g ∈ H)
    (hadd : ∀ v v' g, F (v + v') g = F v g + F v' g)
    (hsmul : ∀ (a : ℂ) v g, F (a • v) g = a • F v g)
    (heq : ∀ h v g, F (ρ h v) g = π h (F v (h⁻¹ * g))) :
    ∃ ι : ρ.IntertwiningMap π, ∀ (Ψ : W →+ ℝ) (v : V), (∀ g, 0 ≤ Ψ (F v g)) → Ψ (F v 1) ≤ Ψ (ι v) := by

  have hwd : ∀ v (a b : G), a⁻¹ * b ∈ H → F v a = F v b := by
    intro v a b hab
    have := hH v a (a⁻¹ * b) hab
    rw [mul_inv_cancel_left] at this
    exact this.symm
  let Fq : V → G ⧸ H → W := fun v q =>
    Quotient.liftOn' q (F v) (fun a b hab => hwd v a b (QuotientGroup.leftRel_apply.mp hab))

  have hsupp : ∀ v, (Function.support (Fq v)).Finite := by
    intro v
    obtain ⟨t, ht⟩ := hfin v
    refine (t.finite_toSet.image (fun c : G => (c : G ⧸ H))).subset ?_
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨c, hc, hcg⟩ := ht g hq
    exact ⟨c, hc, QuotientGroup.eq.2 hcg⟩
  have hadd' : ∀ v v' q, Fq (v + v') q = Fq v q + Fq v' q := by
    intro v v' q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hadd v v' g
  have hsmul' : ∀ (a : ℂ) v q, Fq (a • v) q = a • Fq v q := by
    intro a v q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hsmul a v g
  have heq' : ∀ h v q, Fq (ρ h v) q = π h (Fq v (h⁻¹ • q)) := by
    intro h v q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact heq h v g

  let L : V →ₗ[ℂ] W :=
    { toFun := fun v => ∑ᶠ q, Fq v q
      map_add' := fun v v' => by
        simp only [hadd']
        exact finsum_add_distrib (hsupp v) (hsupp v')
      map_smul' := fun a v => by
        simp only [hsmul', RingHom.id_apply]
        exact (smul_finsum' a (hsupp v)).symm }
  refine ⟨L.intertwiningMap_of_isIntertwiningMap ρ π (fun h v => ?_), fun Ψ v hΨ => ?_⟩
  · show ∑ᶠ q, Fq (ρ h v) q = π h (∑ᶠ q, Fq v q)
    simp only [heq']
    have e : ∑ᶠ q, π h (Fq v (h⁻¹ • q)) = ∑ᶠ q, π h (Fq v q) :=
      finsum_comp (g := fun q => π h (Fq v q)) (fun q : G ⧸ H => h⁻¹ • q) (MulAction.bijective h⁻¹)
    rw [e]
    exact (AddMonoidHom.map_finsum (π h).toAddMonoidHom (hsupp v)).symm
  · show Ψ (F v 1) ≤ Ψ (∑ᶠ q, Fq v q)
    rw [AddMonoidHom.map_finsum Ψ (hsupp v)]
    exact single_le_finsum ((1 : G) : G ⧸ H)
      ((hsupp v).subset (Function.support_comp_subset (map_zero Ψ) (Fq v)))
      (fun q => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact hΨ g)
end GlobalTheory.CuspBack
end

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.CuspBack
variable {G W V : Type} [Group G] [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CuspBack
theorem _root_.solution : ∀ (G W V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G W) (ρ : Representation ℂ G V) (p : π.IntertwiningMap ρ), IsSmooth π → IsSupercuspidal ρ → IsUnitarisable ρ → (∀ z ∈ Subgroup.center G, ∃ c : ℂ, ∀ w, π z w = c • w) → p ≠ 0 → ∃ ι : ρ.IntertwiningMap π, ι ≠ 0 := by
  classical
  intro G W V _ _ _ _ _ _ _ π ρ p hπ hρ hu hc hp
  obtain ⟨B, hB1, hB2, hB3⟩ := hu
  obtain ⟨hρs, hρc⟩ := hρ
  obtain ⟨w, hw⟩ : ∃ w, p w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hp (Representation.IntertwiningMap.ext (LinearMap.ext fun x => h x))

  let K : Subgroup G :=
    { carrier := {g | π g w = w}
      mul_mem' := fun {a b} ha hb => by
        have ha' : π a w = w := ha
        have hb' : π b w = w := hb
        show π (a * b) w = w
        rw [map_mul, Module.End.mul_apply, hb', ha']
      one_mem' := by
        show π 1 w = w
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {a} ha => by
        have ha' : π a w = w := ha
        show π a⁻¹ w = w
        nth_rewrite 1 [← ha']
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hKopen : IsOpen (K : Set G) := hπ w
  have hKu : ∀ k ∈ K, ρ k (p w) = p w := by
    intro k hk
    have hk' : π k w = w := hk
    rw [← p.isIntertwining, hk']

  let l : Module.Dual ℂ V :=
    { toFun := fun x => B x (p w)
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp }
  have hKl : ∀ k ∈ K, ρ.dual k l = l := by
    intro k hk
    ext y
    show B (ρ k⁻¹ y) (p w) = B y (p w)
    rw [form_inv ρ B hB3 k y (p w), hKu k hk]
  have hl : l ∈ smoothPart ρ.dual := by
    show IsOpen {g : G | ρ.dual g l = l}
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hg' : ρ.dual g l = l := hg
    have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (K : Set G)) := hKopen.preimage (continuous_mul_left g⁻¹)
    refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
    · show g⁻¹ * g ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem
    · intro x hx
      have hx' : g⁻¹ * x ∈ K := hx
      show ρ.dual x l = l
      have hxg : x = g * (g⁻¹ * x) := by group
      rw [hxg, map_mul, Module.End.mul_apply, hKl _ hx', hg']

  let F : V → G → W := fun v g => B (ρ g⁻¹ v) (p w) • π g w
  have hK : ∀ v g k, k ∈ K → F v (g * k) = F v g := by
    intro v g k hk
    have hk' : π k w = w := hk
    show B (ρ (g * k)⁻¹ v) (p w) • π (g * k) w = B (ρ g⁻¹ v) (p w) • π g w
    simp only [mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [form_inv ρ B hB3 k (ρ g⁻¹ v) (p w), hKu k hk, hk']
  have hZ : ∀ v g z, z ∈ Subgroup.center G → F v (g * z) = F v g := by
    intro v g z hz
    obtain ⟨c, hcw⟩ := hc z hz
    have hρz : ρ z (p w) = c • p w := by rw [← p.isIntertwining, hcw, map_smul]
    have hcc : starRingEnd ℂ c * c = 1 := by
      have h1 := hB3 z (p w) (p w)
      simp only [hρz, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h1
      have hne : B (p w) (p w) ≠ 0 := fun h0 => by
        have := hB2 (p w) hw
        rw [h0, Complex.zero_re] at this
        exact lt_irrefl 0 this
      have h2 : (starRingEnd ℂ c * c) * B (p w) (p w) = 1 * B (p w) (p w) := by
        linear_combination h1
      exact mul_right_cancel₀ hne h2
    show B (ρ (g * z)⁻¹ v) (p w) • π (g * z) w = B (ρ g⁻¹ v) (p w) • π g w
    simp only [mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [form_inv ρ B hB3 z (ρ g⁻¹ v) (p w), hρz, hcw w, map_smulₛₗ (B (ρ g⁻¹ v)) c (p w),
      map_smul (π g) c w, smul_smul, smul_eq_mul, mul_right_comm, hcc, one_mul]
  let S : Subgroup G :=
    { carrier := {h | ∀ v g, F v (g * h) = F v g}
      mul_mem' := fun {a b} ha hb => by
        have ha' : ∀ v g, F v (g * a) = F v g := ha
        have hb' : ∀ v g, F v (g * b) = F v g := hb
        show ∀ v g, F v (g * (a * b)) = F v g
        intro v g
        rw [← mul_assoc, hb', ha']
      one_mem' := by
        show ∀ v g, F v (g * 1) = F v g
        intro v g
        rw [mul_one]
      inv_mem' := fun {a} ha => by
        have ha' : ∀ v g, F v (g * a) = F v g := ha
        show ∀ v g, F v (g * a⁻¹) = F v g
        intro v g
        rw [← ha' v (g * a⁻¹), inv_mul_cancel_right] }
  have hHS : Subgroup.center G ⊔ K ≤ S := by
    refine sup_le ?_ ?_
    · intro z hz
      show ∀ v g, F v (g * z) = F v g
      intro v g
      exact hZ v g z hz
    · intro k hk
      show ∀ v g, F v (g * k) = F v g
      intro v g
      exact hK v g k hk
  have hH : ∀ v g h, h ∈ Subgroup.center G ⊔ K → F v (g * h) = F v g := by
    intro v g h hh
    have := hHS hh
    exact this v g
  have hfin : ∀ v, ∃ t : Finset G, ∀ g, F v g ≠ 0 → ∃ c ∈ t, c⁻¹ * g ∈ Subgroup.center G ⊔ K := by
    intro v
    obtain ⟨C, hC, hCs⟩ := hρc v l hl
    obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : G => (fun x => x * c⁻¹) ⁻¹' (K : Set G))
      (fun c => hKopen.preimage (continuous_mul_right c⁻¹))
      (fun c _ => Set.mem_iUnion.2 ⟨c, by simp⟩)
    refine ⟨t.image (fun c => c⁻¹), fun g hg => ?_⟩
    have hne : l (ρ g⁻¹ v) ≠ 0 := by
      intro h0
      apply hg
      have h0' : B (ρ g⁻¹ v) (p w) = 0 := h0
      show B (ρ g⁻¹ v) (p w) • π g w = 0
      rw [h0', zero_smul]
    obtain ⟨z, hz, c, hc', hgc⟩ := hCs g⁻¹ hne
    have hcU := ht hc'
    rw [Set.mem_iUnion₂] at hcU
    obtain ⟨i, hi, hci⟩ := hcU
    have hci' : c * i⁻¹ ∈ K := hci
    refine ⟨i⁻¹, Finset.mem_image_of_mem _ hi, ?_⟩
    have hgi : (i⁻¹)⁻¹ * g = (c * i⁻¹)⁻¹ * z⁻¹ := by
      rw [← inv_inv g, hgc]
      group
    rw [hgi]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (le_sup_right (a := Subgroup.center G) hci'))
      (Subgroup.inv_mem _ (le_sup_left (b := K) hz))
  have hadd : ∀ v v' g, F (v + v') g = F v g + F v' g := by
    intro v v' g
    show B (ρ g⁻¹ (v + v')) (p w) • π g w = B (ρ g⁻¹ v) (p w) • π g w + B (ρ g⁻¹ v') (p w) • π g w
    rw [map_add, map_add, LinearMap.add_apply, add_smul]
  have hsmul : ∀ (a : ℂ) v g, F (a • v) g = a • F v g := by
    intro a v g
    show B (ρ g⁻¹ (a • v)) (p w) • π g w = a • (B (ρ g⁻¹ v) (p w) • π g w)
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  have heqv : ∀ h v g, F (ρ h v) g = π h (F v (h⁻¹ * g)) := by
    intro h v g
    show B (ρ g⁻¹ (ρ h v)) (p w) • π g w = π h (B (ρ (h⁻¹ * g)⁻¹ v) (p w) • π (h⁻¹ * g) w)
    rw [map_smul, ← Module.End.mul_apply (π h), ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv,
      map_mul, Module.End.mul_apply]
  obtain ⟨ι, hι⟩ := exists_intertwiningMap_bound π ρ (Subgroup.center G ⊔ K) F hH hfin hadd hsmul heqv
  refine ⟨ι, fun h0 => ?_⟩

  let Ψ : W →+ ℝ :=
    { toFun := fun x => (B (p x) (p w)).re
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have key : ∀ g, Ψ (F (p w) g) = (starRingEnd ℂ (B (ρ g (p w)) (p w)) * B (ρ g (p w)) (p w)).re := by
    intro g
    show (B (p (B (ρ g⁻¹ (p w)) (p w) • π g w)) (p w)).re = _
    rw [map_smul, p.isIntertwining, map_smul, LinearMap.smul_apply, smul_eq_mul,
      form_inv ρ B hB3 g (p w) (p w), hB1 (ρ g (p w)) (p w)]
  have hnn : ∀ g, 0 ≤ Ψ (F (p w) g) := by
    intro g
    rw [key]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (B (ρ g (p w)) (p w)).re, sq_nonneg (B (ρ g (p w)) (p w)).im]
  have h1 := hι Ψ (p w) hnn
  have hι0 : ι (p w) = 0 := by rw [h0]; rfl
  rw [hι0, map_zero, key, map_one, Module.End.one_apply] at h1
  have hpos := hB2 (p w) hw
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1
  nlinarith [sq_nonneg (B (p w) (p w)).im, mul_pos hpos hpos]
end GlobalTheory.CuspBack
