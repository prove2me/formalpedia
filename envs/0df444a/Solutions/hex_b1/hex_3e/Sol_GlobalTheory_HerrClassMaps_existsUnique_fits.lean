-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.existsUnique_fits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:57:38.021499+00:00
-- url     : https://prove2.me/submissions/5a97a53a-eb19-4670-bb14-d5609fe82b03

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Theorems.hex_39.hex_f6.Thm_GlobalTheory_HerrClassMaps_fits_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_HlCoc_sndHom_apply
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_26.hex_0e.Thm_GlobalTheory_T_exists_unique_cocycle_alt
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
attribute [local simp] GlobalTheory.HlCoc.sndHom_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
variable {l : ℕ} [Fact l.Prime] {G LL O V M : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  [AddCommGroup M] [Module O M]
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (j : ↥L.T →ₗ[O] M) (a : G → M →ₗ[O] M)
    (lam : G →* Multiplicative ℤ_[l]) (g₀ : G)
    (a1 : ∀ x, a 1 x = x) (amul : ∀ g h x, a (g * h) x = a g (a h x))
    (acont : Continuous (fun p : G × M => a p.1 p.2))
    (jemb : Topology.IsEmbedding j) (hc : CompactSpace ↥L.T)
    (hU : ∀ U ∈ nhds (0 : ↥L.T), ∃ k : ℕ, ∀ t : ↥L.T, l ^ k • t ∈ U)
    (ja : ∀ g (t : ↥L.T), a g (j t) = j ⟨ρ g t, L.stable g t t.2⟩)
    (lcont : Continuous lam) (h₀ : lam g₀ = Multiplicative.ofAdd 1) (b z : M)
    (hb : ∀ h, lam h = 1 → a h z = z ∧ ∃ t, j t = a h b - b) (hz : ∃ t, j t = z - (a g₀ b - b)) :
    ∃! c : ↥(latticeCocycles L), Fits L j a lam b z c := by
  obtain ⟨c, ⟨cc, cT, ccoc, c1, c2⟩, cu⟩ := GlobalTheory.T.exists_unique_cocycle_alt l G M (fun g => (a g).toAddMonoidHom) a1 amul acont
    j.toAddMonoidHom.range (by
      have : (j.toAddMonoidHom.range : Set M) = Set.range j := by ext; simp
      rw [this]; exact isCompact_range jemb.continuous)
    (by rintro g _ ⟨t, rfl⟩; exact ⟨_, (ja g t).symm⟩)
    (by
      intro U hU0
      have h0 : j ⁻¹' U ∈ nhds (0 : ↥L.T) :=
        jemb.continuous.continuousAt.preimage_mem_nhds (by simpa using hU0)
      obtain ⟨k, hk⟩ := hU _ h0
      refine ⟨k, ?_⟩
      rintro _ ⟨t, rfl⟩
      have := hk t
      rw [Set.mem_preimage, map_nsmul] at this
      exact this)
    lam g₀ lcont h₀ b z hb hz
  choose d hd using cT
  replace hd : ∀ g, j (d g) = c g := hd
  have dc : Continuous d := by
    rw [jemb.continuous_iff]
    have : j ∘ d = c := funext hd
    rw [this]; exact cc
  have dmem : (fun g => (d g : V)) ∈ latticeCocycles L := by
    refine ⟨⟨continuous_subtype_val.comp dc, fun g h => ?_⟩, fun g _ => (d g).2⟩
    have : d (g * h) = d g + ⟨ρ g (d h), L.stable g _ (d h).2⟩ := by
      apply jemb.injective
      rw [map_add, ← ja, hd, hd, hd]
      exact ccoc g h
    exact congrArg Subtype.val this
  refine ⟨⟨_, dmem⟩, fits_iff.2 fun g => ⟨fun h => (hd g).trans (c1 g h), fun h => (hd g).trans (c2 g h)⟩, ?_⟩
  intro e he
  rw [fits_iff] at he
  have := cu (fun g => j ⟨_, mem_T e g⟩) ⟨jemb.continuous.comp (Continuous.subtype_mk e.2.1.1 _),
    fun g => ⟨_, rfl⟩, fun g h => by
      change j _ = j _ + a g (j _)
      rw [ja, ← map_add]
      congr 1
      exact Subtype.ext (e.2.1.2 g h), fun g h => (he g).1 h, fun g h => (he g).2 h⟩
  apply Subtype.ext
  funext g
  have h2 : j ⟨_, mem_T e g⟩ = j (d g) := (congrFun this g).trans (hd g).symm
  exact congrArg Subtype.val (jemb.injective h2)
end GlobalTheory.HerrClassMaps
