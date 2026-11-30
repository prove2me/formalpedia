-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Piece.TrI.exists_isAttachedHodgeS_conj_mapRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:49:07.444834+00:00
-- url     : https://prove2.me/submissions/4cda2fc9-fbaa-463f-9ccf-e6c8ca353e54

import Definitions.hex_1a.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OrbitBaseIdempotentRank
import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Theorems.hex_6b.hex_99.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_add
import Theorems.hex_5c.hex_66.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_sub
import Theorems.hex_11.hex_91.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_smul
import Theorems.hex_20.hex_08.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_sum
import Theorems.hex_f2.hex_ef.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_single
import Theorems.hex_b2.hex_1f.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_lc_mul
import Theorems.hex_2a.hex_11.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_sx_span
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_b7.hex_2b.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_ne_zero_iff_rank
import Theorems.hex_d5.hex_9c.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_rank_sum_orth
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
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
noncomputable section
open Matrix Polynomial
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
section Lc
variable {r : ℕ} (s : Fin r → Matrix (Fin N) (Fin N) k)
end Lc
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q)
private theorem lc_kappa_complete_orthogonal_primitive_idempotents {x : Matrix (Fin N) (Fin N) k} (hx : x ∈ Bz Z) (hχ : aeval x χ = 0)
    (s : Fin D.r → Matrix (Fin N) (Fin N) k) (hs : s = fun j => pe (D.a j) x) :
    (∀ j j', s j * s j' = ∑ t, D.c j j' t • s t) ∧ lc s D.u = 1 ∧
      (∀ j j', s j * s j' = s j' * s j) ∧
      (∀ y ∈ Submodule.span k (Set.range s), IsNilpotent y → y = 0) ∧
      (∀ t, IsIdempotentElem (lc s (D.κ t))) ∧
      ∑ t, lc s (D.κ t) = 1 ∧
      (∀ t t', t ≠ t' → lc s (D.κ t) * lc s (D.κ t') = 0) ∧
      (∀ t, ∀ y ∈ Submodule.span k (Set.range s), IsIdempotentElem y →
        y * lc s (D.κ t) = y → y = 0 ∨ y = lc s (D.κ t)) ∧
      (∀ v, lc s v = 0 ↔ ∀ t, lc s (D.κ t) ≠ 0 → v ∈ D.K t) := by
  subst hs
  obtain ⟨h1, h2, h3, -, -, h6, -, -, h9, h10, h11, h12, -, h14⟩ := D.spec x hx hχ
  exact ⟨h1, h2, h3, h6, h9, h10, h11, h12, h14⟩
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
end
end

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q)
namespace PositivityTheory.RgUd.TP.Desc.Piece.TrI
theorem _root_.solution (hO : OrbHom k) (hZ : CR Z) {τ : Fin D.m → ℕ} {x₀ x : Matrix (Fin N) (Fin N) k}
    (h₀ : x₀ ∈ piece D τ) (h : x ∈ piece D τ) :
    ∃ g : GL (Fin N) k, ∀ j, pe (D.a j) x = cj g (pe (D.a j) x₀) := by
  classical
  obtain ⟨hx₀B, hx₀χ, hx₀τ⟩ := h₀
  obtain ⟨hxB, hxχ, hxτ⟩ := h
  set s0 : Fin D.r → Matrix (Fin N) (Fin N) k := fun j => pe (D.a j) x₀ with hs0
  set s : Fin D.r → Matrix (Fin N) (Fin N) k := fun j => pe (D.a j) x with hs
  obtain ⟨m0, u0, c0, n0, i0, hsum0, o0, prim0, k0⟩ := lc_kappa_complete_orthogonal_primitive_idempotents D hx₀B hx₀χ s0 hs0
  obtain ⟨m1, u1, -, -, i1, -, o1, -, k1⟩ := lc_kappa_complete_orthogonal_primitive_idempotents D hxB hxχ s hs
  have hr0 : ∀ t, (lc s0 (D.κ t)).rank = τ t := fun t => congrFun hx₀τ t
  have hr1 : ∀ t, (lc s (D.κ t)).rank = τ t := fun t => congrFun hxτ t
  have hne : ∀ t, lc s0 (D.κ t) ≠ 0 ↔ lc s (D.κ t) ≠ 0 := by
    intro t
    rw [ne_zero_iff_rank, ne_zero_iff_rank, hr0, hr1]
  have hker : ∀ v, lc s0 v = 0 ↔ lc s v = 0 := by
    intro v
    rw [k0, k1]
    exact forall_congr' fun t => imp_congr_left (hne t)
  have hspan0 := sx_span D hx₀B hx₀χ
  have memSpan : ∀ y, y ∈ Sx D x₀ ↔ y ∈ Submodule.span k (Set.range s0) := by
    intro y
    rw [← Subalgebra.mem_toSubmodule, hspan0]
  have memS : ∀ y, y ∈ Sx D x₀ ↔ ∃ v, lc s0 v = y := by
    intro y
    rw [memSpan, Submodule.mem_span_range_iff_exists_fun]
    rfl
  have hcomm : ∀ a ∈ Sx D x₀, ∀ b ∈ Sx D x₀, a * b = b * a := by
    intro a ha b hb
    obtain ⟨v, rfl⟩ := (memS a).1 ha
    obtain ⟨w, rfl⟩ := (memS b).1 hb
    simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg₂ (· • ·) (mul_comm _ _) (c0 _ _)
  have hred : IsReduced (Sx D x₀) := by
    refine ⟨fun a ha => Subtype.ext ?_⟩
    exact n0 a.1 ((memSpan a.1).1 a.2) (ha.map (Sx D x₀).val)
  letI : CommRing (Sx D x₀) := cr_commRing ⟨hcomm, hred⟩
  choose vOf hvOf using fun a : Sx D x₀ => (memS a.1).1 a.2
  have key : ∀ (a : Sx D x₀) v, lc s0 v = a.1 → lc s (vOf a) = lc s v := by
    intro a v hv
    have h0 : lc s0 (vOf a - v) = 0 := by rw [lc_sub, hvOf, hv, sub_self]
    rw [← sub_eq_zero, ← lc_sub]
    exact (hker _).1 h0
  let F : Sx D x₀ →ₗ[k] Matrix (Fin N) (Fin N) k :=
    { toFun := fun a => lc s (vOf a)
      map_add' := fun a b => by
        show lc s (vOf (a + b)) = lc s (vOf a) + lc s (vOf b)
        rw [key (a + b) (vOf a + vOf b) (by rw [lc_add, hvOf, hvOf]; rfl), lc_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [key (c • a) (c • vOf a) (by rw [lc_smul, hvOf]; rfl), lc_smul] }
  let ρ' : Sx D x₀ →ₐ[k] Matrix (Fin N) (Fin N) k := AlgHom.ofLinearMap F
    (by
      show lc s (vOf 1) = 1
      rw [key 1 D.u (by rw [u0]; rfl), u1])
    (fun a b => by
      show lc s (vOf (a * b)) = lc s (vOf a) * lc s (vOf b)
      rw [lc_mul s D.c m1, key (a * b) (fun t => ∑ j, ∑ j', vOf a j * vOf b j' * D.c j j' t)
        (by rw [← lc_mul s0 D.c m0 (vOf a) (vOf b), hvOf, hvOf]; rfl)])
  have hρ' : ∀ a, ρ' a = lc s (vOf a) := fun a => rfl
  have hEmem : ∀ t, lc s0 (D.κ t) ∈ Sx D x₀ := fun t => (memS _).2 ⟨_, rfl⟩
  have hrk : ∀ e : Sx D x₀, IsIdempotentElem e → ((Sx D x₀).val e).rank = (ρ' e).rank := by
    intro e he
    have he1 : IsIdempotentElem e.1 := congrArg Subtype.val he
    have hpart : ∀ t, e.1 * lc s0 (D.κ t) = 0 ∨ e.1 * lc s0 (D.κ t) = lc s0 (D.κ t) := by
      intro t
      have hc : Commute e.1 (lc s0 (D.κ t)) := hcomm _ e.2 _ (hEmem t)
      refine prim0 t _ ((memSpan _).1 (Subalgebra.mul_mem _ e.2 (hEmem t)))
        (IsIdempotentElem.mul_of_commute hc he1 (i0 t)) ?_
      rw [mul_assoc, (i0 t).eq]
    set T' := Finset.univ.filter (fun t => e.1 * lc s0 (D.κ t) ≠ 0) with hT'
    have hfe : e.1 = ∑ t ∈ T', lc s0 (D.κ t) := by
      rw [hT', Finset.sum_filter]
      conv_lhs => rw [← mul_one e.1, ← hsum0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h'
      · rcases hpart t with h | h
        · exact absurd h h'
        · exact h
      · exact not_not.1 h'
    have hrep : lc s0 (∑ t ∈ T', D.κ t) = e.1 := by
      rw [lc_sum]
      exact hfe.symm
    have r0 : (∑ t ∈ T', lc s0 (D.κ t)).rank = ∑ t ∈ T', (lc s0 (D.κ t)).rank :=
      (rank_sum_orth (fun t => lc s0 (D.κ t)) i0 o0 T').2
    have r1 : (∑ t ∈ T', lc s (D.κ t)).rank = ∑ t ∈ T', (lc s (D.κ t)).rank :=
      (rank_sum_orth (fun t => lc s (D.κ t)) i1 o1 T').2
    show e.1.rank = (lc s (vOf e)).rank
    rw [key e _ hrep, lc_sum, r1]
    conv_lhs => rw [hfe]
    rw [r0]
    simp only [hr0, hr1]
  obtain ⟨g, hg⟩ := hO N (Sx D x₀) hred (Sx D x₀).val ρ' hrk
  refine ⟨g, fun j => ?_⟩
  have hmem : s0 j ∈ Sx D x₀ := (memS _).2 ⟨Pi.single j 1, lc_single s0 j⟩
  have e1 := hg ⟨s0 j, hmem⟩
  rw [hρ', key _ (Pi.single j 1) (lc_single s0 j), lc_single] at e1
  exact e1
end PositivityTheory.RgUd.TP.Desc.Piece.TrI
