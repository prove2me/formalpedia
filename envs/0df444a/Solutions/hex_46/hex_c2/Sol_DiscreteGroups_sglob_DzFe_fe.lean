-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:52.446745+00:00
-- url     : https://prove2.me/submissions/76284afa-544c-4462-bcee-48bb83a4baed

import Mathlib
import Definitions.hex_3d.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_RhoInvMulSelf
import Definitions.hex_b7.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCard
import Definitions.hex_b3.hex_e3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMain
import Theorems.hex_08.hex_4f.Thm_DiscreteGroups_sglob_DzFe_card_P
import Theorems.hex_8f.hex_85.Thm_DiscreteGroups_sglob_DzFe_card_SIdx
import Theorems.hex_b2.hex_2a.Thm_DiscreteGroups_sglob_DzFe_card_WIdx
import Theorems.hex_31.hex_27.Thm_DiscreteGroups_sglob_DzFe_kern
import Theorems.hex_7a.hex_5e.Thm_DiscreteGroups_sglob_DzFe_lhs_term
import Theorems.hex_92.hex_40.Thm_DiscreteGroups_sglob_DzFe_rhs_sum
import Theorems.hex_72.hex_54.Thm_DiscreteGroups_sglob_DzFe_sum_split
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_0b.Thm_GlobalTheory_SplitWeil_HasConductor_ne_one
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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



set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution : FunctionalEquationAtIndex := by
  intro g _ m ψ₀ hψ τ hτ γ hγ l hl j hj v hA hB
  have hm : 0 < m := by omega
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero
  have hg1 : (g : ℂ) - 1 ≠ 0 := by
    have : g ≠ 1 := (Fact.out : g.Prime).ne_one
    exact sub_ne_zero.2 (by exact_mod_cast this)
  set K : ℕ := Fintype.card ({i : JIdx m j // i ≠ j0 m j} → ZMod g) with hK
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcardJ : (g : ℂ) ^ Fintype.card (JIdx m j) = (K : ℂ) * g := by
    have := sum_split (g := g) (m := m) j (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, ZMod.card,
      Nat.cast_pow] at this
    rw [hK, Fintype.card_fun, ZMod.card, Nat.cast_pow]
    exact this
  set X : ℂ := l (τ.ρ (cyc g (m + 1))⁻¹ v) with hX
  have hL : ∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g,
      (ψ₀ (-superDiag (umGL N)) : ℂ) * l (sv ψ₀ τ (Um N * Hm (bcol b)) v) =
      (g : ℂ) ^ Fintype.card (SIdx m) * ((K : ℂ) * (((g : ℂ) - 1) * (γ * l v))) := by
    rw [Finset.sum_congr rfl (fun N _ => Finset.sum_congr rfl (fun b _ => lhs_term ψ₀ τ hγ hτ hm l hl v hA N b))]
    have hb : ∑ b : JIdx m j → ZMod g, (if b (j0 m j) = 0 then (0 : ℂ) else γ * l v) =
        (K : ℂ) * (((g : ℂ) - 1) * (γ * l v)) := by
      have hs := sum_split (g := g) (m := m) j (fun s => if s = 0 then (0 : ℂ) else γ * l v)
      rw [hs]
      congr 1
      have h2 : ∑ s : ZMod g, (if s = 0 then (0 : ℂ) else γ * l v) =
          ∑ _s : ZMod g, γ * l v - ∑ s : ZMod g, (if s = 0 then γ * l v else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun s _ => by split_ifs <;> ring)
      rw [h2, Finset.sum_const, Finset.card_univ, ZMod.card, Finset.sum_ite_eq' Finset.univ (0 : ZMod g),
        if_pos (Finset.mem_univ _), nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun N _ => hb), Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul]
    push_cast
    ring
  have e1 : ∀ (N : SIdx m → ZMod g) (b : JIdx m j → ZMod g),
      (ψ₀ (-superDiag (umGL N)) : ℂ) * l (sv ψ₀ τ (Um N * Hm (bcol b)) v) =
      ∑ y : Gn g (m + 1), (ψ₀ (-superDiag (umGL N)) : ℂ) *
        (ψ₀ (trace (Um N * Hm (bcol b) * (y : Mt g (m + 1)))) : ℂ) * l (τ.ρ y⁻¹ v) := by
    intro N b
    simp only [sv, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hR : ∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g,
      (ψ₀ (-superDiag (umGL N)) : ℂ) * l (sv ψ₀ τ (Um N * Hm (bcol b)) v) =
      (g : ℂ) ^ Fintype.card (JIdx m j) * (g : ℂ) ^ Fintype.card (SIdx m) *
        ((Fintype.card ((SIdx m → ZMod g) × (ZMod g)ˣ × (WIdx m j → ZMod g)) : ℂ) * X) := by
    calc _ = ∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g, ∑ y : Gn g (m + 1),
          (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * (y : Mt g (m + 1)))) : ℂ) *
            l (τ.ρ y⁻¹ v) := Finset.sum_congr rfl (fun N _ => Finset.sum_congr rfl (fun b _ => e1 N b))
      _ = ∑ N : SIdx m → ZMod g, ∑ y : Gn g (m + 1), ∑ b : JIdx m j → ZMod g,
          (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * (y : Mt g (m + 1)))) : ℂ) *
            l (τ.ρ y⁻¹ v) := Finset.sum_congr rfl (fun N _ => Finset.sum_comm)
      _ = ∑ y : Gn g (m + 1), ∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g,
          (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * (y : Mt g (m + 1)))) : ℂ) *
            l (τ.ρ y⁻¹ v) := Finset.sum_comm
      _ = ∑ y : Gn g (m + 1), (∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g,
          (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * (y : Mt g (m + 1)))) : ℂ)) *
            l (τ.ρ y⁻¹ v) := Finset.sum_congr rfl (fun y _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun N _ => by rw [Finset.sum_mul]))
      _ = ∑ y : Gn g (m + 1), (if IsY j (y : Mt g (m + 1)) then
          (g : ℂ) ^ Fintype.card (JIdx m j) * (g : ℂ) ^ Fintype.card (SIdx m) *
            (ψ₀ (trace (y : Mt g (m + 1)) - (y : Mt g (m + 1)) 0 0) : ℂ) else 0) * l (τ.ρ y⁻¹ v) :=
          Finset.sum_congr rfl (fun y _ => by rw [kern ψ₀ hψ j])
      _ = (g : ℂ) ^ Fintype.card (JIdx m j) * (g : ℂ) ^ Fintype.card (SIdx m) *
          ∑ y : Gn g (m + 1), (if IsY j (y : Mt g (m + 1)) then
            (ψ₀ (trace (y : Mt g (m + 1)) - (y : Mt g (m + 1)) 0 0) : ℂ) * l (τ.ρ y⁻¹ v) else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
      _ = _ := by rw [rhs_sum ψ₀ τ hj l hl v hB]
  have e := hL.symm.trans hR
  have hg1le : 1 ≤ g := (Fact.out : g.Prime).one_le
  rw [hcardJ, card_P, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hg1le,
    Nat.cast_one] at e
  have hne : (g : ℂ) ^ Fintype.card (SIdx m) * (K : ℂ) * ((g : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) hK0) hg1
  have key : γ * l v = (g : ℂ) * (g : ℂ) ^ Fintype.card (SIdx m) * (g : ℂ) ^ Fintype.card (WIdx m j) * X :=
    mul_left_cancel₀ hne (by linear_combination e)
  have hexp : (m + 1) * m / 2 + m - j = Fintype.card (SIdx m) + Fintype.card (WIdx m j) + 1 := by
    rw [card_SIdx, card_WIdx]
    generalize (m + 1) * m / 2 = A
    omega
  rw [hexp, pow_add, pow_add, pow_one, key]
  ring
end DiscreteGroups.sglob.DzFe
