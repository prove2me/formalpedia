-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BModbound.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:04.29466+00:00
-- url     : https://prove2.me/submissions/f06b44d4-b7c4-4b8e-8b1d-249ba810fd61

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_0c.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_IsClosedGz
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
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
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
noncomputable section
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem exists_uniformizer_pow_mul_valuation_le_one (a : k) : ∃ e : ℕ,
    valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ e * valuation k a ≤ 1 := by
  by_cases ha : valuation k a ≤ 1
  · exact ⟨0, by rw [pow_zero, one_mul]; exact ha⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (by rw [map_zero]; exact zero_le')
  have hinv : valuation k a⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp ha))
  set b : 𝒪[k] := ⟨a⁻¹, hinv⟩ with hb
  have hb0 : b ≠ 0 := by
    intro h
    have h' : (b : k) = 0 := by rw [h]; rfl
    exact inv_ne_zero ha0 h'
  have hirr : Irreducible (GroundTheory.Automorphic.GLnLocal.uniformizer k) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    have h := maximalIdeal_pow_eq k 1
    rw [pow_one, pow_one] at h
    exact h
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hirr
  refine ⟨e, ?_⟩
  have h1 : valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ e ≤ valuation k a⁻¹ := by
    have h2 : (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ e = a⁻¹ * ((u : 𝒪[k]) : k) := by
      have h3 := congrArg (fun z : 𝒪[k] => (z : k)) hu
      simpa [hb] using h3.symm
    rw [← map_pow, h2, map_mul]
    calc _ ≤ valuation k a⁻¹ * 1 := mul_le_mul_right (u : 𝒪[k]).2 _
      _ = _ := mul_one _
  calc _ ≤ valuation k a⁻¹ * valuation k a := mul_le_mul_left h1 _
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
private theorem mul_mul_apply_mem_integers_of_valuation_bounds (E : ℕ) (P Q y : Matrix (Fin n) (Fin n) k)
    (hP : ∀ i j, valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E * valuation k (P i j) ≤ 1)
    (hQ : ∀ i j, valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E * valuation k (Q i j) ≤ 1)
    (hy : ∀ i j, valuation k (y i j) ≤ valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E *
      valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E)
    (i j : Fin n) : (P * y * Q) i j ∈ 𝒪[k] := by
  set c := valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E with hc
  rw [Matrix.mul_apply]
  refine sum_mem fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_mem fun a _ => ?_
  show valuation k (P i a * y a b * Q b j) ≤ 1
  rw [map_mul, map_mul]
  calc valuation k (P i a) * valuation k (y a b) * valuation k (Q b j)
      ≤ valuation k (P i a) * (c * c) * valuation k (Q b j) :=
        mul_le_mul_left (mul_le_mul_right (hy a b) _) _
    _ = (c * valuation k (P i a)) * (c * valuation k (Q b j)) := by ac_rfl
    _ ≤ 1 * 1 := mul_le_mul' (hP i a) (hQ b j)
    _ = 1 := one_mul 1
end PositivityTheory.RgUd.T.Nil.Orb.BModbound
end
end

set_option autoImplicit false
noncomputable section
open Matrix Module ValuativeRel GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
theorem _root_.solution (g : GL (Fin n) k) : ∃ m : ℕ, 1 ≤ m ∧ ∀ u ∈ congruenceSubgroup k n m,
    g⁻¹ * u * g ∈ integralGL k n ∧ g * u * g⁻¹ ∈ integralGL k n := by
  classical
  choose e he using fun a : k => exists_uniformizer_pow_mul_valuation_le_one (k := k) a
  set A : Matrix (Fin n) (Fin n) k := (g : Matrix (Fin n) (Fin n) k) with hA
  set B : Matrix (Fin n) (Fin n) k := ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) with hB
  set E : ℕ := ∑ i, ∑ j, (e (A i j) + e (B i j)) with hE
  have hπ1 : valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ≤ 1 :=
    (GroundTheory.Automorphic.GLnLocal.uniformizer k).2
  have hbound : ∀ a : k, e a ≤ E →
      valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E * valuation k a ≤ 1 := by
    intro a ha
    exact le_trans (mul_le_mul_left (pow_le_pow_right_of_le_one' hπ1 ha) _) (he a)
  have hrow : ∀ i j, e (A i j) + e (B i j) ≤ E := by
    intro i j
    calc e (A i j) + e (B i j) ≤ ∑ j', (e (A i j') + e (B i j')) :=
          Finset.single_le_sum (f := fun j' => e (A i j') + e (B i j'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ E := Finset.single_le_sum (f := fun i' => ∑ j', (e (A i' j') + e (B i' j')))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have heA : ∀ i j, e (A i j) ≤ E := fun i j => le_trans (Nat.le_add_right _ _) (hrow i j)
  have heB : ∀ i j, e (B i j) ≤ E := fun i j => le_trans (Nat.le_add_left _ _) (hrow i j)
  have hBA : B * A = 1 := Units.inv_mul g
  have hAB : A * B = 1 := Units.mul_inv g
  have h1 : ∀ i j, (1 : Matrix (Fin n) (Fin n) k) i j ∈ 𝒪[k] := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  refine ⟨2 * E + 1, by omega, ?_⟩
  have hconj : ∀ w ∈ congruenceSubgroup k n (2 * E + 1), ∀ i j,
      ((g⁻¹ * w * g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j ∈ 𝒪[k] ∧
      ((g * w * g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j ∈ 𝒪[k] := by
    intro w hw i j
    rw [mem_congruenceSubgroup_iff] at hw
    set y : Matrix (Fin n) (Fin n) k := (w : Matrix (Fin n) (Fin n) k) - 1 with hy
    have hw' : (w : Matrix (Fin n) (Fin n) k) = 1 + y := by rw [hy]; abel
    have hyb : ∀ a b, valuation k (y a b) ≤
        valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E *
          valuation k (GroundTheory.Automorphic.GLnLocal.uniformizer k : k) ^ E := by
      intro a b
      rw [← pow_add]
      exact le_trans (hw.2 a b) (pow_le_pow_right_of_le_one' hπ1 (by omega))
    constructor
    · rw [Units.val_mul, Units.val_mul, ← hB, ← hA, hw', Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hBA, Matrix.add_apply]
      exact add_mem (h1 i j) (mul_mul_apply_mem_integers_of_valuation_bounds E B A y (fun i j => hbound _ (heB i j))
        (fun i j => hbound _ (heA i j)) hyb i j)
    · rw [Units.val_mul, Units.val_mul, ← hB, ← hA, hw', Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hAB, Matrix.add_apply]
      exact add_mem (h1 i j) (mul_mul_apply_mem_integers_of_valuation_bounds E A B y (fun i j => hbound _ (heA i j))
        (fun i j => hbound _ (heB i j)) hyb i j)
  intro u hu
  refine ⟨?_, ?_⟩
  · rw [mem_integralGL_iff]
    refine ⟨fun i j => (hconj u hu i j).1, fun i j => ?_⟩
    have hinv : (g⁻¹ * u * g)⁻¹ = g⁻¹ * u⁻¹ * g := by group
    rw [hinv]
    exact (hconj u⁻¹ (inv_mem hu) i j).1
  · rw [mem_integralGL_iff]
    refine ⟨fun i j => (hconj u hu i j).2, fun i j => ?_⟩
    have hinv : (g * u * g⁻¹)⁻¹ = g * u⁻¹ * g⁻¹ := by group
    rw [hinv]
    exact (hconj u⁻¹ (inv_mem hu) i j).2
end PositivityTheory.RgUd.T.Nil.Orb.BModbound
