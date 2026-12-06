-- Prove2me | solution 1 for GlobalTheory.T.local_volume_agrees_row_subgroup_unitary
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:21.992339+00:00
-- url     : https://prove2.me/submissions/366418d8-87b1-46fa-a2e1-18418cf5646e

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalVolumeAgreesRowSubgroupUnitary
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_bd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalVolumeAgreesRowSubgroupUnitaryStatement
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_RootEx_VolN_continuous_mkNel
import Theorems.hex_30.hex_ef.Thm_GlobalTheory_RootEx_VolN_exists_of_mem_R
import Theorems.hex_6c.hex_80.Thm_GlobalTheory_RootEx_VolN_isClosed_N
import Theorems.hex_05.hex_48.Thm_GlobalTheory_RootEx_VolN_val_embX
import Theorems.hex_e6.hex_b8.Thm_GlobalTheory_RootEx_VolN_val_mkNel
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_RootEx_VolN_volN_haar_and_modulus
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
import Theorems.hex_b1.hex_e6.Thm_GlobalTheory_StabRef_intAt_sum
import Theorems.hex_0d.hex_1f.Thm_GlobalTheory_StabRef_intAt_zero
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_StabRef_mem_sclLat
import Theorems.hex_11.hex_8e.Thm_GlobalTheory_StepData_Chain_ofTwist_regular
import Theorems.hex_31.hex_38.Thm_GlobalTheory_StepData_LatFrame_conj_apply
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_StepData_exists_diag_blocks
import Theorems.hex_96.hex_28.Thm_GlobalTheory_StepData_exists_mem_KOne
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_93.hex_59.Thm_GlobalTheory_StepData_isOpen_isCompact_conj
import Theorems.hex_e7.hex_94.Thm_GlobalTheory_StepData_maxM_zero
import Theorems.hex_c3.hex_73.Thm_GlobalTheory_StepData_mem_Cgrp
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_StepData_mem_parahoric
import Theorems.hex_58.hex_d0.Thm_GlobalTheory_StepData_parahoric_lam
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_SymBridge_ComplRes_intAt_of_v
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_SymBridge_ComplRes_v_div_q
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_v_eq_one_iff_red
import Theorems.hex_02.hex_b2.Thm_GlobalTheory_SymBridge_Coords_xPos_lt
import Theorems.hex_95.hex_d1.Thm_GlobalTheory_SymSupport_mem_R_of_inR
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_T_exists_colSpaceAutToLocalGL_mem_open_dense
import Theorems.hex_d0.hex_08.Thm_GlobalTheory_T_haar_open_subgroup_volume_inv_eq_relIndex
import Theorems.hex_f6.hex_df.Thm_GlobalTheory_T_haar_volume_ratio_compact_eq_relIndex_ratio
import Theorems.hex_da.hex_be.Thm_GlobalTheory_T_isOpen_mirabolicProjectionToGL
import Theorems.hex_51.hex_ea.Thm_GlobalTheory_T_mem_R1_iff_local_hom
import Theorems.hex_dc.hex_94.Thm_GlobalTheory_T_mem_stabLocalizedStdLattice_iff_integralGL
import Theorems.hex_87.hex_25.Thm_GlobalTheory_TwBridge_Lev_apply_sum
import Theorems.hex_9c.hex_a5.Thm_GlobalTheory_TwBridge_Lev_det_block
import Theorems.hex_fd.hex_ac.Thm_GlobalTheory_TwBridge_Lev_eN_eq
import Theorems.hex_d8.hex_0c.Thm_GlobalTheory_TwBridge_Lev_eN_eq_zero
import Theorems.hex_06.hex_ba.Thm_GlobalTheory_TwBridge_Lev_exists_approx
import Theorems.hex_56.hex_37.Thm_GlobalTheory_TwBridge_Lev_exists_phi
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_TwBridge_Lev_inR_embX
import Theorems.hex_b4.hex_ad.Thm_GlobalTheory_TwBridge_Lev_inR_mul
import Theorems.hex_41.hex_10.Thm_GlobalTheory_TwBridge_Lev_inR_of_inN
import Theorems.hex_8b.hex_b5.Thm_GlobalTheory_TwBridge_Lev_pos_stdOrd
import Theorems.hex_77.hex_9e.Thm_GlobalTheory_TwBridge_Lev_stdAt_eq
import Theorems.hex_59.hex_32.Thm_GlobalTheory_UnipRead_fixX_of_unip
import Theorems.hex_28.hex_b7.Thm_GlobalTheory_UnipRead_inN_iff
import Theorems.hex_08.hex_2d.Thm_GlobalTheory_UnipRead_r1cond_of_unip
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_UnipRead_unip_of
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_VolBridge_NormOneIdeleAutomorphisms_autOf_apply
import Theorems.hex_7a.hex_52.Thm_GlobalTheory_VolBridge_NormOneIdeleAutomorphisms_autOf_inv_apply
import Theorems.hex_6c.hex_50.Thm_GlobalTheory_VolBridge_NormOneIdeleAutomorphisms_locHom_autOf
import Theorems.hex_9d.hex_77.Thm_GlobalTheory_VolBridge_NormOneIdeleAutomorphisms_mulVec_fix
import Theorems.hex_96.hex_93.Thm_GlobalTheory_VolBridge_extX_inX
import Theorems.hex_53.hex_8c.Thm_GlobalTheory_VolBridge_locHom_extX
import Theorems.hex_8b.hex_e4.Thm_GlobalTheory_VolBridge_locHom_inl_inl
import Theorems.hex_00.hex_fa.Thm_GlobalTheory_VolBridge_relIndex_comap_of_dense_image
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] [Fintype n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
namespace GlobalTheory.RootEx.VolN
section Grp
open GlobalTheory.RootEx.Model
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
end Grp
end GlobalTheory.RootEx.VolN
end
end
section
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.VolBridge
variable {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {N : ℕ} (e : A ≃ Fin N)
section Num
variable {A : Type} {N c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (N + c')) (hcc : c' = c)
  (he : ∀ i : Fin c, (e (Sum.inr i)).val = N + i.val)
include hcc he
end Num
end GlobalTheory.VolBridge
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.VolBridge.NormOneIdeleAutomorphisms
variable {E : Type} [Field E] {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}
theorem lev_symm (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)
    (l : Fin (M + c')) : lev (n := A) (c := c) 1 (e.symm l) = if l.val < M then 1 else l.val - M + 1 := by
  rcases hm : e.symm l with a | i
  · have h1 : l = e (Sum.inl a) := by rw [← hm]; simp
    have := eX_lt e hcc he a
    rw [← h1] at this
    simp [lev, this]
  · have h1 : l = e (Sum.inr i) := by rw [← hm]; simp
    have := he i
    rw [← h1] at this
    simp [lev, this]
end GlobalTheory.VolBridge.NormOneIdeleAutomorphisms
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.VolBridge.NormOneIdeleAutomorphisms
variable {E : Type} [Field E] {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}
theorem mem_normOneIdeles (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val)
    (g : GL (A ⊕ Fin c) E) (hg : g ∈ N E A c 1) : autOf e g ∈ Loc.N1 E M c' := by
  have hL := lev_symm e hcc he
  have key : ∀ g : GL (A ⊕ Fin c) E, g ∈ N E A c 1 → ∀ (v : Fin (M + c') → E) (l : Fin (M + c')),
      (∀ j, v j ≠ 0 → lev (n := A) (c := c) 1 (e.symm j) ≤ lev 1 (e.symm l)) →
      (g.val.submatrix e.symm e.symm).mulVec v l = v l := fun g hg v l hv =>
    mulVec_fix e g.val (Model.mem_N_iff.1 hg) v l hv
  have hR : ∀ g : GL (A ⊕ Fin c) E, g ∈ N E A c 1 → ∀ r : (Fin (M + c') → E) ≃ₗ[E] (Fin (M + c') → E),
      (∀ v, r v = (g.val.submatrix e.symm e.symm).mulVec v) → Loc.R1cond E M c' r := by
    intro g hg r hr
    refine ⟨fun i v hv => ?_, ?_, fun i => ?_⟩
    · intro l hl
      simp only [Set.mem_setOf_eq, not_lt] at hl
      rw [hr, key g hg v l ?_]
      · exact hv l (by simpa using hl)
      · intro j hj
        have : j.val < M + i := by
          by_contra h
          exact hj (hv j (by simpa using h))
        rw [hL, hL]; split_ifs <;> omega
    · funext l
      rw [hr, key g hg _ l]
      intro j hj
      have : j.val = M := by
        by_contra h; exact hj (by simp [Loc.eN, h])
      rw [hL, hL]; split_ifs <;> omega
    · intro l hl
      simp only [Set.mem_setOf_eq, not_lt] at hl
      rw [Pi.sub_apply, hr, key g hg _ l, sub_self]
      intro j hj
      have : j.val = M + i := by
        by_contra h; exact hj (by simp [Loc.eN, h])
      rw [hL, hL]; split_ifs <;> omega
  refine ⟨⟨hR g hg _ (autOf_apply e g), hR g⁻¹ (inv_mem hg) _ (autOf_inv_apply e g)⟩, fun x => ?_⟩
  funext l
  rw [autOf_apply, key g hg _ l]
  intro j hj
  have : j.val < M := by
    by_contra h
    exact hj (by simp [Loc.inX, h])
  rw [hL, hL]; split_ifs <;> omega
end GlobalTheory.VolBridge.NormOneIdeleAutomorphisms
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.VolBridge
open NormOneIdeleAutomorphisms
theorem exists_N1_local_hom_mem_open : ∀ {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k), DenseRange ι → ∀ {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')), c' = c → (∀ i : Fin c, (e (Sum.inr i)).val = M + i.val) → ∀ u ∈ N k A c 1, ∀ V : Set (GL (A ⊕ Fin c) k), IsOpen V → u ∈ V → ∃ x ∈ Loc.N1 E M c', locHom ι e x ∈ V := by
  intro E k _ _ _ _ _ ι hι A _ _ M c c' e hcc he u hu V hV huV
  let f : (VolN.Ix A c 1 → k) → GL (A ⊕ Fin c) k := fun a => ((Model.mkNel 1 a : N k A c 1) : GL (A ⊕ Fin c) k)
  have hf : Continuous f := continuous_subtype_val.comp (VolN.continuous_mkNel 1)
  have hW : IsOpen (f ⁻¹' V) := hV.preimage hf
  have h0 : VolN.co 1 ⟨u, hu⟩ ∈ f ⁻¹' V := by
    show ((Model.mkNel 1 (VolN.co 1 ⟨u, hu⟩) : N k A c 1) : GL (A ⊕ Fin c) k) ∈ V
    rw [VolN.mkNel_co]; exact huV
  have hD : DenseRange (Pi.map fun (_ : VolN.Ix A c 1) => (ι : E → k)) := DenseRange.piMap fun _ => hι
  obtain ⟨b, hb⟩ := hD.exists_mem_open hW ⟨_, h0⟩
  refine ⟨autOf e ((Model.mkNel 1 b : N E A c 1) : GL (A ⊕ Fin c) E), mem_normOneIdeles e hcc he _ (Model.mkNel 1 b).2, ?_⟩
  have : locHom ι e (autOf e ((Model.mkNel 1 b : N E A c 1) : GL (A ⊕ Fin c) E)) = f (Pi.map (fun _ => (ι : E → k)) b) := by
    apply Units.ext
    rw [locHom_autOf]
    show _ = ((Model.mkNel 1 _ : N k A c 1) : GL (A ⊕ Fin c) k).val
    rw [VolN.val_mkNel, VolN.val_mkNel]
    ext r s
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, VolN.ext0, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [this]; exact hb
end GlobalTheory.VolBridge
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_N1_locHom_mem_open : ∀ {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k), DenseRange ι → ∀ {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')), c' = c → (∀ i : Fin c, (e (Sum.inr i)).val = M + i.val) → ∀ u ∈ N k A c 1, ∀ V : Set (GL (A ⊕ Fin c) k), IsOpen V → u ∈ V → ∃ x ∈ Loc.N1 E M c', locHom ι e x ∈ V := by
  first | exact @GlobalTheory.VolBridge.exists_N1_local_hom_mem_open | exact GlobalTheory.VolBridge.exists_N1_local_hom_mem_open | (intros; apply GlobalTheory.VolBridge.exists_N1_local_hom_mem_open <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
namespace GlobalTheory.UnipLevelTopo
theorem isOpen_inf_isCompact : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {A : Type} [Fintype A] [DecidableEq A] {c : ℕ} (J : Subgroup (GL (A ⊕ Fin c) k)) (g : GL (A ⊕ Fin c) k), IsOpen (J : Set (GL (A ⊕ Fin c) k)) → IsCompact (J : Set (GL (A ⊕ Fin c) k)) → IsOpen ((((Cgrp J g).subgroupOf (N k A c 1)) ⊓ ((KO k (A ⊕ Fin c)).subgroupOf (N k A c 1)) : Subgroup (N k A c 1)) : Set (N k A c 1)) ∧ IsCompact (((Cgrp J g).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) ∧ IsCompact (((KO k (A ⊕ Fin c)).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) := by
  intro k _ _ _ _ A _ _ c J g hJo hJc
  obtain ⟨h1, h2⟩ := isOpen_isCompact_conj g hJo hJc
  have hemb : Topology.IsClosedEmbedding (Subtype.val : N k A c 1 → GL (A ⊕ Fin c) k) :=
    (GlobalTheory.RootEx.VolN.isClosed_N (k := k) (n := A) (c := c) 1).isClosedEmbedding_subtypeVal
  have eC : (((Cgrp J g).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) =
      Subtype.val ⁻¹' (J.comap (MulAut.conj g⁻¹).toMonoidHom : Set (GL (A ⊕ Fin c) k)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_preimage, Cgrp, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h => ⟨Subgroup.mem_sup_right x.2, h⟩⟩
  have eK : (((KO k (A ⊕ Fin c)).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) =
      Subtype.val ⁻¹' (KO k (A ⊕ Fin c) : Set (GL (A ⊕ Fin c) k)) := by
    ext x; simp [Subgroup.mem_subgroupOf]
  refine ⟨?_, ?_, ?_⟩
  · rw [Subgroup.coe_inf, eC, eK]
    exact (h1.inter GlobalTheory.SplitFlip.isOpen_KO).preimage continuous_subtype_val
  · rw [eC]; exact hemb.isCompact_preimage h2
  · rw [eK]; exact hemb.isCompact_preimage GlobalTheory.SplitFlip.isCompact_KO
end GlobalTheory.UnipLevelTopo
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.isOpen_mirabolicConj_inf_integralGL_unipotent : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {A : Type} [Fintype A] [DecidableEq A] {c : ℕ} (J : Subgroup (GL (A ⊕ Fin c) k)) (g : GL (A ⊕ Fin c) k), IsOpen (J : Set (GL (A ⊕ Fin c) k)) → IsCompact (J : Set (GL (A ⊕ Fin c) k)) → IsOpen ((((Cgrp J g).subgroupOf (N k A c 1)) ⊓ ((KO k (A ⊕ Fin c)).subgroupOf (N k A c 1)) : Subgroup (N k A c 1)) : Set (N k A c 1)) ∧ IsCompact (((Cgrp J g).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) ∧ IsCompact (((KO k (A ⊕ Fin c)).subgroupOf (N k A c 1) : Subgroup (N k A c 1)) : Set (N k A c 1)) := by
  first | exact @GlobalTheory.UnipLevelTopo.isOpen_inf_isCompact | exact GlobalTheory.UnipLevelTopo.isOpen_inf_isCompact | (intros; apply GlobalTheory.UnipLevelTopo.isOpen_inf_isCompact <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
namespace GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}
theorem mem_N1_iff_local_hom : ∀ {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}
    (e : A ⊕ Fin c ≃ Fin (M + c')), c' = c → (∀ i : Fin c, (e (Sum.inr i)).val = M + i.val) →
    ∀ x : Sp E (M + c') ≃ₗ[E] Sp E (M + c'), x ∈ Loc.N1 E M c' ↔ locHom ι e x ∈ N k A c 1 := by
  intro E k _ _ ι A _ _ M c c' e hcc he x
  subst hcc
  rw [Model.mem_N_iff, inN_iff ι e he]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact unip_of h1 h2
  · intro h
    have hN : locHom ι e x ∈ N k A c' 1 := Model.mem_N_iff.2 ((inN_iff ι e he x).2 h)
    have hinv : Unip x⁻¹ := by
      rw [← inN_iff ι e he, map_inv]
      exact Model.mem_N_iff.1 (inv_mem hN)
    exact ⟨⟨r1cond_of_unip h, r1cond_of_unip hinv⟩, fixX_of_unip h⟩
end GlobalTheory.UnipRead
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_N1_iff_locHom_mem_N_one : ∀ {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')), c' = c → (∀ i : Fin c, (e (Sum.inr i)).val = M + i.val) → ∀ x : Sp E (M + c') ≃ₗ[E] Sp E (M + c'), x ∈ Loc.N1 E M c' ↔ locHom ι e x ∈ N k A c 1 := by
  first | exact @GlobalTheory.UnipRead.mem_N1_iff_local_hom | exact GlobalTheory.UnipRead.mem_N1_iff_local_hom | (intros; apply GlobalTheory.UnipRead.mem_N1_iff_local_hom <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
namespace GlobalTheory.VolBridge
theorem prX_iff_locHom : ∀ {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val), (∀ x, x ∈ Loc.N1 E M c' ↔ locHom ι e x ∈ N k A c 1) → (∀ u ∈ N k A c 1, ∀ V : Set (GL (A ⊕ Fin c) k), IsOpen V → u ∈ V → ∃ x ∈ Loc.N1 E M c', locHom ι e x ∈ V) → ∀ (CE : Subgroup (Sp E (M + c') ≃ₗ[E] Sp E (M + c'))) (Ck : Subgroup (GL (A ⊕ Fin c) k)) (O : Set (GL (A ⊕ Fin c) k)), IsOpen O → (∀ z ∈ R k A c 1, z ∈ Ck ↔ z ∈ O) → Ck ≤ R k A c 1 → (∀ x, x ∈ CE ↔ locHom ι e x ∈ Ck) → ∀ y, y ∈ Loc.prX CE ↔ locHom ι (eX e hcc he) y ∈ prX Ck := by
  intro E k _ _ _ _ _ ι A _ _ M c c' e hcc he hN hdense CE Ck O hO hCkO hCkR hCE y
  constructor
  · rintro ⟨r, hr, hry⟩
    have hg : locHom ι e r ∈ Ck := (hCE r).1 hr
    obtain ⟨x', u, hu, hxu⟩ := GlobalTheory.RootEx.VolN.exists_of_mem_R (hCkR hg)
    have hu' := GlobalTheory.RootEx.Model.mem_N_iff.1 hu
    have hx' : x' = locHom ι (eX e hcc he) y := by
      ext a b
      rw [← locHom_inl_inl ι e hcc he r y hry a b, hxu, Units.val_mul, GlobalTheory.RootEx.VolN.val_embX, Matrix.mul_apply,
        Fintype.sum_sum_type]
      have h1 : ∀ a', u.val (Sum.inl a') (Sum.inl b) = if a' = b then 1 else 0 := fun a' => by
        rw [hu' (Sum.inl a') (Sum.inl b) le_rfl]
        simp [Matrix.one_apply]
      simp [h1]
    refine ⟨embX c x' * u * (embX c x')⁻¹, ?_, ?_⟩
    · have := GlobalTheory.RootEx.Model.conj_mem hu x'⁻¹
      simpa [map_inv, inv_inv] using this
    · rw [← hx']
      simpa [mul_assoc, ← hxu] using hg
  · rintro ⟨u, hu, huC⟩
    set x := locHom ι (eX e hcc he) y with hx
    have huO : u * embX c x ∈ O := (hCkO _ (hCkR huC)).1 huC
    have hV : IsOpen {v : GL (A ⊕ Fin c) k | v * embX c x ∈ O} := hO.preimage (continuous_mul_const _)
    obtain ⟨x₀, hx₀, hx₀V⟩ := hdense u hu _ hV huO
    refine ⟨x₀ * extX c' y, ?_, fun v => ?_⟩
    · rw [hCE, map_mul, locHom_extX ι e hcc he]
      have hR : locHom ι e x₀ * embX c x ∈ R k A c 1 :=
        mul_mem (Subgroup.mem_sup_right ((hN x₀).1 hx₀)) (Subgroup.mem_sup_left ⟨x, rfl⟩)
      exact (hCkO _ hR).2 hx₀V
    · show x₀ (extX c' y (Loc.inX E M c' v)) = _
      rw [extX_inX]
      exact (Subgroup.mem_inf.1 hx₀).2 (y v)
end GlobalTheory.VolBridge
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_mirabolicProjection_iff_colSpaceAutToLocalGL : ∀ {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ} (e : A ⊕ Fin c ≃ Fin (M + c')) (hcc : c' = c) (he : ∀ i : Fin c, (e (Sum.inr i)).val = M + i.val), (∀ x, x ∈ Loc.N1 E M c' ↔ locHom ι e x ∈ N k A c 1) → (∀ u ∈ N k A c 1, ∀ V : Set (GL (A ⊕ Fin c) k), IsOpen V → u ∈ V → ∃ x ∈ Loc.N1 E M c', locHom ι e x ∈ V) → ∀ (CE : Subgroup (Sp E (M + c') ≃ₗ[E] Sp E (M + c'))) (Ck : Subgroup (GL (A ⊕ Fin c) k)) (O : Set (GL (A ⊕ Fin c) k)), IsOpen O → (∀ z ∈ R k A c 1, z ∈ Ck ↔ z ∈ O) → Ck ≤ R k A c 1 → (∀ x, x ∈ CE ↔ locHom ι e x ∈ Ck) → ∀ y, y ∈ Loc.prX CE ↔ locHom ι (eX e hcc he) y ∈ prX Ck := by
  first | exact @GlobalTheory.VolBridge.prX_iff_locHom | exact GlobalTheory.VolBridge.prX_iff_locHom | (intros; apply GlobalTheory.VolBridge.prX_iff_locHom <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Plain
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
theorem inR_of_mem_R {g : GL (n ⊕ Fin c) k} (h : g ∈ GlobalTheory.RootEx.R k n c 1) : InR g.val := by
  let S : Subgroup (GL (n ⊕ Fin c) k) :=
    { carrier := {g | InR g.val ∧ InR (g⁻¹).val}
      one_mem' := by
        have : InR (1 : GL (n ⊕ Fin c) k).val := by simpa using inR_embX (c := c) (1 : GL n k)
        exact ⟨this, by rwa [inv_one]⟩
      mul_mem' := fun {a b} ha hb => ⟨inR_mul ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact inR_mul hb.2 ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have : GlobalTheory.RootEx.R k n c 1 ≤ S := by
    refine sup_le ?_ fun u hu => ⟨inR_of_inN (Model.mem_N_iff.1 hu), inR_of_inN (Model.mem_N_iff.1 (inv_mem hu))⟩
    rintro _ ⟨γ, rfl⟩
    exact ⟨inR_embX γ, by rw [← map_inv]; exact inR_embX _⟩
  exact (this h).1
end Plain
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Rat
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
theorem r1cond_iff {n c : ℕ} (γ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) :
    Loc.R1cond E n c γ ↔ ∀ l l' : Fin (n + c), ((n ≤ l.val ∧ l'.val ≤ l.val) ∨ l'.val = n) →
      γ (Pi.single l' 1) l = if l = l' then 1 else 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩ l l' h
    rcases h with ⟨ha, hb⟩ | ha
    · by_cases hl : l'.val < n
      · rw [if_neg (by rintro rfl; omega)]
        refine h1 0 (Pi.single l' 1) (fun m hm => ?_) l (by simpa using ha)
        rw [Pi.single_eq_of_ne]
        rintro rfl
        exact hm (by simpa using hl)
      · obtain ⟨i, hi⟩ : ∃ i, l'.val = n + i := ⟨l'.val - n, by omega⟩
        have := h3 i l (by simp only [Set.mem_setOf_eq]; omega)
        rw [← hi, eN_eq, Pi.sub_apply, sub_eq_zero] at this
        rw [this, Pi.single_apply]
    · rw [show Loc.eN E (n + c) n = Pi.single l' 1 from by rw [← eN_eq, ha]] at h2
      rw [h2, Pi.single_apply]
  · intro h
    refine ⟨fun i v hv l hl => ?_, ?_, fun i l hl => ?_⟩
    · rw [apply_sum]
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp only [Set.mem_setOf_eq] at hl
      by_cases h' : l'.val < n + i
      · rw [h l l' (Or.inl ⟨by omega, by omega⟩), if_neg (by rintro rfl; omega), zero_mul]
      · rw [hv l' h', mul_zero]
    · by_cases hn : n < n + c
      · have := eN_eq (E := E) (⟨n, hn⟩ : Fin (n + c))
        rw [show Loc.eN E (n + c) n = _ from this]
        funext l
        rw [h l _ (Or.inr rfl), Pi.single_apply]
      · rw [eN_eq_zero (by omega), map_zero]
    · simp only [Set.mem_setOf_eq] at hl
      have hn : n + i < n + c := by have := l.2; omega
      have := eN_eq (E := E) (⟨n + i, hn⟩ : Fin (n + c))
      rw [show Loc.eN E (n + c) (n + i) = _ from this, Pi.sub_apply, h l _ (Or.inl ⟨by omega, by simp only; omega⟩),
        Pi.single_apply, sub_self]
end Rat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Rat
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ}
theorem r1cond_iff_inR (hpos : ∀ a, pos a < n) {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e)
    (γ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) : Loc.R1cond E n c γ ↔ InR (toLoc ι e e γ.toLinearMap) := by
  have h1 : ∀ a, (e (.inl a)).val < n := fun a => by rw [he]; exact hpos a
  have h2 : ∀ i, (e (.inr i)).val = n + i.val := fun i => he _
  have key : ∀ a b, toLoc ι e e γ.toLinearMap a b = (1 : Matrix _ _ k) a b ↔
      γ (Pi.single (e b) 1) (e a) = if e a = e b then 1 else 0 := fun a b => by
    rw [← ι.injective.eq_iff, Matrix.one_apply]
    simp [toLoc, apply_ite ι]
  rw [r1cond_iff]
  constructor
  · intro h
    refine ⟨fun l s => ?_, fun r i hl => (key _ _).2 (h _ _ ?_)⟩
    · have := h1 s
      have := h2 l
      rw [(key _ _).2 (h _ _ (Or.inl ⟨by omega, by omega⟩))]
      simp
    · have := h2 i
      rcases r with r | r
      · simp only [RootEx.lev, Sum.elim_inl, Sum.elim_inr] at hl
        right; omega
      · simp only [RootEx.lev, Sum.elim_inr] at hl
        have := h2 r
        left; omega
  · intro h l l' hl
    obtain ⟨a, rfl⟩ := e.surjective l
    obtain ⟨b, rfl⟩ := e.surjective l'
    refine (key _ _).1 ?_
    rcases b with b | i
    · have := h1 b
      rcases a with a | a
      · have := h1 a; omega
      · rw [h.1]; simp
    · refine h.2 a i ?_
      have := h2 i
      rcases a with a | a
      · have := h1 a
        simp only [RootEx.lev, Sum.elim_inl, Sum.elim_inr]; omega
      · have := h2 a
        simp only [RootEx.lev, Sum.elim_inr]; omega
end Rat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Rat
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ}
theorem mem_rationalFirstParabolic_iff_localGL_mem_rootExchange (hpos : ∀ a, pos a < n) {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e)
    (γ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) : γ ∈ Loc.R1 E n c ↔ phi ι e γ ∈ GlobalTheory.RootEx.R k A c 1 := by
  refine ⟨fun h => mem_R_of_inR ((r1cond_iff_inR ι hpos he γ).1 h.1), fun h => ⟨(r1cond_iff_inR ι hpos he γ).2 (inR_of_mem_R h),
    (r1cond_iff_inR ι hpos he γ⁻¹).2 ?_⟩⟩
  have := inR_of_mem_R (inv_mem h)
  rwa [← map_inv] at this
end Rat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Dense
variable {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
  {B : Type} [Fintype B] [DecidableEq B]
theorem dc_iff (hι : DenseRange ι) {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ} (hpos : ∀ a, pos a < n)
    {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e) (J : Subgroup (GL (A ⊕ Fin c) k)) (hJ : KOne k _ ≤ J)
    (J₀ : Subgroup ((Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E))) (hJ₀ : ∀ γ, phi ι e γ ∈ J ↔ γ ∈ J₀)
    (γ γ' : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) :
    (∃ r ∈ Loc.R1 E n c, ∃ κ ∈ J₀, γ' = r * γ * κ) ↔ DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ) =
      DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ') := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨r, hr, κ, hκ, rfl⟩
    exact ⟨_, (mem_rationalFirstParabolic_iff_localGL_mem_rootExchange ι hpos he r).1 hr, _, (hJ₀ κ).2 hκ, by rw [map_mul, map_mul]⟩
  · rintro ⟨r, hr, κ, hκ, h⟩
    set g := phi ι e γ with hg
    have hU : IsOpen {M : Matrix (A ⊕ Fin c) (A ⊕ Fin c) k | MaxM ((g⁻¹).val * M * (r * g).val - 1)} := by
      simp only [MaxM, Set.setOf_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      exact IsOpen.preimage (f := fun M : Matrix (A ⊕ Fin c) (A ⊕ Fin c) k => ((g⁻¹).val * M * (r * g).val - 1) i j)
        (t := {z | valuation k z < 1}) (by fun_prop) (by simpa using (valuation k).isOpen_ball 1)
    obtain ⟨M₀, h1, h2⟩ := exists_approx ι hι (r⁻¹).val hU (by
      change MaxM _
      rw [← Units.val_mul, ← Units.val_mul, show g⁻¹ * r⁻¹ * (r * g) = 1 by group, Units.val_one, sub_self]
      exact maxM_zero)
    obtain ⟨u, hu, eu⟩ := exists_mem_KOne h1
    have ev : (g * u * (r * g)⁻¹).val = M₀.map ι := by
      rw [Units.val_mul, Units.val_mul, eu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    obtain ⟨ρ, hρ⟩ := exists_phi ι e M₀ _ ev
    have hi := inR_of_mem_R (inv_mem hr)
    have hρR : ρ ∈ Loc.R1 E n c := by
      rw [mem_rationalFirstParabolic_iff_localGL_mem_rootExchange ι hpos he, hρ]
      refine mem_R_of_inR ?_
      rw [ev]
      exact ⟨fun l s => by rw [h2 _ _ (by rw [hi.1]; simp)]; simp, fun a i hl => h2 _ _ (hi.2 a i hl)⟩
    refine ⟨ρ⁻¹, inv_mem hρR, γ⁻¹ * ρ * γ', (hJ₀ _).1 ?_, by group⟩
    rw [map_mul, map_mul, map_inv, hρ, h, ← hg, show g⁻¹ * (g * u * (r * g)⁻¹) * (r * g * κ) = u * κ by group]
    exact mul_mem (hJ hu) hκ
end Dense
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem mem_stabL_iff {N : ℕ} (L : Submodule (𝓞 E) (Sp E N)) (κ : Sp E N ≃ₗ[E] Sp E N) :
    κ ∈ stabL E N L ↔ (∀ v ∈ L, κ v ∈ L) ∧ ∀ v ∈ L, κ⁻¹ v ∈ L := by
  refine ⟨fun h => ⟨fun v hv => (h v).2 hv, fun v hv => ((inv_mem h : κ⁻¹ ∈ stabL E N L) v).2 hv⟩, fun h v => ⟨fun hv => ?_, h.1 v⟩⟩
  have := h.2 _ hv
  rwa [show κ⁻¹ (κ v) = v from LinearEquiv.symm_apply_apply κ v] at this
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem map_sclLat_iff (hq0 : (q : E) ≠ 0) {N : ℕ} (ex : ℕ → ℤ) (κ : Sp E N ≃ₗ[E] Sp E N) :
    (∀ v ∈ LocE.sclLat P q N ex, κ v ∈ LocE.sclLat P q N ex) ↔
      ∀ l l' : Fin N, IntAt P (κ (Pi.single l' 1) l * (q : E) ^ (ex l'.1 - ex l.1)) := by
  constructor
  · intro h l l'
    have h1 := h (((q : E) ^ ex l'.1) • (Pi.single l' (1 : E) : Sp E N)) (by
      rw [StabRef.mem_sclLat]
      intro l
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases h : l = l'
      · subst h
        rw [Pi.single_eq_same, mul_one, inv_mul_cancel₀ (zpow_ne_zero _ hq0)]
        simpa using IntAt.coe P 1
      · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
        exact StabRef.intAt_zero)
    have h2 := (StabRef.mem_sclLat _ _).1 h1 l
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at h2
    convert h2 using 1
    rw [zpow_sub₀ hq0]
    ring
  · intro hκ v hv
    rw [StabRef.mem_sclLat] at hv ⊢
    intro l
    rw [apply_sum κ v l, Finset.mul_sum]
    refine StabRef.intAt_sum _ _ fun l' _ => ?_
    convert (hκ l l').mul (hv l') using 1
    rw [zpow_sub₀ hq0]
    have h1 : (q : E) ^ ex l'.1 ≠ 0 := zpow_ne_zero _ hq0
    field_simp
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem par_iff (hq0 : (q : E) ≠ 0) (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    Par P q kj n c κ ↔ (∀ v ∈ stdAt E (n + c) P, κ v ∈ stdAt E (n + c) P) ∧
      ∀ v ∈ LocE.parL P q kj n c, κ v ∈ LocE.parL P q kj n c := by
  rw [stdAt_eq (q := q), LocE.parL, map_sclLat_iff hq0, map_sclLat_iff hq0, Par]
  simp only [Pi.zero_apply, sub_self, zpow_zero, mul_one]
  refine and_congr_right fun h => ⟨fun h' l l' => ?_, fun h' l l' h1 h2 => ?_⟩
  · split_ifs with h1 h2 h2
    · simpa using h l l'
    · simpa using (h l l').mul (IntAt.coe P (q : 𝓞 E))
    · simpa [div_eq_mul_inv] using h' l l' h2 h1
    · simpa using h l l'
  · have := h' l l'
    rw [if_pos h1, if_neg h2] at this
    simpa [div_eq_mul_inv] using this
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem mem_JQ_iff [StarRing E] (hq0 : (q : E) ≠ 0) (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    κ ∈ LocE.JQ P q kj n c ↔ Par P q kj n c κ ∧ Par P q kj n c κ⁻¹ := by
  rw [LocE.JQ, Subgroup.mem_inf, mem_stabL_iff, mem_stabL_iff, par_iff hq0, par_iff hq0]
  tauto
end Lat
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Level
variable {E k : Type} [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} {κ τ j c s n : ℕ}
theorem par_iff_mat (hc : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (h : j + c = s + 1) (hn : n = κ + j * (τ + 1))
    {e : XIx (Fin κ) (Fin τ) j ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos xPos n) e) (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    Par P q (κ + j) n c γ ↔ IntM ((reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ)).val ∧
      MaxM ((reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ)).val.toBlocks₂₁ := by
  set o := stdOrd (Fin κ) (Fin τ) j c h
  have hv : ∀ x y, ((reGL o).symm (phi ι e γ)).val x y = ι (γ (Pi.single (e (o y)) 1) (e (o x))) := fun _ _ => rfl
  refine and_congr ⟨fun H x y => (hc.int _).2 (H _ _), fun H l l' => ?_⟩ ⟨fun H x y => ?_, fun H l l' h1 h2 => ?_⟩
  · obtain ⟨x, rfl⟩ := (o.trans e).surjective l
    obtain ⟨y, rfl⟩ := (o.trans e).surjective l'
    exact (hc.int _).1 (H x y)
  · refine (GlobalTheory.SymBridge.ComplRes.v_div_q hc hu _).2 (H (e (o (.inr x))) (e (o (.inl y))) ?_ ?_)
    · rw [he, pos_stdOrd h hn]; rfl
    · rw [he, pos_stdOrd h hn]; simp
  · obtain ⟨x, rfl⟩ := (o.trans e).surjective l
    obtain ⟨y, rfl⟩ := (o.trans e).surjective l'
    rw [Equiv.trans_apply, he, pos_stdOrd h hn] at h1 h2
    rcases x with x | x
    · simp at h1
    rcases y with y | y
    · exact (GlobalTheory.SymBridge.ComplRes.v_div_q hc hu _).1 (H x y)
    · simp at h2
end Level
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Level
variable {E k : Type} [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} {κ τ j c s n : ℕ}
theorem mem_par_iff (hc : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (h : j + c = s + 1) (hn : n = κ + j * (τ + 1))
    {e : XIx (Fin κ) (Fin τ) j ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos xPos n) e) {δ : kˣ →* ℂˣ} (hδ : IsTame δ)
    (γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) :
    (reGL (stdOrd (Fin κ) (Fin τ) j c h)).symm (phi ι e γ) ∈ (parahoric _ (Fin j × Fin τ) δ hδ).J ↔
      γ ∈ LocE.JQ P q (κ + j) n c := by
  rw [mem_JQ_iff (GlobalTheory.SymBridge.ComplRes.q_ne_zero hc), par_iff_mat hc hu h hn he, par_iff_mat hc hu h hn he, map_inv, map_inv]
  constructor
  · intro H
    have H1 := mem_parahoric.1 H
    have H2 := mem_parahoric.1 (inv_mem H)
    exact ⟨⟨intM_of_mem_KO H1.1, H1.2⟩, intM_of_mem_KO H2.1, H2.2⟩
  · intro H
    exact mem_parahoric.2 ⟨mem_KO.2 ⟨H.1.1, H.2.1⟩, H.1.2⟩
end Level
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
theorem levelAgree : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (W : TwData k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → cst.Ok → AtTwist (R := R) sel mu cst σ₀ P ι s W → LevelAgree Ch sel mu cst σ₀ P ι s W := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s W _ _ ν _ _ hA j c h γ g hg
  have hc : c = cOf R j := by have := hA.steps; unfold cOf; omega
  subst hc
  obtain ⟨e, he, hg⟩ := hg
  obtain rfl : g = phi ι e γ := Units.ext hg
  have hn : R.N j = R.k + j * (R.t + 1) := rfl
  set o := stdOrd (Fin R.k) (Fin R.t) j (cOf R j) h with ho
  have hconj : ∀ g : GL _ k, (plainFrame (k := k) o).conj.symm g = (reGL o).symm g := fun g => by
    rw [MulEquiv.symm_apply_eq, LatFrame.conj_apply, show (plainFrame (k := k) o).bas = 1 from rfl,
      show (plainFrame (k := k) o).ord = o from rfl, MulEquiv.apply_symm_apply]
    simp
  have hJ : ∀ g, g ∈ ((W.T s R).lev j (cOf R j) h).J ↔ (reGL o).symm g ∈ (parahoric _ (Fin j × Fin R.t) W.δ W.tame).J :=
    fun g => by rw [← hconj]; rfl
  have hmem : ∀ γ : AutY X R j, phi ι e γ ∈ ((W.T s R).lev j (cOf R j) h).J ↔ γ ∈ Jat (Pr := Pr) cst.sharp j P.1 := fun γ => by
    rw [hJ, Jat, if_neg hA.nmem]
    exact mem_par_iff hA.compl W.unif h hn he W.tame γ
  refine ⟨hmem γ, fun hg' => ?_, fun _ γ' g' hg' => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_parahoric.1 ((hJ _).1 hg')
    obtain ⟨-, D, hD, eD⟩ := exists_diag_blocks h1 h2
    have e1 : ((W.T s R).lev j (cOf R j) h).lam ⟨_, hg'⟩ = W.δ (Matrix.GeneralLinearGroup.det D) :=
      parahoric_lam (δ := W.δ) (hδ := W.tame) ⟨(plainFrame (k := k) o).conj.symm (phi ι e γ), hg'⟩ D
        (eD.trans (by rw [← hconj]))
    have e2 := det_block (ι := ι) h hn he γ
    rw [← eD, ← Matrix.GeneralLinearGroup.val_det_apply] at e2
    have hv := valuation_det_of_mem_KO hD
    rw [e2] at hv
    have hi := GlobalTheory.SymBridge.ComplRes.intAt_of_v hA.compl hv.le
    rw [e1, hA.del _ _ hi ((GlobalTheory.SymBridge.ComplRes.v_eq_one_iff_red hA.compl W.unif hi).1 hv) e2, lamRow, if_neg hA.nmem,
      LocE.lamQB, map_inv₀]
  · obtain ⟨e', he', hg'⟩ := hg'
    obtain rfl : e' = e := Equiv.ext fun a => Fin.ext ((he' a).trans (he a).symm)
    obtain rfl : g' = phi ι e' γ' := Units.ext hg'
    exact dc_iff ι hA.compl.dense (fun a => GlobalTheory.SymBridge.Coords.xPos_lt a) he _
      (fun u hu => (hJ u).2 (((parahoric _ (Fin j × Fin R.t) W.δ W.tame).reindex o).KOne_le hu)) _ hmem γ γ'
end GlobalTheory.TwBridge.Lev
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.parahoricLevels_characters_doubleCosets_agree_rational : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (W : TwData k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → cst.Ok → AtTwist (R := R) sel mu cst σ₀ P ι s W → LevelAgree Ch sel mu cst σ₀ P ι s W := by
  first | exact @GlobalTheory.TwBridge.Lev.levelAgree | exact GlobalTheory.TwBridge.Lev.levelAgree | (intros; apply GlobalTheory.TwBridge.Lev.levelAgree <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
namespace GlobalTheory.VolBridge
theorem vol_agree : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (W : TwData k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → cst.Ok → AtTwist (R := R) sel mu cst σ₀ P ι s W → VolAgree (R := R) sel mu cst σ₀ P ι s W ν := by
  intro X Pr R Ch sel S₀ mu cst σ₀ P k _ _ _ _ ι s W _ _ ν hν hok hat
  have hLev := GlobalTheory.T.parahoricLevels_characters_doubleCosets_agree_rational X Pr R Ch sel S₀ mu cst σ₀ P k ι s W ν hν hok hat
  haveI : ν.IsAddHaarMeasure := hν.1
  intro j c h γ g hg
  obtain ⟨e, he, hge⟩ := hg
  have hcc : cOf R j = c + 1 := by unfold cOf; have := hat.steps; omega
  have heR : ∀ i : Fin (c + 1), (e (Sum.inr i)).val = R.N j + i.val := fun i => he (Sum.inr i)
  have hgφ : g = GlobalTheory.VolBridge.locHom ι e γ := Units.ext hge
  have hreg : (W.T s R).Regular := Chain.ofTwist_regular _ _ _ _ _
  obtain ⟨hJo, hJc, -⟩ := hreg.2.2 j (c + 1) h
  set J := ((W.T s R).lev j (c + 1) h).J with hJdef
  set φ := GlobalTheory.VolBridge.locHom ι e with hφ
  have hcompl := hat.compl

  have hIsGL : ∀ x : AutY X R j, IsGL ι (γ⁻¹ * x * γ) (g⁻¹ * φ x * g) := by
    intro x
    refine ⟨e, he, ?_⟩
    rw [hgφ, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have hC : ∀ x : AutY X R j, x ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) γ ↔ φ x ∈ Cgrp J g := by
    intro x
    rw [mem_Cgrp, ← GlobalTheory.T.mem_R1_iff_local_hom ι e hcc heR x, (hLev j (c + 1) h _ _ (hIsGL x)).1]
    simp [Loc.Cbe, Subgroup.mem_comap, MulAut.conj_apply]
  have hN1 := GlobalTheory.T.mem_N1_iff_locHom_mem_N_one ι e hcc heR
  have hlam : lamYat (Pr := Pr) (R := R) j P.1 = stdAt X.E _ P.1 := by
    ext v
    simp only [lamYat, if_neg hat.nmem, LocE.lamY, LocE.sclLat, Submodule.mem_comap]
    congr! 1
    funext l
    simp [LocE.scE]
  have hKO : ∀ x : AutY X R j, x ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P.1) ↔ φ x ∈ KO k _ := by
    intro x
    rw [hlam]
    exact GlobalTheory.T.mem_stabLocalizedStdLattice_iff_integralGL P.1 ι hcompl.int e x
  have hdN := GlobalTheory.T.exists_N1_locHom_mem_open ι hcompl.dense e hcc heR
  refine ⟨?_, ?_⟩
  ·
    have hH := GlobalTheory.RootEx.VolN.volN_haar_and_modulus k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 le_rfl (by omega) ν
    haveI := hH.2.2.1
    obtain ⟨ho, hAc, hBc⟩ := GlobalTheory.T.isOpen_mirabolicConj_inf_integralGL_unipotent J g hJo hJc
    have hst : stabLat (1 : GL (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) k) = KO k _ := by
      ext z; simp [stabLat, Subgroup.mem_comap]
    have hvol : volNat ν 1 (Cgrp J g) =
        (volN ν _ (c + 1) 1 ((Cgrp J g).subgroupOf (N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1) :
          Set (N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1))).toReal /
        (volN ν _ (c + 1) 1 ((KO k (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1))).subgroupOf (N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1) :
          Set (N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1))).toReal := by
      rw [volNat, hst]
    rw [hvol, GlobalTheory.T.haar_volume_ratio_compact_eq_relIndex_ratio _ _ _ ho hAc hBc]
    set K := Cgrp J g ⊓ N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 with hKdef
    set U := KO k (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) ⊓ N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 with hUdef
    have hA : (Cgrp J g).subgroupOf (N k _ (c + 1) 1) = K.subgroupOf (N k _ (c + 1) 1) :=
      (Subgroup.inf_subgroupOf_right _ _).symm
    have hB : (KO k _).subgroupOf (N k _ (c + 1) 1) = U.subgroupOf (N k _ (c + 1) 1) :=
      (Subgroup.inf_subgroupOf_right _ _).symm
    rw [hA, hB, Subgroup.relIndex_subgroupOf inf_le_right, Subgroup.relIndex_subgroupOf inf_le_right]
    have hKc : K.comap φ = Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) γ ⊓ Loc.N1 X.E (R.N j) (cOf R j) := by
      ext x
      show φ x ∈ Cgrp J g ⊓ N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 ↔ _
      rw [Subgroup.mem_inf, Subgroup.mem_inf, hC, hN1]
    have hUc : U.comap φ = Loc.N1 X.E (R.N j) (cOf R j) ⊓ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P.1) := by
      ext x
      show φ x ∈ KO k (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) ⊓ N k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 ↔ _
      rw [Subgroup.mem_inf, Subgroup.mem_inf, hKO, hN1]; exact And.comm
    have hden : ∀ z, z ∈ K ∨ z ∈ U → ∃ x, (φ x)⁻¹ * z ∈ K ⊓ U := by
      intro z hz
      have hzN : z ∈ N k _ (c + 1) 1 := by rcases hz with hz | hz; exacts [hz.2, hz.2]
      have hO1 : IsOpen {w : GL (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) k | g⁻¹ * w * g ∈ J} :=
        hJo.preimage (by fun_prop)
      have hO' := hO1.inter (GlobalTheory.SplitFlip.isOpen_KO (k := k) (n := XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)))
      have hV : IsOpen {v : GL (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) k | v⁻¹ * z ∈ ({w | g⁻¹ * w * g ∈ J} ∩
          (KO k (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) : Set (GL (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) k)))} :=
        hO'.preimage (by fun_prop)
      obtain ⟨x, hx, hxV⟩ := hdN z hzN _ hV (by simp [J.one_mem, one_mem])
      refine ⟨x, ?_⟩
      have hxN := (hN1 x).1 hx
      have hm : (φ x)⁻¹ * z ∈ N k _ (c + 1) 1 := mul_mem (inv_mem hxN) hzN
      have hmR : (φ x)⁻¹ * z ∈ GlobalTheory.RootEx.R k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 := by unfold GlobalTheory.RootEx.R; exact Subgroup.mem_sup_right hm
      exact ⟨⟨mem_Cgrp.2 ⟨hmR, hxV.1⟩, hm⟩, hxV.2, hm⟩
    have h1 := GlobalTheory.VolBridge.relIndex_comap_of_dense_image φ K U (fun z hz => hden z (Or.inr hz))
    have h2 := GlobalTheory.VolBridge.relIndex_comap_of_dense_image φ U K (fun z hz => by
      obtain ⟨x, hx⟩ := hden z (Or.inl hz); exact ⟨x, by rwa [inf_comm]⟩)
    rw [hKc, hUc] at h1 h2
    rw [← h1, ← h2]
    simp [Loc.volN, map_div₀, map_natCast]
  · intro hle m hm hm1
    haveI := hm
    set e' := GlobalTheory.VolBridge.eX e hcc heR with he'
    set φ' := GlobalTheory.VolBridge.locHom ι e' with hφ'
    have hOo : IsOpen {w : GL (XIx (Fin R.k) (Fin R.t) j ⊕ Fin (c + 1)) k | g⁻¹ * w * g ∈ J} :=
      hJo.preimage (by fun_prop)
    have hOR : ∀ z ∈ GlobalTheory.RootEx.R k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1, z ∈ Cgrp J g ↔ z ∈ {w | g⁻¹ * w * g ∈ J} := fun z hz => by
      simp [mem_Cgrp, hz]
    have hCR : Cgrp J g ≤ GlobalTheory.RootEx.R k (XIx (Fin R.k) (Fin R.t) j) (c + 1) 1 := fun z hz => (mem_Cgrp.1 hz).1
    have hP : ∀ y, y ∈ prCat (Pr := Pr) cst.sharp j P.1 γ ↔ φ' y ∈ prX (Cgrp J g) :=
      GlobalTheory.T.mem_mirabolicProjection_iff_colSpaceAutToLocalGL ι e hcc heR hN1 hdN _ _ _ hOo hOR hCR hC
    have hG : ∀ y, y ∈ GLint X.E (R.N j) P.1 ↔ φ' y ∈ KO k _ := fun y =>
      GlobalTheory.T.mem_stabLocalizedStdLattice_iff_integralGL P.1 ι hcompl.int e' y
    have hpo : IsOpen (prX (Cgrp J g) : Set (GL (XIx (Fin R.k) (Fin R.t) j) k)) :=
      GlobalTheory.T.isOpen_mirabolicProjectionToGL _ _ hOo (by simp [J.one_mem]) (fun z hz hzO => (hOR z hz).2 hzO)
    have hden : ∀ z, z ∈ prX (Cgrp J g) ∨ z ∈ KO k _ → ∃ y, (φ' y)⁻¹ * z ∈ prX (Cgrp J g) ⊓ KO k _ := by
      intro z _
      have hV : IsOpen {v : GL (XIx (Fin R.k) (Fin R.t) j) k | v⁻¹ * z ∈ ((prX (Cgrp J g) ⊓ KO k _ : Subgroup _) : Set _)} :=
        (hpo.inter GlobalTheory.SplitFlip.isOpen_KO).preimage (by fun_prop)
      obtain ⟨y, hy⟩ := GlobalTheory.T.exists_colSpaceAutToLocalGL_mem_open_dense ι hcompl.dense e' z _ hV (by simp [one_mem])
      exact ⟨y, hy⟩
    have hle' : prX (Cgrp J g) ≤ KO k _ := by
      intro z hz
      obtain ⟨y, hy1, hy2⟩ := hden z (Or.inl hz)
      have hyC : φ' y ∈ prX (Cgrp J g) := by
        have := mul_mem hz (inv_mem hy1); simpa using this
      have hyK : φ' y ∈ KO k _ := (hG y).1 (hle ((hP y).2 hyC))
      have := mul_mem hyK hy2; simpa using this
    have hidx := GlobalTheory.VolBridge.relIndex_comap_of_dense_image φ' (prX (Cgrp J g)) (KO k _)
      (fun z hz => hden z (Or.inr hz))
    have hc1 : (prX (Cgrp J g)).comap φ' = prCat (Pr := Pr) cst.sharp j P.1 γ := by ext y; exact (hP y).symm
    have hc2 : (KO k _).comap φ' = GLint X.E (R.N j) P.1 := by ext y; exact (hG y).symm
    rw [hc1, hc2] at hidx
    rw [hidx]
    exact GlobalTheory.T.haar_open_subgroup_volume_inv_eq_relIndex m _ _ hle' hpo GlobalTheory.SplitFlip.isCompact_KO hm1
end GlobalTheory.VolBridge
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : X.E →+* k) (s : ℕ) (W : TwData k) [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → cst.Ok → AtTwist (R := R) sel mu cst σ₀ P ι s W → VolAgree (R := R) sel mu cst σ₀ P ι s W ν := by
  first | exact @GlobalTheory.VolBridge.vol_agree | exact GlobalTheory.VolBridge.vol_agree | (intros; apply GlobalTheory.VolBridge.vol_agree <;> assumption)
