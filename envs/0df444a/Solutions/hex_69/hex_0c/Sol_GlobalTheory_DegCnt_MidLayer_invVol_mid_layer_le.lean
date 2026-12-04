-- Prove2me | solution 1 for GlobalTheory.DegCnt.MidLayer.invVol_mid_layer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:26.09649+00:00
-- url     : https://prove2.me/submissions/d3225908-8888-47d6-920d-2fbd5e26a08a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
import Theorems.hex_bc.hex_0e.Thm_GlobalTheory_DegCnt_MidLayer_invVol_le_prod
import Theorems.hex_f5.hex_75.Thm_GlobalTheory_DegCnt_MidLayer_prod_le_relIndex
import Theorems.hex_44.hex_4f.Thm_GlobalTheory_DegCnt_MidLayer_relIndex_le_of_map
import Theorems.hex_f2.hex_42.Thm_GlobalTheory_DegCnt_MidLayer_smul_mem_prodGrp
import Theorems.hex_31.hex_ae.Thm_GlobalTheory_DegCnt_MidLayer_relIndex_prodGrp_le
import Theorems.hex_4f.hex_0e.Thm_GlobalTheory_DegCnt_MidLayer_ipow_fg
import Theorems.hex_70.hex_c0.Thm_GlobalTheory_DegCnt_MidLayer_one_mem_ipow_mul
import Theorems.hex_82.hex_b4.Thm_GlobalTheory_DegCnt_MidLayer_sub_mem_wSp
import Theorems.hex_b9.hex_54.Thm_GlobalTheory_DegCnt_MidLayer_row_mul
import Theorems.hex_7e.hex_da.Thm_GlobalTheory_DegCnt_MidLayer_mem_ZI_of_row
import Theorems.hex_e6.hex_c8.Thm_GlobalTheory_DegCnt_MidLayer_row_eq_zero
import Theorems.hex_58.hex_ed.Thm_GlobalTheory_DegCnt_MidLayer_mem_innerLattice_of_referenceLattice_trace
import Theorems.hex_8d.hex_87.Thm_GlobalTheory_DegCnt_MidLayer_exists_eichler
import Theorems.hex_99.hex_31.Thm_GlobalTheory_DegCnt_MidLayer_ist_orth_Xa
import Theorems.hex_ee.hex_a1.Thm_GlobalTheory_DegCnt_MidLayer_exists_lead
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_DegCnt_Compl_key
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_DegCnt_FixIdx_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_DegCnt_InnerIndex_main
import Theorems.hex_32.hex_88.Thm_GlobalTheory_DegCnt_InnerLat_ipow_fg
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_DegCnt_PrimPerp_main
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_DegCnt_SplitIdx_main
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_T_flagPairDefiniteThetaLattice_le_fixed_index_bound
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_T_normal_form_terminal_determinant
import Theorems.hex_6b.hex_1f.Thm_P2M_GlobalTheory_T_exists_integer_add_star_eq_one_of_isCMUnram__d0b11c5418aa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
namespace GlobalTheory.DegCnt.MidLayer
section Lattice
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end Lattice
section Ideals
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K]
end Ideals
section Geometry
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
private theorem exists_ne_zero_smul_mem_of_mem_span' {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (hc : IsCompl N.Wt N.Pi) (hw : wSp N.F N.F' = N.Wt ⊔ II N.F N.F')
    (hn : N.Wn = N.Wt ⊔ Submodule.span K {N.F.z}) (hP : N.Pi = V0 N.F N.F' ⊔ N.Ist)
    (huP : uPerp N.F N.F' = N.Wn ⊔ II N.F N.F')
    {Λ : Submodule (𝓞 K) V} (hz : N.F.z ∈ Λ ⊔ rs (𝓞 K) N.F.X)
    {s : V ≃ₗ[K] V} (hs : s ∈ N.Gam (N.Ref (latL N.F N.F' Λ)) ⊓ N.R1) (a : Fin r) (ha : N.j ≤ a.val) :
    ∃ y ∈ prodGrp (N.aa a).toAddSubgroup (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup,
      s (N.ist a) - N.ist a - y ∈ II N.F N.F' := by
  have hsR1 : s ∈ N.R1 := (Subgroup.mem_inf.1 hs).2
  have hst : s • N.Ref (latL N.F N.F' Λ) = N.Ref (latL N.F N.F' Λ) := by
    have h := (Subgroup.mem_inf.1 hs).1
    simp only [NF.Gam, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at h
    exact h.2
  have hII : ∀ x ∈ II N.F N.F', x ∈ flagPairDefinitePartLattice N.F N.F' Λ := by
    intro x hx
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · show x ∈ uPerp N.F N.F'
      rw [huP]; exact Submodule.mem_sup_right hx
    · have hx1 : x ∈ N.F.X := by unfold II at hx; exact (Submodule.mem_inf.1 hx).1
      exact Submodule.mem_sup_right hx1
    · show x ∈ wSp N.F N.F'
      rw [hw]; exact Submodule.mem_sup_right hx
  have key : ∀ q ∈ ipow N.𝔡 ((r : ℤ) - a.val), q • (s (N.ist a) - N.ist a) ∈ flagPairDefinitePartLattice N.F N.F' Λ := by
    intro q hq
    have h1 : q • N.ist a ∈ N.Ref (latL N.F N.F' Λ) := by
      unfold NF.Ref NF.P0
      refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
      refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ?_)
      exact Submodule.mem_map.2 ⟨q, hq, rfl⟩
    have h2 : s (q • N.ist a) ∈ N.Ref (latL N.F N.F' Λ) := by
      have h3 := Submodule.smul_mem_pointwise_smul (q • N.ist a) s _ h1
      rw [hst] at h3
      exact h3
    have h4 : q • (s (N.ist a) - N.ist a) = s (q • N.ist a) - q • N.ist a := by
      rw [map_smul, smul_sub]
    rw [h4]
    exact mem_innerLattice_of_referenceLattice_trace N hc hw hn hP hz (sub_mem h2 h1) (sub_mem_wSp N hsR1 _)
  have main : ∀ u ∈ ipow N.𝔡 (-((r : ℤ) - a.val)) * ipow N.𝔡 ((r : ℤ) - a.val),
      ∃ y ∈ prodGrp (N.aa a).toAddSubgroup (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup,
        u • (s (N.ist a) - N.ist a) - y ∈ II N.F N.F' := by
    intro u hu
    refine Submodule.mul_induction_on (C := fun u => ∃ y ∈ prodGrp (N.aa a).toAddSubgroup
      (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup, u • (s (N.ist a) - N.ist a) - y ∈ II N.F N.F') hu ?_ ?_
    · intro p hp q hq
      have hq' := key q hq
      have hwsp : q • (s (N.ist a) - N.ist a) ∈ N.Wt ⊔ II N.F N.F' := by
        rw [← hw]
        exact (Submodule.mem_inf.1 (show _ ∈ latL N.F N.F' Λ ⊓ rs (𝓞 K) (wSp N.F N.F') from hq')).2
      obtain ⟨w1, hw1, i1, hi1, hsum⟩ := Submodule.mem_sup.1 hwsp
      refine ⟨p • w1, smul_mem_prodGrp hp ?_, ?_⟩
      · show w1 ∈ flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt
        refine Submodule.mem_inf.2 ⟨?_, hw1⟩
        have h5 : w1 = q • (s (N.ist a) - N.ist a) - i1 := by rw [← hsum, add_sub_cancel_right]
        rw [h5]; exact sub_mem hq' (hII i1 hi1)
      · have h6 : (p * q) • (s (N.ist a) - N.ist a) - p • w1 = p • i1 := by
          rw [mul_smul, ← smul_sub, ← hsum, add_sub_cancel_left]
        rw [h6]; exact (II N.F N.F').smul_mem p hi1
    · rintro x y ⟨y1, hy1, h1⟩ ⟨y2, hy2, h2⟩
      refine ⟨y1 + y2, add_mem hy1 hy2, ?_⟩
      have h7 : (x + y) • (s (N.ist a) - N.ist a) - (y1 + y2) =
          (x • (s (N.ist a) - N.ist a) - y1) + (y • (s (N.ist a) - N.ist a) - y2) := by
        rw [add_smul]; abel
      rw [h7]; exact add_mem h1 h2
  obtain ⟨y, hy, hy'⟩ := main 1 (one_mem_ipow_mul N.𝔡_ne _)
  rw [one_smul] at hy'
  exact ⟨y, hy, hy'⟩
private theorem main_lemma_2 {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
    (N : NF H r) (g : ℕ) (Λ : Submodule (𝓞 K) V) (hlift : IsLift N.F N.F' N.Wt) (hS : N.Split Λ)
    (hT : latTh N.F N.F' Λ ≤ latLa N.F N.F' Λ (g : 𝓞 K)) (hg0 : 0 < N.gI g Λ) (hi0 : 0 < N.iI g Λ) :
    (Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup.relIndex (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup ≠ 0 ∧
    (Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup.relIndex (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup ≤
      N.gI g Λ * N.iI g Λ := by
  have hS' : latTh N.F N.F' Λ = (Λ ⊓ rs (𝓞 K) N.Wt) ⊔ rs (𝓞 K) (II N.F N.F') := hS
  have hLa : (latLa N.F N.F' Λ (g : 𝓞 K)).toAddSubgroup ≤ (flagPairDefinitePartLattice N.F N.F' Λ).toAddSubgroup := by
    intro x hx
    have hx' : (x, x) ∈ iotaGraph N.F N.F' Λ (g : 𝓞 K) := hx
    unfold iotaGraph at hx'
    exact (Submodule.mem_prod.1 (Submodule.mem_inf.1 hx').1).2
  have hT' : (latTh N.F N.F' Λ).toAddSubgroup ≤ (latLa N.F N.F' Λ (g : 𝓞 K)).toAddSubgroup := hT
  have hprod : (latTh N.F N.F' Λ).toAddSubgroup.relIndex (flagPairDefinitePartLattice N.F N.F' Λ).toAddSubgroup =
      N.gI g Λ * N.iI g Λ := by
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ hT' hLa, mul_comm]; rfl
  have hM : (Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup =
      (latTh N.F N.F' Λ).toAddSubgroup ⊓ (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_inf, Submodule.mem_toAddSubgroup, Submodule.mem_inf]
    constructor
    · rintro ⟨hxΛ, hxW⟩
      have hxT : x ∈ latTh N.F N.F' Λ := by
        rw [hS']; exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hxΛ, hxW⟩)
      exact ⟨hxT, hLa (hT' hxT), hxW⟩
    · rintro ⟨hxT, -, hxW⟩
      rw [hS'] at hxT
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hxT
      have hzW : z ∈ N.Wt := by
        have h8 : z = x - y := by rw [← hyz, add_sub_cancel_left]
        rw [h8]; exact sub_mem hxW (Submodule.mem_inf.1 hy).2
      have hz0 : z = 0 := by
        have h9 : z ∈ N.Wt ⊓ II N.F N.F' := Submodule.mem_inf.2 ⟨hzW, hz⟩
        rw [hlift.2.1] at h9; exact (Submodule.mem_bot K).1 h9
      rw [← hyz, hz0, add_zero]; exact Submodule.mem_inf.1 hy
  have hne : (latTh N.F N.F' Λ).toAddSubgroup.relIndex (flagPairDefinitePartLattice N.F N.F' Λ).toAddSubgroup ≠ 0 := by
    rw [hprod]; exact Nat.pos_iff_ne_zero.1 (Nat.mul_pos hg0 hi0)
  have hle : (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup ≤ (flagPairDefinitePartLattice N.F N.F' Λ).toAddSubgroup :=
    fun x hx => (Submodule.mem_inf.1 hx).1
  rw [hM, AddSubgroup.inf_relIndex_right]
  refine ⟨fun h0 => hne (AddSubgroup.relIndex_eq_zero_of_le_right hle h0), ?_⟩
  rw [← hprod]
  exact AddSubgroup.relIndex_le_of_le_right hle hne
end Geometry
end GlobalTheory.DegCnt.MidLayer
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
namespace GlobalTheory.DegCnt.MidLayer
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → N.Split Λ → GlobalTheory.HL.invVol ((N.Gam (N.Ref (latL N.F N.F' Λ)) ⊓ N.R1) ⊔ N.ZI) ((N.Gam Λ ⊓ N.R1) ⊔ N.ZI) ≤ (N.bI Λ : ℝ) ^ Module.finrank K N.Wt * ((N.gI g Λ : ℝ) * N.iI g Λ) ^ (r - N.j) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hterm hS
  classical
  obtain ⟨-, hlift, hc, -, hn, huP, hw, -, -, -, -, hP⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  obtain ⟨hb0, -, -, -⟩ := GlobalTheory.T.normal_form_terminal_determinant K V H hK r N g Λ hg hterm
  obtain ⟨hT, hg0, hi0, -, -, -, -, -⟩ := GlobalTheory.T.flagPairDefiniteThetaLattice_le_fixed_index_bound K V H hK r N g Λ hg hterm
  obtain ⟨w₀, hw₀⟩ := GlobalTheory.T.exists_integer_add_star_eq_one_of_isCMUnram' K hK
  obtain ⟨hU, hF, -⟩ := hterm.1
  have hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := by
    intro x hx y hy
    have hx' : x ∈ dual H Λ := by rw [hU.2]; exact hx
    exact ((mem_dual_iff H Λ x).1 hx').2 y hy
  have hz : N.F.z ∈ Λ ⊔ rs (𝓞 K) N.F.X := by
    have h1 : (1 : K) ∈ lead N.F Λ (Fin.last r) := by
      rw [hF.2]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
    have h3 : (1 : K) • N.F.e (Fin.last r) ∈ Λ ⊔ rs (𝓞 K) (N.F.Xa r) := Submodule.mem_comap.1 h1
    rw [one_smul] at h3
    exact h3
  set S : Finset (Fin r) := Finset.univ.filter (fun a : Fin r => N.j ≤ a.val) with hSdef
  have hmemS : ∀ a, a ∈ S ↔ N.j ≤ a.val := by intro a; simp [hSdef]
  have hZR : N.ZI ≤ N.R1 := by unfold NF.ZI; exact inf_le_left
  let Ag : Subgroup (V ≃ₗ[K] V) := (N.Gam (N.Ref (latL N.F N.F' Λ)) ⊓ N.R1) ⊔ N.ZI
  let Bg : Subgroup (V ≃ₗ[K] V) := (N.Gam Λ ⊓ N.R1) ⊔ N.ZI
  have hAR : Ag ≤ N.R1 := sup_le inf_le_right hZR
  have hBR : Bg ≤ N.R1 := sup_le inf_le_right hZR
  have hrow1 : ∀ a, row N a 1 = 0 := by intro a; simp [row]
  have hrowinv : ∀ a, ∀ s ∈ N.R1, row N a s⁻¹ = -row N a s := by
    intro a s hs
    have h := row_mul N a hs (inv_mem hs)
    rw [mul_inv_cancel, hrow1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  let Q : Fin r → AddSubgroup (V ⧸ II N.F N.F') := fun a =>
    { carrier := {y | ∃ s ∈ Bg, row N a s = y ∧ ∀ b ∈ S, a < b → row N b s = 0}
      add_mem' := by
        rintro x y ⟨s, hs, rfl, hs0⟩ ⟨t, ht, rfl, ht0⟩
        refine ⟨s * t, mul_mem hs ht, row_mul N a (hBR hs) (hBR ht), fun b hb hab => ?_⟩
        rw [row_mul N b (hBR hs) (hBR ht), hs0 b hb hab, ht0 b hb hab, add_zero]
      zero_mem' := ⟨1, one_mem _, hrow1 a, fun b _ _ => hrow1 b⟩
      neg_mem' := by
        rintro x ⟨s, hs, rfl, hs0⟩
        refine ⟨s⁻¹, inv_mem hs, hrowinv a s (hBR hs), fun b hb hab => ?_⟩
        rw [hrowinv b s (hBR hs), hs0 b hb hab, neg_zero] }
  let C' : Fin r → AddSubgroup K := fun a =>
    { carrier := {t | ∃ i ∈ Λ ⊓ rs (𝓞 K) (II N.F N.F'), H.B (N.ist a) i = t ∧
        ∀ b ∈ S, a < b → H.B (N.ist b) i = 0}
      add_mem' := by
        rintro x y ⟨i, hi, rfl, hi0⟩ ⟨i', hi', rfl, hi0'⟩
        refine ⟨i + i', add_mem hi hi', map_add _ _ _, fun b hb hab => ?_⟩
        rw [map_add, hi0 b hb hab, hi0' b hb hab, add_zero]
      zero_mem' := ⟨0, zero_mem _, map_zero _, fun b _ _ => map_zero _⟩
      neg_mem' := by
        rintro x ⟨i, hi, rfl, hi0⟩
        refine ⟨-i, neg_mem hi, map_neg _ _, fun b hb hab => ?_⟩
        rw [map_neg, hi0 b hb hab, neg_zero] }
  let φ : V →+ V ⧸ II N.F N.F' := (II N.F N.F').mkQ.toAddMonoidHom
  let P : Fin r → AddSubgroup (V ⧸ II N.F N.F') := fun a =>
    Q a ⊔ (prodGrp (N.aa a).toAddSubgroup (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup).map φ
  have hM_FG : (Λ ⊓ rs (𝓞 K) N.Wt).FG := by
    have hlat : Submodule.IsLattice K Λ := ((isUnimod_iff H Λ).1 hU).1
    have := isNoetherian_of_fg_of_noetherian Λ hlat.fg
    exact (isNoetherian_submodule.1 this) _ inf_le_left
  have hm := main_lemma_2 N g Λ hlift hS hT hg0 hi0
  set m : ℕ := (Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup.relIndex
    (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup with hm_def
  have hML : Λ ⊓ rs (𝓞 K) N.Wt ≤ flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt := by
    intro x hx
    obtain ⟨hxΛ, hxW⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, Submodule.mem_sup_left hxΛ⟩, ?_⟩, hxW⟩
    · show x ∈ uPerp N.F N.F'
      rw [huP, hn]; exact Submodule.mem_sup_left (Submodule.mem_sup_left hxW)
    · show x ∈ wSp N.F N.F'
      rw [hw]; exact Submodule.mem_sup_left hxW
  have hfr := prod_le_relIndex (fun a => (H.B (N.ist a)).toAddMonoidHom) (fun a => (N.aa a).toAddSubgroup) C' S
    (Λ ⊓ rs (𝓞 K) N.F.X).toAddSubgroup (latF N.F Λ N.j ⊔ (Λ ⊓ rs (𝓞 K) (II N.F N.F'))).toAddSubgroup hb0
    (by
      intro a ha y hy
      obtain ⟨x, hx, hxa, hxb⟩ := exists_lead N hF ((hmemS a).1 ha) hy
      exact ⟨x, hx, hxa, fun b _ hab => hxb b hab⟩)
    (by
      intro a ha x hx hxb
      have hx' : x ∈ latF N.F Λ N.j ⊔ (Λ ⊓ rs (𝓞 K) (II N.F N.F')) := hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
      have hy' : y ∈ Λ ⊓ rs (𝓞 K) (N.F.Xa N.j) := hy
      have hy0 : ∀ c ∈ S, H.B (N.ist c) y = 0 := fun c hc =>
        ist_orth_Xa N ((hmemS c).1 hc) ((hmemS c).1 hc) (Submodule.mem_inf.1 hy').2
      refine ⟨z, hz, ?_, fun b hb hab => ?_⟩
      · show H.B (N.ist a) z = H.B (N.ist a) (y + z)
        rw [map_add, hy0 a ha, zero_add]
      · have h10 := hxb b hb hab
        change H.B (N.ist b) (y + z) = 0 at h10
        rwa [map_add, hy0 b hb, zero_add] at h10)
  have hper : ∀ a ∈ S, (Q a).relIndex (P a) ≠ 0 ∧
      (Q a).relIndex (P a) ≤ (C' a).relIndex (N.aa a).toAddSubgroup ^ Module.finrank K N.Wt * m := by
    intro a ha
    have hCA : (C' a ⊓ (N.aa a).toAddSubgroup).relIndex (N.aa a).toAddSubgroup ≠ 0 := by
      rw [AddSubgroup.inf_relIndex_right]; exact hfr.1 a ha
    have hpg := relIndex_prodGrp_le (W := N.Wt) (k := Module.finrank K N.Wt) (A := N.aa a)
      (C := C' a ⊓ (N.aa a).toAddSubgroup) (L := flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt)
      (M := Λ ⊓ rs (𝓞 K) N.Wt) le_rfl (ipow_fg N.𝔡 _) inf_le_right hCA hM_FG
      (fun x hx => (Submodule.mem_inf.1 hx).2) hML hm.1
    rw [AddSubgroup.inf_relIndex_right] at hpg
    have hQ1 : prodGrp (C' a ⊓ (N.aa a).toAddSubgroup) (Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup ≤ (Q a).comap φ := by
      unfold prodGrp
      rw [AddSubgroup.closure_le]
      rintro _ ⟨t, ht, v, hv, rfl⟩
      obtain ⟨i, hi, hit, hib⟩ := (AddSubgroup.mem_inf.1 ht).1
      obtain ⟨hiΛ, hiI⟩ := Submodule.mem_inf.1 hi
      obtain ⟨hvΛ, hvW⟩ := Submodule.mem_inf.1 hv
      obtain ⟨s, hs, hsrow⟩ := exists_eichler N hw₀ hΛ hiΛ hiI hvΛ hvW
      refine AddSubgroup.mem_comap.2 ?_
      show ∃ s ∈ Bg, row N a s = φ (t • v) ∧ ∀ b ∈ S, a < b → row N b s = 0
      refine ⟨s, Subgroup.mem_sup_left hs, ?_, fun b hb hab => ?_⟩
      · rw [hsrow a, hit]
        exact (LinearMap.map_smul (II N.F N.F').mkQ t v).symm
      · rw [hsrow b, hib b hb hab, zero_smul]
    have hmap := relIndex_le_of_map φ
      (P₁ := prodGrp (N.aa a).toAddSubgroup (flagPairDefinitePartLattice N.F N.F' Λ ⊓ rs (𝓞 K) N.Wt).toAddSubgroup)
      (P := P a) (Q := Q a) le_rfl hQ1 hpg.1
    exact ⟨hmap.1, hmap.2.trans hpg.2⟩
  have hPmem : ∀ a ∈ S, ∀ s ∈ Ag, row N a s ∈ P a := by
    intro a ha
    let T : Subgroup (V ≃ₗ[K] V) :=
      { carrier := {s | s ∈ N.R1 ∧ row N a s ∈ P a}
        mul_mem' := by
          rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
          exact ⟨mul_mem hs ht, by rw [row_mul N a hs ht]; exact add_mem hs' ht'⟩
        one_mem' := ⟨one_mem _, by rw [hrow1]; exact zero_mem _⟩
        inv_mem' := by
          rintro s ⟨hs, hs'⟩
          exact ⟨inv_mem hs, by rw [hrowinv a s hs]; exact neg_mem hs'⟩ }
    have hAT : Ag ≤ T := by
      refine sup_le ?_ ?_
      · intro s hs
        refine ⟨(Subgroup.mem_inf.1 hs).2, ?_⟩
        obtain ⟨y, hy, hy'⟩ := exists_ne_zero_smul_mem_of_mem_span' N hc hw hn hP huP hz hs a ((hmemS a).1 ha)
        refine AddSubgroup.mem_sup_right (AddSubgroup.mem_map.2 ⟨y, hy, ?_⟩)
        show (II N.F N.F').mkQ y = (II N.F N.F').mkQ (s (N.ist a) - N.ist a)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← neg_sub]
        exact neg_mem hy'
      · intro s hs
        exact ⟨hZR hs, by rw [row_eq_zero N hc hw hs a]; exact zero_mem _⟩
    intro s hs
    exact (hAT hs).2
  have hker : ∀ s ∈ N.R1, (∀ a ∈ S, row N a s = 0) → s ∈ Ag ∧ s ∈ Bg := by
    intro s hs h0
    have hZ := mem_ZI_of_row N hlift hw hs (fun a ha => h0 a ((hmemS a).2 ha))
    exact ⟨Subgroup.mem_sup_right hZ, Subgroup.mem_sup_right hZ⟩
  have hinv := invVol_le_prod (fun a s => row N a s) P Q S N.R1 Ag Bg hAR hBR
    (fun a _ s hs t ht => row_mul N a hs ht) hker hPmem (fun a _ y hy => hy) (fun a ha => (hper a ha).1)
  refine hinv.trans ?_
  have hcard : S.card = r - N.j := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (p := fun a : Fin r => N.j ≤ a.val)
    have h2 : (Finset.univ.filter (fun a : Fin r => ¬ N.j ≤ a.val)).card = N.j := by
      have h11 : (Finset.univ.filter (fun a : Fin r => ¬ N.j ≤ a.val)) =
          Finset.univ.filter (fun a : Fin r => a.val < N.j) := by
        ext a; simp
      rw [h11, Fin.card_filter_val_lt]; exact min_eq_right N.j_le
    rw [Finset.card_univ, Fintype.card_fin, h2, ← hSdef] at h1
    omega
  have hnat : ∏ a ∈ S, (Q a).relIndex (P a) ≤
      N.bI Λ ^ Module.finrank K N.Wt * (N.gI g Λ * N.iI g Λ) ^ (r - N.j) := by
    calc ∏ a ∈ S, (Q a).relIndex (P a)
        ≤ ∏ a ∈ S, ((C' a).relIndex (N.aa a).toAddSubgroup ^ Module.finrank K N.Wt * m) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun a ha => (hper a ha).2)
      _ = (∏ a ∈ S, (C' a).relIndex (N.aa a).toAddSubgroup) ^ Module.finrank K N.Wt * m ^ S.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const]
      _ ≤ N.bI Λ ^ Module.finrank K N.Wt * (N.gI g Λ * N.iI g Λ) ^ (r - N.j) := by
          rw [hcard]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hfr.2 _) (Nat.pow_le_pow_left hm.2 _)
  calc (∏ a ∈ S, ((Q a).relIndex (P a) : ℝ)) = ((∏ a ∈ S, (Q a).relIndex (P a) : ℕ) : ℝ) :=
        (Nat.cast_prod _ _).symm
    _ ≤ ((N.bI Λ ^ Module.finrank K N.Wt * (N.gI g Λ * N.iI g Λ) ^ (r - N.j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = (N.bI Λ : ℝ) ^ Module.finrank K N.Wt * ((N.gI g Λ : ℝ) * N.iI g Λ) ^ (r - N.j) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul]
end GlobalTheory.DegCnt.MidLayer
