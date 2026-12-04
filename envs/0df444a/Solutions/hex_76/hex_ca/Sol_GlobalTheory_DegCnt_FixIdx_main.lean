-- Prove2me | solution 1 for GlobalTheory.DegCnt.FixIdx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:06:16.251922+00:00
-- url     : https://prove2.me/submissions/06f3c932-bbad-4175-8bdf-38fc55e9e1f7

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_5b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGeneratorsStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBound
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_DegCnt_FixIdx_idx_inf_le
import Theorems.hex_d9.hex_0e.Thm_GlobalTheory_DegCnt_FixIdx_gens_of_sup
import Theorems.hex_d8.hex_1d.Thm_GlobalTheory_DegCnt_FixIdx_isLatMod_of_idx
import Theorems.hex_ad.hex_5e.Thm_GlobalTheory_DegCnt_FixIdx_radical
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_DegCnt_FlagDisc_main
import Theorems.hex_6e.hex_f5.Thm_GlobalTheory_DegCnt_InnerIndex_main
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_ff.hex_21.Thm_GlobalTheory_DegCnt_PrimPerp_main
import Theorems.hex_8f.hex_8b.Thm_GlobalTheory_DegCnt_SplitIdx_main
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_78.hex_f5.Thm_GlobalTheory_Mass_LatticeGens_gens_and_count
import Theorems.hex_74.hex_be.Thm_GlobalTheory_T_flagPairDefinitePartLattice_discriminant_eq_quotient
import Theorems.hex_3f.hex_1f.Thm_GlobalTheory_T_flagPairInnerLattice_indices_and_generators
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_T_normal_form_terminal_determinant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FixIdx
namespace GlobalTheory.DegCnt.FixIdx
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → latTh N.F N.F' Λ ≤ latLa N.F N.F' Λ (g : 𝓞 K) ∧ 0 < N.gI g Λ ∧ 0 < N.iI g Λ ∧ (N.gI g Λ : ℝ) * (N.iI g Λ : ℝ) ^ 2 * (N.bI Λ : ℝ) ^ 2 ≤ N.Del ∧ ((N.gI g Λ : ℝ) * N.iI g Λ ≤ N.Del) ∧ GenBy (flagPairDefinitePartLattice N.F N.F' Λ) (latLa N.F N.F' Λ (g : 𝓞 K)) N.j ∧ del H (latTh N.F N.F' Λ) = (N.gI g Λ : ℝ) * N.iI g Λ * N.NT ∧ IsLatMod (latTh N.F N.F' Λ) (wSp N.F N.F') (II N.F N.F') := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hΛ
  obtain ⟨hb0, -, hDel, hbar⟩ := GlobalTheory.T.normal_form_terminal_determinant K V H hK r N g Λ hg hΛ
  obtain ⟨hnB, -, h1L, hB, t, ht, hgen⟩ := GlobalTheory.T.flagPairInnerLattice_indices_and_generators K V H hK r N g Λ hg hΛ
  obtain ⟨hd0, -, -, hlat0, -⟩ := GlobalTheory.T.flagPairDefinitePartLattice_discriminant_eq_quotient K V H hK r N g Λ hg hΛ
  obtain ⟨hIW, hrad⟩ := radical hK N
  have hww : wSp N.F' N.F = wSp N.F N.F' := by
    unfold wSp V0
    rw [sup_comm N.F'.X, Set.pair_comm]
  have hn0 : idx (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) ≠ 0 := by
    intro h0
    rw [h0] at hnB
    simp only [Nat.cast_zero, zero_mul] at hnB
    linarith
  have hB0 : cardB N.F N.F' Λ ≠ 0 := by
    intro h0
    rw [h0] at hnB
    simp only [Nat.cast_zero, mul_zero] at hnB
    linarith
  have hThLa : latTh N.F N.F' Λ ≤ latLa N.F N.F' Λ (g : 𝓞 K) := by
    intro x hx
    refine ⟨⟨⟨(h1L hx.1).2, by rw [hww]; exact hx.2⟩, ⟨(h1L hx.1).1, hx.2⟩⟩, ?_⟩
    obtain ⟨l, hl, i, hi, rfl⟩ := Submodule.mem_sup.1 hx.1.1
    refine Submodule.mem_sup.2 ⟨(l, l), ⟨⟨hl.1, hl.1⟩, ?_⟩, (i, i), ⟨hi.2, hi.1⟩, rfl⟩
    simp
  have hLa0 : latLa N.F N.F' Λ (g : 𝓞 K) ≤ flagPairDefinitePartLattice N.F N.F' Λ := fun x hx => hx.1.2
  have hLaL : latLa N.F N.F' Λ (g : 𝓞 K) ≤ latL N.F N.F' Λ ⊓ latL N.F' N.F Λ :=
    fun x hx => ⟨hx.1.2.1, hx.1.1.1⟩
  have hmul : N.iI g Λ * N.gI g Λ = idx (flagPairDefinitePartLattice N.F N.F' Λ) (latTh N.F N.F' Λ) :=
    AddSubgroup.relIndex_mul_relIndex _ _ _ hThLa hLa0
  obtain ⟨hp0, hpn⟩ : idx (flagPairDefinitePartLattice N.F N.F' Λ) (latTh N.F N.F' Λ) ≠ 0 ∧
      idx (flagPairDefinitePartLattice N.F N.F' Λ) (latTh N.F N.F' Λ) ≤ idx (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) :=
    idx_inf_le _ _ _ _ inf_le_left inf_le_right hn0
  have hq0 : idx (latL N.F N.F' Λ ⊓ latL N.F' N.F Λ) (lamOne N.F N.F' Λ) ≠ 0 := fun h0 =>
    hn0 (AddSubgroup.relIndex_eq_zero_of_le_right
      (show (latL N.F N.F' Λ ⊓ latL N.F' N.F Λ).toAddSubgroup ≤ (latL N.F N.F' Λ).toAddSubgroup from
        fun x hx => hx.1) h0)
  have hiB : N.iI g Λ ≤ cardB N.F N.F' Λ :=
    (idx_inf_le _ _ _ (rs (𝓞 K) (wSp N.F N.F')) hLaL (hLa0.trans inf_le_right) hq0).2.trans hB
  have hi0 : N.iI g Λ ≠ 0 := fun h0 => hp0 (by rw [← hmul, h0, zero_mul])
  have hg0 : N.gI g Λ ≠ 0 := fun h0 => hp0 (by rw [← hmul, h0, mul_zero])
  have hmulR : (N.gI g Λ : ℝ) * N.iI g Λ = idx (flagPairDefinitePartLattice N.F N.F' Λ) (latTh N.F N.F' Λ) := by
    rw [← hmul]; push_cast; ring
  have hmain : (N.gI g Λ : ℝ) * (N.iI g Λ : ℝ) ^ 2 * (N.bI Λ : ℝ) ^ 2 ≤ N.Del := by
    rw [← hDel, ← hnB, sq (N.iI g Λ : ℝ), ← mul_assoc, hmulR]
    have e1 : (idx (flagPairDefinitePartLattice N.F N.F' Λ) (latTh N.F N.F' Λ) : ℝ) ≤ idx (latL N.F N.F' Λ) (lamOne N.F N.F' Λ) := by
      exact_mod_cast hpn
    have e2 : (N.iI g Λ : ℝ) ≤ cardB N.F N.F' Λ := by exact_mod_cast hiB
    gcongr
  have hITh : rs (𝓞 K) (II N.F N.F') ≤ latTh N.F N.F' Λ := by
    intro x hx
    refine ⟨⟨Submodule.mem_sup_right hx, ?_⟩, hIW hx⟩
    exact (mem_perp_iff H _ x).2 fun y hy => (mem_perp_iff H _ x).1 (hIW hx) y (Submodule.mem_sup_left hy)
  have hlat : IsLatMod (latTh N.F N.F' Λ) (wSp N.F N.F') (II N.F N.F') :=
    isLatMod_of_idx _ _ _ _ hlat0 (hThLa.trans hLa0) hITh hp0
  refine ⟨hThLa, Nat.pos_of_ne_zero hg0, Nat.pos_of_ne_zero hi0, hmain, le_trans ?_ hmain, ?_, ?_, hlat⟩
  · have e1 : (1 : ℝ) ≤ N.iI g Λ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
    have e2 : (1 : ℝ) ≤ N.bI Λ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb0
    calc (N.gI g Λ : ℝ) * N.iI g Λ = (N.gI g Λ : ℝ) * (N.iI g Λ * 1) * 1 ^ 2 := by ring
      _ ≤ (N.gI g Λ : ℝ) * (N.iI g Λ * N.iI g Λ) * (N.bI Λ : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  · have h1 : lamOne N.F N.F' Λ ≤ latL N.F N.F' Λ := h1L.trans inf_le_left
    obtain ⟨t', ht', h'⟩ := ((GlobalTheory.Mass.LatticeGens.gens_and_count K V _ _ h1 hn0).2 N.j t ht hgen).2
      (flagPairDefinitePartLattice N.F N.F' Λ ⊔ lamOne N.F N.F' Λ) le_sup_right (sup_le inf_le_left h1)
    exact gens_of_sup _ _ _
      (le_trans (show flagPairDefinitePartLattice N.F N.F' Λ ⊓ lamOne N.F N.F' Λ ≤ latTh N.F N.F' Λ from
        fun x hx => ⟨hx.2, hx.1.2⟩) hThLa) hLa0 N.j t' ht' h'
  · rw [(DelScale.main K V H hK _ _ _ _ hIW hrad hlat0 hlat).2.2.1, hd0, hmulR]
    have : idx (latTh N.F N.F' Λ) (flagPairDefinitePartLattice N.F N.F' Λ) = 1 :=
      AddSubgroup.relIndex_eq_one.2 (hThLa.trans hLa0)
    rw [gidx, this]
    simp
end GlobalTheory.DegCnt.FixIdx
