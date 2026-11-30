-- Prove2me | solution 1 for GlobalTheory.LogResInt.rankDrop_of_analyticSetDimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:22:39.573804+00:00
-- url     : https://prove2.me/submissions/1fec5b23-3a75-4790-b584-8762b9357adb

import Mathlib
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDropOfAnalyticSetDimension
import Theorems.hex_35.hex_4f.Thm_GlobalTheory_AnDim_immersedPieces
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_LogResInt_HasHoloImm_mono
import Theorems.hex_54.hex_20.Thm_GlobalTheory_LogResInt_hasHoloImm_of_finite_closed_cover
import Theorems.hex_c5.hex_00.Thm_GlobalTheory_LogResInt_hasHoloImm_of_rank
import Theorems.hex_d6.hex_29.Thm_GlobalTheory_LogResInt_isAnalyticSubset_boundary
import Theorems.hex_a7.hex_ff.Thm_GlobalTheory_LogResInt_isAnalyticSubset_inter
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_LogResInt_isAnalyticSubset_zero
import Theorems.hex_e8.hex_85.Thm_GlobalTheory_LogResInt_isClosed_of_isAnalyticSubset
import Theorems.hex_6c.hex_33.Thm_GlobalTheory_LogResInt_jointSNC_vanish
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
namespace GlobalTheory.LogResInt
theorem _root_.solution (hP : GlobalTheory.Published.AnalyticSetDimension) :
    ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ),
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i)) →
    ∀ (Z : Set X) (n : ℕ), IsIrreducibleAnalytic A Z → (regularLocus A Z n).Nonempty →
    ¬ Z ⊆ boundary σ →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∃ y ∈ Z, s y y ≠ 0) →
    (∀ C, IsIrreducibleComponent A (Z ∩ boundary σ) C → ∃ y ∈ C, s y y ≠ 0) →
    ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y) (μ : Y → X),
    HoloMap B A μ → Set.range μ = Z → ∀ (r : ℕ) (W : Fin r → Set Y) (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ k, 1 ≤ e 0 k → (∃ i : Fin m, 1 ≤ e i.succ k) → RankDropAlong A μ B (W k) := by
  intro d X _ _ _ A m Λ σ hΛ Z n hZ hreg hZbd L s hL hs hsZ hcomp Y _ _ _ B μ hμ hrange r W e hsnc
    k hk0 hki w hw χ a hχ hwχ hWχ
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := a.2; omega⟩
  obtain ⟨i, hi⟩ := hki
  have hσ : ∀ i, IsSection A (Λ i) (σ i) := fun i => (hΛ i).2
  have hVT : ∀ w' ∈ W k, μ w' ∈ Z ∩ boundary σ ∩ {y | s y y = 0} := by
    intro w' hw'
    have h0 := jointSNC_vanish hsnc (i := 0) hk0 hw'
    have h1 := jointSNC_vanish hsnc (i := i.succ) hi hw'
    simp only [Fin.cons_zero, Fin.cons_succ] at h0 h1
    exact ⟨⟨hrange ▸ ⟨w', rfl⟩, i, h1⟩, h0⟩
  have hpiece := hasHoloImm_of_rank A B μ hμ (W k) _ hVT w χ a hχ hw hwχ hWχ (by simpa using hlt)
  obtain ⟨hP1, hP2, hP3⟩ := GlobalTheory.AnDim.immersedPieces hP d X A
  have hbd := isAnalyticSubset_boundary hσ
  have hZB := isAnalyticSubset_inter hZ.1 hbd
  obtain ⟨hfin, hunion⟩ := hP3 _ hZB
  rw [hunion] at hpiece
  obtain ⟨C, hC, hCp⟩ := hasHoloImm_of_finite_closed_cover hfin
    (fun C hC => isClosed_of_isAnalyticSubset hC.1.1.1) hpiece
  have hCs : ¬ C ⊆ {y | s y y = 0} := by
    obtain ⟨y, hyC, hy⟩ := hcomp C hC
    exact fun h => hy (h hyC)
  have hCn := hP2 C _ n' hC.1.1 (isAnalyticSubset_zero hs) hCs hCp
  have hZn := hP2 Z (boundary σ) (n' + 1) hZ hbd hZbd (hCn.mono hC.1.2)
  exact hP1 Z (n' + 1) hZ hreg hZn
end GlobalTheory.LogResInt
