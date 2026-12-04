-- Prove2me | solution 1 for GlobalTheory.LowerHecke.lowU_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:29:15.945708+00:00
-- url     : https://prove2.me/submissions/57eb9c48-6d07-4d9b-8fd8-5cd9a2f699bb

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.LowerHecke
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution {ν : Matrix D A k} (h : ∀ i a, valuation k (ν i a) < 1) : lowU ν ∈ parahoric k A D := by
  classical
  have hI := Valuation.integer.integers (valuation k)
  have crit : ∀ g : GL (A ⊕ D) k, (∀ i j, g.val i j ∈ 𝒪[k]) → valuation k g.val.det = 1 →
      (∀ i j, valuation k (g.val (.inr i) (.inl j)) < 1) → g ∈ parahoric k A D := by
    intro g hg hd hl
    let M : Matrix (A ⊕ D) (A ⊕ D) 𝒪[k] := fun i j => ⟨g.val i j, hg i j⟩
    have hM : (algebraMap 𝒪[k] k).mapMatrix M = g.val := by ext i j; rfl
    have hdet : algebraMap 𝒪[k] k M.det = g.val.det := by
      rw [RingHom.map_det, hM]
    have hu : IsUnit M.det := by
      apply hI.isUnit_iff_valuation_eq_one.2
      change valuation k (algebraMap 𝒪[k] k M.det) = 1
      rw [hdet]; exact hd
    refine ⟨Matrix.nonsingInvUnit M hu, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_comap, GlobalTheory.SmGL.mem_parab]
      intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
      · change IsLocalRing.residue 𝒪[k] (M (.inr i) (.inl j)) = 0
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu'
        have := hI.isUnit_iff_valuation_eq_one.1 hu'
        have h2 := hl i j
        change valuation k (g.val (.inr i) (.inl j)) = 1 at this
        rw [this] at h2; exact lt_irrefl _ h2
      · (simp [GlobalTheory.SmGL.blk, two] at hij) <;> exact absurd hij (by decide)
    · ext i j
      change (algebraMap 𝒪[k] k) (M i j) = g.val i j
      rfl
  have hv : (lowU ν).val = fromBlocks 1 0 ν 1 := rfl
  apply crit
  · rw [hv]
    rintro (i | i) (j | j)
    · simp only [fromBlocks_apply₁₁, Matrix.one_apply]; split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
    · simp only [fromBlocks_apply₁₂, Matrix.zero_apply]; exact Subring.zero_mem _
    · simp only [fromBlocks_apply₂₁]; exact ((valuation k).mem_integer_iff _).2 (le_of_lt (h i j))
    · simp only [fromBlocks_apply₂₂, Matrix.one_apply]; split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  · rw [hv, det_fromBlocks_zero₁₂]; simp
  · intro i j; rw [hv]; simpa using h i j
