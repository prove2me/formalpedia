-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.mem_parahoric_of
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:13:54.726991+00:00
-- url     : https://prove2.me/submissions/0b44d817-cd12-474b-ab0f-956bcb2d0296

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
theorem solution {g : GL (A ⊕ D) k} (hg : IsIntM g.val) (hd : valuation k g.val.det = 1)
    (hl : ∀ i j, valuation k (g.val (.inr i) (.inl j)) < 1) : g ∈ parahoric k A D := by
  classical
  have hI := Valuation.integer.integers (valuation k)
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
