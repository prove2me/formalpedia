-- Prove2me | solution 1 for GlobalTheory.LiftDiag.topLeftBlock_blockDiagOne_reindexed_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:11:13.363236+00:00
-- url     : https://prove2.me/submissions/913e9fb4-059b-433d-9c2b-27214c00012a

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlockDiagReductionToFlagGroup
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.LiftDiag
variable {k : Type} [CommRing k] {n r t : ℕ}
theorem solution (h : r + t = n) (hr : r ≤ n) (A : Matrix (Fin r) (Fin r) k) (g : GL (Fin n) k)
    (hg : (g : Matrix (Fin n) (Fin n) k) =
      (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin t) (Fin t) k)).submatrix (rowIx h).symm (rowIx h).symm) :
    ((upperLeftBlock hr g : GL (Fin r) k) : Matrix (Fin r) (Fin r) k) = A := by
  have lower_row : ∀ {a : Fin n} (ha : r ≤ a.val) (b : Fin n),
      ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin t) (Fin t) k)).submatrix (rowIx h).symm (rowIx h).symm) a b =
      (1 : Matrix (Fin n) (Fin n) k) a b := by
    intro a ha b
    have t3 : ∃ j, (rowIx h).symm a = Sum.inr j := by
      refine ⟨⟨a.val - r, by omega⟩, ?_⟩
      rw [Equiv.symm_apply_eq]
      ext; simp [GlobalTheory.DownLift.GenSplit.rowIx]; omega
    obtain ⟨j, hj⟩ := t3
    simp only [Matrix.submatrix_apply, hj]
    rcases hb : (rowIx h).symm b with l | l
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have : a ≠ b := by
        intro e; subst e; rw [hj] at hb; cases hb
      simp [Matrix.one_apply_ne this]
    · simp only [Matrix.fromBlocks_apply₂₂]
      by_cases e : j = l
      · subst e
        have : a = b := (rowIx h).symm.injective (hj.trans hb.symm)
        subst this; simp
      · have : a ≠ b := by
          intro e'; subst e'; rw [hj] at hb; exact e (Sum.inr_injective hb)
        simp [Matrix.one_apply_ne this, Matrix.one_apply_ne e]
  have mem : ∀ {b : Fin n → ℕ}, (∀ a : Fin n, a.val < r → b a = 0) → g ∈ blockTri b := by
    intro b hb
    show (g : Matrix (Fin n) (Fin n) k).BlockTriangular b
    intro i j hij
    have hi : r ≤ i.val := by
      by_contra hc; rw [hb i (by omega)] at hij; omega
    have hne : i ≠ j := by rintro rfl; omega
    rw [hg, lower_row hi, Matrix.one_apply_ne hne]
  have hm : g ∈ blockTri (κ := k) (blk2 r) := mem (fun a ha => by simp [Formalism.L2.DIV.blk2, ha])
  unfold Formalism.L2.DIV.upperLeftBlock
  rw [Formalism.L2.DIV.extendOne_of_mem _ hm]
  have sc : ∀ a : Fin r, (rowIx h).symm (Fin.castLE hr a) = Sum.inl a := by
    intro a
    rw [Equiv.symm_apply_eq]
    ext; simp [GlobalTheory.DownLift.GenSplit.rowIx]
  ext i j
  show (g : Matrix (Fin n) (Fin n) k) (Fin.castLE hr i) (Fin.castLE hr j) = A i j
  rw [hg]
  simp [sc]
