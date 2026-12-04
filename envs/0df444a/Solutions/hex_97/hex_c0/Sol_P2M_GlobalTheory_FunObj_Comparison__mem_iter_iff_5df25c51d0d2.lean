-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__mem_iter_iff_5df25c51d0d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:11.386485+00:00
-- url     : https://prove2.me/submissions/6e813988-b4f6-4d9a-bdeb-090d869c12db

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_97.hex_09.Thm_P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_f8.Thm_GlobalTheory_StepData_iter_principal_spec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_f9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_H1_iter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}
variable {r t : ℕ}
variable {j j' a b : ℕ} {ea : Ix (Fin r) (Fin t) j ≃ Fin a} {eb : Ix (Fin r) (Fin t) j' ≃ Fin b}
variable {eb : Ix (Fin r) (Fin t) (j + 1) ≃ Fin b}
variable {μ : ℕ → Kˣ →* ℂˣ} (hμ : ∀ c, IsTame (μ c))
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (h : IsRed φ ψ) (ha : IsIx ea) (hr : r ≤ a) (M : Matrix (Ix (Fin r) (Fin t) j) (Ix (Fin r) (Fin t) j) S)
    {y : Matrix (Fin b) (Fin a) κ} (hy : (topL a y).submatrix ea ea = M.map φ) :
    (∃ g, TopCond t hr y g) ↔ ∃ g ∈ ((TypeDatum.principal K (Fin r)).iter (Fin t) μ hμ j).J, g.val = M.map ψ := by
  have e1 : ∀ g : GL (Fin a) κ, g.val = topL a y → (g ∈ blockTri (blkOf r t) ↔
      ∀ i l : Ix (Fin r) (Fin t) j, l.blk < i.blk → valuation K (ψ (M i l)) < 1) := fun g hg => by
    rw [mem_blockTri, hg, ea.surjective.forall₂]
    refine forall₂_congr fun i l => ?_
    rw [ha.blkOf, ha.blkOf, ← h.ker]
    exact imp_congr_right fun _ => iff_of_eq (congrArg (· = 0) (congrFun (congrFun hy i) l))
  have e2 : ∀ g : GL (Fin a) κ, g.val = topL a y → g ∈ blockTri (blkOf r t) →
      (upperLeftBlock hr g = 1 ↔ MaxM ((M.map ψ).toBlocks₁₁ - 1)) := fun g hg hb => by
    rw [Units.ext_iff, upper_block_val_submatrix hr (blockTri_blkOf_le r t hb), hg, ← Matrix.ext_iff]
    refine forall₂_congr fun i l => ?_
    have h1 : Fin.castLE hr i = ea (.inl i) := Fin.ext (ha.2.1 i).symm
    have h2 : Fin.castLE hr l = ea (.inl l) := Fin.ext (ha.2.1 l).symm
    have h3 : topL a y (ea (.inl i)) (ea (.inl l)) = φ (M (.inl i) (.inl l)) := congrFun (congrFun hy _) _
    have h4 := h.ker (M (.inl i) (.inl l) - if i = l then 1 else 0)
    rw [map_sub, map_sub, sub_eq_zero, apply_ite φ, apply_ite ψ, map_one, map_one, map_zero, map_zero] at h4
    rw [submatrix_apply, h1, h2, h3, Units.val_one, Matrix.one_apply]
    exact h4
  have e3 : (topL a y).det = (M.map φ).det := by rw [← hy, det_submatrix_equiv_self]
  constructor
  · rintro ⟨g, g1, g2, g3⟩
    obtain ⟨g', h1, h2⟩ := (h.isUnit_det_iff M).1 (e3 ▸ g1 ▸ (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)
    exact ⟨g', ((GlobalTheory.StepData.iter_principal_spec μ hμ j).1 g').2 ⟨h1, h2 ▸ (e1 g g1).1 g2, h2 ▸ (e2 g g1 g2).1 g3⟩, h2⟩
  · rintro ⟨g', h1, h2⟩
    obtain ⟨k1, k2, k3⟩ := ((GlobalTheory.StepData.iter_principal_spec μ hμ j).1 g').1 h1
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (e3 ▸ (h.isUnit_det_iff M).2 ⟨g', k1, h2⟩)
    rw [h2] at k2 k3
    exact ⟨g, hg, (e1 g hg).2 k2, (e2 g hg ((e1 g hg).2 k2)).2 k3⟩
end GlobalTheory.FunObj.Comparison₂
