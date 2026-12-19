-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.gaussianCellMass_announce
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:55.797018+00:00
-- url     : https://prove2.me/submissions/076f4977-0248-40e3-a877-e2795ed4eddc

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_ca.hex_95.Thm_CVQKD_Parallel_Reconciliation_blockProjection_ne_zero
import Theorems.hex_c7.hex_c1.Thm_CVQKD_Parallel_Reconciliation_gaussianCellMass_of_ae_isometry
import Theorems.hex_2d.hex_58.Thm_CVQKD_Parallel_Reconciliation_linearMap_ne_zero_ae

noncomputable section

section
/-! The literal total, finite-output eight-dimensional soft-announcement map.
Only its Gaussian reference law is factored. The zero-radius default remains
part of the actual map on every input, including records that later abort. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.Parallel.Reconciliation

/-- All zero-block exceptions are null in the original record measure. -/
private theorem blocks_ne_zero_ae (n : ℕ) (hn : 4 ∣ n) :
    ∀ᵐ y : Outcome n ∂volume, ∀ b, blockCoordinates n hn y b ≠ 0 := by
  rw [ae_all_iff]
  intro b
  exact linearMap_ne_zero_ae n (blockProjection n hn b) (blockProjection_ne_zero n hn b)

/-- Real orthogonal transport of the normalized direction away from the
explicit zero-radius exception. No all-input default equality is claimed. -/
private theorem direction_isometry_of_ne_zero (e : Block ≃ₗᵢ[ℝ] Block)
    {y : Block} (hy : y ≠ 0) : direction (e y) = e (direction y) := by
  have he : e y ≠ 0 := by
    intro h
    apply hy
    apply e.injective
    simpa only [map_zero] using h
  simp only [direction, if_neg hy, if_neg he, e.norm_map, map_smul]

/-- Equality of the literal finite announcements after fixed-target
orthogonal transport; only the zero-radius default is excluded here. -/
private theorem blockAnnouncement_eq_canonical (q : Quantization) (z : TargetBits)
    {y : Block} (hy : y ≠ 0) :
    blockAnnouncement q z y = canonicalBlockAnnouncement q (fixedTargetIsometry z y) := by
  have hα : blockAlpha z y = direction (fixedTargetIsometry z y) := by
    rw [direction_isometry_of_ne_zero (fixedTargetIsometry z) hy]
    exact blockAlpha_eq_fixedTargetIsometry z y
  apply Prod.ext
  · apply Subtype.ext
    change q.radialIndex ‖y‖ = q.radialIndex ‖fixedTargetIsometry z y‖
    rw [(fixedTargetIsometry z).norm_map]
  · funext i
    apply Subtype.ext
    change q.coefficientIndex (blockAlpha z y i) =
      q.coefficientIndex (direction (fixedTargetIsometry z y) i)
    rw [hα]

/-- The literal all-input channel has the canonical transported cells almost
everywhere. Zero defaults are preserved pointwise and discarded only in this
Lebesgue-null equality used for the Gaussian reference. -/
private theorem announce_eq_canonical_ae (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) :
    announce n hn q z =ᵐ[volume] canonicalAnnounce n hn q ∘ reconciliationIsometry n hn z := by
  filter_upwards [blocks_ne_zero_ae n hn] with y hy
  funext b
  change blockAnnouncement q (z b) (blockCoordinates n hn y b) =
    canonicalBlockAnnouncement q
      (blockCoordinates n hn (reconciliationIsometry n hn z y) b)
  rw [reconciliationIsometry, blockDiagonalIsometry_block]
  exact blockAnnouncement_eq_canonical q (z b) (hy b)
end CVQKD.Parallel.Reconciliation
end

/-! The literal total, finite-output eight-dimensional soft-announcement map.
Only its Gaussian reference law is factored. The zero-radius default remains
part of the actual map on every input, including records that later abort. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation

theorem solution (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    (z : RawTargets n) (s : ℝ) (c : Announcement n q) :
    gaussianCellMass n (announce n hn q z) s c = referenceMass n hn q s c :=
  gaussianCellMass_of_ae_isometry n (reconciliationIsometry n hn z)
    (announce_eq_canonical_ae n hn q z) s c
