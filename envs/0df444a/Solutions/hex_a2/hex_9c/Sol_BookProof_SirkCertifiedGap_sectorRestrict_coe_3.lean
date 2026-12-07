-- Prove2me | solution 3 for BookProof.SirkCertifiedGap.sectorRestrict_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:10.057106+00:00
-- url     : https://prove2.me/submissions/278795fc-3421-4aa6-a132-12f7f27e91d9

-- Generated from ChapterSirkCertifiedGap.lean — theorem BookProof.SirkCertifiedGap.sectorRestrict_coe
import Mathlib
import Definitions.hex_3a.hex_07.Def_ChapterSirkCertifiedGap
open BookProof.SirkCertifiedGap










noncomputable section


open scoped InnerProductSpace
open Finset Filter Topology
open BookProof.SirkFinitePrecision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
theorem solution {T P : E →ₗ[ℂ] E} {s : ℝ} (hcomm : ∀ x, T (P x) = P (T x))
    (y : paritySector P s) : ((sectorRestrict T P s hcomm) y : E) = T (y : E) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
