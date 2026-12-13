-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.KFin.Flag.coe_projP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:24.440386+00:00
-- url     : https://prove2.me/submissions/b21560f0-5000-4fea-a704-005fb8f23239

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
theorem solution (H : IsHerm c h) {x y : V} (hy : IsHyp h x y) (z : V) :
    (projP H hy z : V) = projV H x y z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold projV; first | rfl | simp_all | ring | omega | grind | aesop)
