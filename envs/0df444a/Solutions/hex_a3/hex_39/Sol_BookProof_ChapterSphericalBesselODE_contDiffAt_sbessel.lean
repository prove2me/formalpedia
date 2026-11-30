-- Prove2me | solution 1 for BookProof.ChapterSphericalBesselODE.contDiffAt_sbessel
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T15:28:44.119602+00:00
-- url     : https://prove2.me/submissions/3754424c-ad11-4b43-8e7b-39a1d1436277

-- Generated from ChapterSphericalBesselODE.lean — solution of BookProof.ChapterSphericalBesselODE.contDiffAt_sbessel
import Mathlib
import Definitions.hex_98.hex_b9.Def_ChapterSphericalBesselODE
import Theorems.hex_86.hex_c4.Thm_BookProof_ChapterSphericalBesselODE_sbessel_eq
import Theorems.hex_32.hex_ce.Thm_BookProof_ChapterSphericalBesselODE_contDiffOn_gIter
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
open BookProof.ChapterSphericalBesselODE




open BookProof.ChapterSphericalBessel

set_option maxHeartbeats 1000000 in
theorem solution (l : ℕ) {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 2 (sbessel l) x := by

  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (gIter l) x :=
    (contDiffOn_gIter l).contDiffAt (isOpen_ne.mem_nhds hx)
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => s ^ l) x := (contDiff_id.pow l).contDiffAt
  have hmul : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => s ^ l * gIter l s) x := hpow.mul hg
  have hfun : sbessel l = fun s : ℝ => s ^ l * gIter l s := by
    funext s; rw [sbessel_eq]
  rw [hfun]
  exact hmul.of_le ENat.LEInfty.out
