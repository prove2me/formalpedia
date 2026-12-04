-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.keyL_inj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T04:21:39.391941+00:00
-- url     : https://prove2.me/submissions/c7a4e4ca-c889-4a5a-baea-5623480af9ae

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_e3.hex_be.Thm_CompanionTheory_D_LK_Car_key_inj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}


open Finset


open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)

variable {n : ℕ}

theorem key_lt' (p : Pos n) : CompanionTheory.D.LK.key p < (n + 1) * (n + 1) := by
  unfold CompanionTheory.D.LK.key
  have h1 := p.1.1.2
  have h2 := p.1.2.2
  nlinarith

theorem solution {i j : Lt n} (h : keyL i = keyL j) : i = j := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  have hi := key_lt' i
  have hj := key_lt' j
  cases a <;> cases b <;> simp only [keyL, Bool.false_eq_true, if_false, if_true, zero_add] at h
  · rw [CompanionTheory.D.LK.Car.key_inj (Nat.add_left_cancel h)]
  · omega
  · omega
  · rw [CompanionTheory.D.LK.Car.key_inj h]
