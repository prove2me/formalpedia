-- Prove2me | solution 1 for AmortChanDiv.lemma_25
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:49:41.11547+00:00
-- url     : https://prove2.me/submissions/855c9f37-acb6-4c23-afe7-30557633370c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Theorems.hex_90.hex_aa.Thm_AmortChanDiv_lemma_26

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

open AmortChanDiv
open RegChannelRenyi (IsDensity)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem solution {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i)) :
    amortD relEntF (cqChannel ν) (cqChannel μ) = ⨆ i, relEnt (ν i) (μ i) := by
  have h26 := (AmortChanDiv.lemma_26 ν μ hν hμ).2 1 (by norm_num)
  have hfam : sandF 1 = relEntF := by
    funext d _ _ ρ σ
    simp [sandF, sandwiched, relEntF]
  have hpt : (fun i => sandwiched 1 (ν i) (μ i)) = (fun i => relEnt (ν i) (μ i)) := by
    funext i
    simp [sandwiched]
  rw [hfam, hpt] at h26
  exact h26
