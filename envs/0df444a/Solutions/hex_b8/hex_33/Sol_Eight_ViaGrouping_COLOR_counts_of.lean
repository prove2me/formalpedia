-- Prove2me | solution 1 for Eight.ViaGrouping.COLOR_counts_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:49:21.024867+00:00
-- url     : https://prove2.me/submissions/b67aaaca-6817-4bb3-a7b5-9dc116dfdf7d

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8a.hex_7b.Def_Eight_Cor_Graph
import Definitions.hex_43.hex_8e.Def_Eight_ViaGrouping_CorDefs2
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Definitions.hex_e9.hex_11.Def_GraphProblems_Blocks
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Mathlib.Tactic
import Definitions.hex_e9.hex_11.Def_Eight_ViaGrouping_CorGraph
import Theorems.hex_ba.hex_d3.Thm_Eight_color_counts
import Theorems.hex_f1.hex_a8.Thm_GraphProblems_readC_polyT
import Theorems.hex_1c.hex_16.Thm_GraphProblems_stAdj
import Theorems.hex_c0.hex_ba.Thm_GraphProblems_stCertForm
import Theorems.hex_a6.hex_29.Thm_GraphProblems_stCertRead
import Theorems.hex_10.hex_d1.Thm_GraphProblems_stColor
import Theorems.hex_8e.hex_00.Thm_GraphProblems_stRead1
import Theorems.hex_6e.hex_de.Thm_GraphProblems_stShapeColor


set_option autoImplicit false
section
section
open Eight Eight.ViaGrouping
open Groundwork Groundwork.Prog Groundwork.Stepped Paper CountKSat GraphProblems Finset Turing
variable {En : ℕ → ℕ → ℕ → StepMachine (List Unit × Fml) (List Bool)}
namespace Eight.ViaGrouping
theorem _root_.solution (h : EngineCounts En) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) : ∃ ℓ τ : ℕ, PolyTimeSteps (Stepped.mapIn (readC k) (En (max k 2) ℓ τ)) ∧
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ T : ℕ, (Stepped.mapIn (readC k) (En (max k 2) ℓ τ)).Runs (code G) T (c * (n + 2) ^ c) (SatK.binary (n * k) (numColorings G k)) ∧ (T : ℝ) ≤ c * (2 : ℝ) ^ (δ * n) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ℓ, τ, ⟨hE⟩, c, hc⟩ := h (max k 2) (le_max_of_le_right (by norm_num)) (δ / k) (by positivity)
  refine ⟨ℓ, τ, ⟨IsPolyT.mapIn (M := En (max k 2) ℓ τ) (readC_polyT stCertRead stCertForm k)⟩, c * k ^ c + c, fun n G => ?_⟩
  have h := color_counts stRead1 stShapeColor k hk hc n G
  rwa [stColor stAdj k n G] at h
end Eight.ViaGrouping
