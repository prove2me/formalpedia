-- Prove2me | solution 1 for GraphProblems.exists_toN
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:55:32.544906+00:00
-- url     : https://prove2.me/submissions/dbf5f8d4-8afd-49aa-8c78-b61631037dfd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f6.hex_78.Def_CountKSatStatement
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine

set_option autoImplicit false
section
section
open GraphProblems
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat
namespace GraphProblems
theorem _root_.solution {N : ℕ} {ψ : Fml} (h : ∀ C ∈ ψ, ∀ l ∈ C, l.1 < N) : ∃ φ : Sat3.CNF N, Decode.toN φ = ψ := by
  refine ⟨ψ.pmap (fun C hC => C.pmap (fun l hl => ((⟨l.1, hl⟩ : Fin N), l.2)) hC) h, ?_⟩
  unfold Decode.toN
  rw [List.map_pmap]
  conv_rhs => rw [← List.map_id ψ]
  rw [← List.pmap_eq_map (p := fun C => ∀ l ∈ C, l.1 < N) (H := h)]
  refine List.pmap_congr_left ψ fun C _ hC _ => ?_
  rw [List.map_pmap]
  conv_rhs => rw [id, ← List.map_id C]
  rw [← List.pmap_eq_map (p := fun l : ℕ × Bool => l.1 < N) (H := hC)]
  exact List.pmap_congr_left C fun l _ _ _ => rfl
end GraphProblems
