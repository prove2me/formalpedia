-- Prove2me | solution 1 for FactorialHypergraph.dvd_fq_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:19:09.778329+00:00
-- url     : https://prove2.me/submissions/5ecd51e7-8f93-4eaf-baf2-e12e1b7c0b99

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_57.hex_8f.Thm_FactorialHypergraph_fq_modEq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {d i j : ℕ} (h : i ≡ j [MOD d]) : d ∣ fq i ↔ d ∣ fq j := by
  constructor <;> intro hd
  · exact Nat.modEq_zero_iff_dvd.mp (((fq_modEq h).symm).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · exact Nat.modEq_zero_iff_dvd.mp ((fq_modEq h).trans (Nat.modEq_zero_iff_dvd.mpr hd))
end FactorialHypergraph
