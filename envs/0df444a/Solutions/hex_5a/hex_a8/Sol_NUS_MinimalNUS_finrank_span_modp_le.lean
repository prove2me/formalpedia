-- Prove2me | solution 1 for NUS.MinimalNUS.finrank_span_modp_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:39.938684+00:00
-- url     : https://prove2.me/submissions/286285eb-97f9-49ae-92e1-6867be1397db

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_df.hex_30.Thm_NUS_MinimalNUS_colLat_orth
import Theorems.hex_63.hex_54.Thm_NUS_MinimalNUS_finrank_ker_Bt
import Theorems.hex_78.hex_17.Thm_NUS_MinimalNUS_mem_ker_Bt_of_orth

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing) :
    Module.finrank (ZMod p)
      (Submodule.span (ZMod p) (Set.range (fun t => modp p (S.rho P t)))) ≤ n - 2 := by
  have hsub : Submodule.span (ZMod p) (Set.range (fun t => modp p (S.rho P t))) ≤
      LinearMap.ker (Bt S).mulVecLin := by
    rw [Submodule.span_le]
    rintro y ⟨t, rfl⟩
    have horth := S.colLat_orth P (Submodule.subset_span (Set.mem_range_self t))
    exact S.mem_ker_Bt_of_orth horth.1 horth.2
  calc Module.finrank (ZMod p) (Submodule.span (ZMod p) _)
      ≤ Module.finrank (ZMod p) (LinearMap.ker (Bt S).mulVecLin) :=
        Submodule.finrank_mono hsub
    _ = n - 2 := finrank_ker_Bt S
end NUS.MinimalNUS
