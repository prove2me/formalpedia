-- Prove2me | solution 1 for NUS.LiveBlocks.promote_heavy_is_light
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:42:49.934038+00:00
-- url     : https://prove2.me/submissions/c402fc52-6bc7-4cee-8695-b54219f59a1e

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace LiveBlocks
theorem _root_.solution {n : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (L : ℕ)
    (v : {v : V // v ∉ B.heavy L}) : ((B.promote (B.heavy L)).block v).card < L := by
  have hv : ¬L ≤ (B.block v.1).card := by
    simpa only [LiveBlocks.heavy, Finset.mem_filter, Finset.mem_univ, true_and] using v.2
  simpa [LiveBlocks.promote] using (Nat.lt_of_not_ge hv)
end LiveBlocks
end NUS
