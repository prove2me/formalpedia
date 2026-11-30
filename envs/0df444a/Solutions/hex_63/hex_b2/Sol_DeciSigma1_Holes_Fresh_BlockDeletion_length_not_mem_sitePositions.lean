-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.BlockDeletion.length_not_mem_sitePositions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:29:45.689838+00:00
-- url     : https://prove2.me/submissions/13d0dc2c-465a-4897-a9fe-2f0f92b6392f

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_13.hex_d9.Def_LeanPool_DeciSigma1_Holes_Fresh_Parsing
public import Definitions.hex_02.hex_05.Def_LeanPool_DeciSigma1_Words_Deletion
public import Mathlib.Data.Finset.Max
public import Definitions.hex_01.hex_65.Def_LeanPool_DeciSigma1_Holes_Fresh_Deletion
public import Theorems.hex_dd.hex_07.Thm_DeciSigma1_Holes_Fresh_mem_sitePositions
public import Theorems.hex_4f.hex_c0.Thm_DeciSigma1_Holes_Fresh_BlockDeletion_site_valid

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers DeciSigma1.Words
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ}
variable {S : Type} [Fintype S]
open DeciSigma1.Holes.Fresh.BlockDeletion
variable {T : Table α S k} {W : Fin k → List α} {t : ℕ} (m : BlockDeletion T W t)
namespace DeciSigma1.Holes.Fresh.BlockDeletion
theorem _root_.solution (l : Fin k) :
    (W l).length ∉ sitePositions m.deletionLength (m.sites l) := by
  intro h
  obtain ⟨c, hc, h1, h2⟩ := mem_sitePositions.mp h
  have := (m.site_valid hc).2.1
  omega
end DeciSigma1.Holes.Fresh.BlockDeletion
