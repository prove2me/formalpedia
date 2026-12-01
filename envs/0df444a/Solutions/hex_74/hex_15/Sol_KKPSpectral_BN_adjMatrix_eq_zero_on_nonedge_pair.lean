-- Prove2me | solution 1 for KKPSpectral.BN.adjMatrix_eq_zero_on_nonedge_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:32.502551+00:00
-- url     : https://prove2.me/submissions/966d2633-d36d-42df-9153-ff9b9188e1e8

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j)
    {a b : V} (ha : a ∈ ({i, j} : Finset V)) (hb : b ∈ ({i, j} : Finset V)) :
    G.adjMatrix ℝ a b = 0 := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with hab
  · exfalso
    have habne : a ≠ b := hab.ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact habne rfl
    · exact hna hab
    · exact hna hab.symm
    · exact habne rfl
  · rfl
end BN
