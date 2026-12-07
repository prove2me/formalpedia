-- Prove2me | solution 2 for ChromaticReconstruction.leafExt_adj_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:10.636904+00:00
-- url     : https://prove2.me/submissions/9e3eb48f-4500-47e6-adb4-fd0f4b4cb064

import Definitions.hex_f6.hex_d3.Def_RequestProject_PhiFormula
import Definitions.hex_c2.hex_c4.Def_RequestProject_LeafExtMaster
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {K : Type*} [Fintype K] (S : SimpleGraph K) (m : K → ℕ)
variable {S m}
omit [Fintype K]
theorem solution {i : K} {l : Σ i, Fin (m i)} :
    (leafExt S m).Adj (.inr l) (.inl i) ↔ l.1 = i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
