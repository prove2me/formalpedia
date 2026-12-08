-- Prove2me | solution 3 for ChromaticReconstruction.leafExt_adj_inl_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:06.700648+00:00
-- url     : https://prove2.me/submissions/963e33d5-5581-46b4-be16-ec9b2fd921b4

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
    (leafExt S m).Adj (.inl i) (.inr l) ↔ l.1 = i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold leafExt; try unfold Adj; try unfold inl; first | tauto | simp_all | grind | aesop)
