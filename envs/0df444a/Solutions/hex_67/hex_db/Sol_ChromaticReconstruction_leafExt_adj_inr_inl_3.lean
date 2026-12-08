-- Prove2me | solution 3 for ChromaticReconstruction.leafExt_adj_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:35:06.775537+00:00
-- url     : https://prove2.me/submissions/9f4f9657-323e-4f28-96f6-454bb65e17dc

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold leafExt; try unfold Adj; try unfold inr; first | tauto | simp_all | grind | aesop)
