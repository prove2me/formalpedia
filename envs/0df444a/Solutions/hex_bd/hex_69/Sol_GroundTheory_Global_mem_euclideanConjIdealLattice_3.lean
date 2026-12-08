-- Prove2me | solution 3 for GroundTheory.Global.mem_euclideanConjIdealLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:09.919564+00:00
-- url     : https://prove2.me/submissions/8d8cd776-9484-4a79-b497-cdcdff1fc9be

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_53.hex_22.Def_GroundTheory_GlobalFields_TateThesis_LatticePoissonBasic
import Definitions.hex_6c.hex_35.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical RealInnerProductSpace nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
theorem solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (u : euclidean.mixedSpace K) :
    u ∈ euclideanConjIdealLattice K I ↔ (mixedToEuclideanConj K).symm u ∈ idealLattice K I := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold euclideanConjIdealLattice; try unfold mixedToEuclideanConj; try unfold symm; first | tauto | simp_all | grind | aesop)
