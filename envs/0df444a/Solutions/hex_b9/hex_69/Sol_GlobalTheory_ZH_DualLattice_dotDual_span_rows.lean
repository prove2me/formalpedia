-- Prove2me | solution 1 for GlobalTheory.ZH.DualLattice.dotDual_span_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:15.049043+00:00
-- url     : https://prove2.me/submissions/be3c4576-c3c9-4473-96b8-5b572534356a

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_ZH_DualLattice_mem_dotDual_span
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.DualLattice
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J]
variable [DecidableEq J]
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open Classical
open Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type}
  [Fintype J]
variable [DecidableEq J]
namespace GlobalTheory.ZH.DualLattice
namespace _root_.GlobalTheory.ZH.DualLattice
theorem _root_.solution {A B : Matrix J J Ω} (h : A * Bᵀ = 1) :
    _root_.GlobalTheory.ZH.DualLattice.dotDual S (Submodule.span S (Set.range A)) =
      Submodule.span S (Set.range B) := by
  ext v
  refine (_root_.GlobalTheory.ZH.DualLattice.mem_dotDual_span S (fun i => A i) v).trans
    ((?_ : _ ↔ _).trans (_root_.GlobalTheory.ZH.DualLattice.mem_span_rows S B v).symm)
  have hBA : Bᵀ * A = 1 := mul_eq_one_comm.mp h
  constructor
  · intro hv
    refine ⟨A *ᵥ v, fun i => hv i, ?_⟩
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  · rintro ⟨c, hc, rfl⟩ i
    have hAc : A *ᵥ (c ᵥ* B) = c := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    show (A *ᵥ (c ᵥ* B)) i ∈ S
    rw [hAc]
    exact hc i
end _root_.GlobalTheory.ZH.DualLattice
end GlobalTheory.ZH.DualLattice
