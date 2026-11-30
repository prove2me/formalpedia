-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.span_eq_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:37.693344+00:00
-- url     : https://prove2.me/submissions/85ac6424-c8a6-42c5-9f1c-dc9379346a6d

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_ZH_DualLattice_mem_span_rows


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
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : Subalgebra o Ω) {J : Type} [Fintype J] [DecidableEq J]
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {A B : Matrix J J Ω} (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (h : B * A = 1) :
    Submodule.span S (Set.range A) = Submodule.span S (Set.range fun i => Pi.single i (1 : Ω)) := by
  have e : (fun i : J => (Pi.single i (1 : Ω) : J → Ω)) = (1 : Matrix J J Ω) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [e]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact (mem_span_rows S _ _).2 ⟨A i, hA i, vecMul_one _⟩
  · rintro _ ⟨i, rfl⟩
    exact (mem_span_rows S _ _).2 ⟨B i, hB i, by rw [← h]; rfl⟩
end GlobalTheory.ZH.MinorBundle
