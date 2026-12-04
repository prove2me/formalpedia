-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.parts_sand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:54.11662+00:00
-- url     : https://prove2.me/submissions/1a4d795c-05ba-49de-9b9f-db1e8cd9e63f

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_d5.hex_18.Thm_P2M_Formalism_L2_GlobalTheoryTheory_DivPassage2_sum_mulVec__773590f82cf2
import Theorems.hex_11.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_mem_range_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (hE : ∑ s, A.es s = 1)
    (hI : ∀ s, ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.es s *ᵥ x) ∈ A.Rg)
    (hO1 : ∀ s, A.es s * A.es s = A.es s) (P : Matrix (Fin A.Dg) (Fin A.Dg) K)
    (hPP : P * P = P) (hc : ∀ s, A.es s * P = P * A.es s) :
    ∀ x ∈ A.partLat P, ((A.G : ℕ) : 𝓞 K) • x ∈ ⨆ s, A.partLat (P * A.es s) := by
  intro x hx
  have hPx : P *ᵥ x = x := (mem_range_idem hPP).1 hx.2
  have hsum : x = ∑ s, A.es s *ᵥ x := by
    rw [← sum_mulVec', hE, Matrix.one_mulVec]
  rw [hsum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  refine Submodule.mem_iSup_of_mem s ⟨hI s x hx.1, ?_⟩
  have hr : A.es s *ᵥ x ∈ LinearMap.range (P * A.es s).mulVecLin := by
    refine ⟨A.es s *ᵥ x, ?_⟩
    show (P * A.es s) *ᵥ (A.es s *ᵥ x) = A.es s *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hO1 s, ← hc s, ← Matrix.mulVec_mulVec, hPx]
  exact ((LinearMap.range (P * A.es s).mulVecLin).restrictScalars (𝓞 K)).smul_mem _ hr
end Formalism.L2.GlobalTheoryTheory.DivPassage2
