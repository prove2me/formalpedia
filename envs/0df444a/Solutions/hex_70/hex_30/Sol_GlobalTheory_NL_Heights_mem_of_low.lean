-- Prove2me | solution 1 for GlobalTheory.NL.Heights.mem_of_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:05:02.141489+00:00
-- url     : https://prove2.me/submissions/b13ca99c-b03f-4188-b4d5-0694a357bd3e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_41.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSum
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Theorems.hex_1e.hex_80.Thm_GlobalTheory_NL_Heights_const_on
import Theorems.hex_b0.hex_84.Thm_GlobalTheory_NL_Heights_single_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Heights
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace GlobalTheory.NL.Heights
theorem _root_.solution {M' : Type} [AddCommGroup M'] [Module L M'] (ι : M →ₗ[L] M') (D : Submodule L M)
    (Fl : ℤ → Submodule L M') (Λ : Submodule L (ℤ → M))
    (hΛ : ∀ f, f ∈ Λ ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k, f k ∈ D ∧ ι (f k) ∈ Fl (-k))
    (hF : Full D Λ) (μ : ℕ) (hμ : ∀ a < -(μ : ℤ), Fl (a + 1) = Fl a) (f : ℤ → M) (hf : ∀ k, f k ∈ D)
    (h0 : ∀ k < (μ : ℤ), f k = 0) : f ∈ Λ := by
  obtain ⟨m, hm⟩ := hF
  refine (hΛ f).2 ⟨⟨μ, h0⟩, fun k => ⟨hf k, ?_⟩⟩
  by_cases hk : k < μ
  · rw [h0 k hk, map_zero]
    exact Submodule.zero_mem _
  · have h1 := (((hΛ _).1 (hm (Pi.single (max (m : ℤ) k) (f k)) (single_mem (hf k) _)
      fun j hj => Pi.single_eq_of_ne (by omega) _)).2 (max (m : ℤ) k)).2
    rw [Pi.single_eq_same] at h1
    rw [const_on Fl (-(max (m : ℤ) k)) (-k) (by omega) fun c _ h2 => hμ c (by omega)]
    exact h1
end GlobalTheory.NL.Heights
