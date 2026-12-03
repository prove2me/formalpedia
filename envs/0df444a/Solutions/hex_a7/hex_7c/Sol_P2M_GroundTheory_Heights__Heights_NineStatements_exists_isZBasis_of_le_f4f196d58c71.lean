-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:45:17.531038+00:00
-- url     : https://prove2.me/submissions/658625f0-acf4-4243-98b7-3f6e45e70394

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_de.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ExistsIsZBasisOfLe
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Module
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution {Em : Type} [Field Em] [NumberField Em] {N : ℕ}
    {I L : Submodule (𝓞 Em) (Fin N → Em)} (hIL : I ≤ L) (hfg : (L.restrictScalars ℤ).FG) :
    ∃ m, ∃ b : Fin m → Fin N → Em, IsZBasis I b := by
  have hle : I.restrictScalars ℤ ≤ L.restrictScalars ℤ := hIL
  haveI : Module.Finite ℤ (L.restrictScalars ℤ) := Module.Finite.iff_fg.2 hfg
  haveI : Module.Finite ℤ (I.restrictScalars ℤ) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let bI := Module.finBasis ℤ (I.restrictScalars ℤ)
  refine ⟨_, fun k => (bI k : Fin N → Em), ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact bI.linearIndependent.map' (I.restrictScalars ℤ).subtype (Submodule.ker_subtype _)
  · have h := congrArg Subtype.val (bI.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hsp : Submodule.span ℤ (Set.range fun k => (bI k : Fin N → Em)) ≤ I.restrictScalars ℤ :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (bI k).2)
    exact hsp hx
end GroundTheory.Heights₂.Heights.NineStatements
