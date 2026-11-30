-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.subHLat_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:45:57.704949+00:00
-- url     : https://prove2.me/submissions/0394361d-257a-4492-9fbb-7ad987ab7124

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Theorems.hex_cc.hex_21.Thm_GlobalTheory_Mem_DivInhab_subHLat_map
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (A : HLat K) (hA : A.Good) (U : Submodule K A.V) {d : ℕ} (c : Module.Basis (Fin d) K U)
    (Y : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ v, IsUnit (Y v).det) : (subHLat A U c Y).Good := by
  refine ⟨hY, ?_, ?_⟩
  · refine Submodule.fg_of_fg_map_injective (U.subtype.restrictScalars (𝓞 K)) U.injective_subtype ?_
    rw [subHLat_map]
    exact hA.2.1.of_le inf_le_left
  · rw [eq_top_iff]
    rintro x -
    have hx : (x : A.V) ∈ Submodule.span K (A.L : Set A.V) := by rw [hA.2.2]; trivial
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 K)) K _ _ hx
    rw [Submodule.span_eq] at ht
    have ht0 : ((t : 𝓞 K) : K) ≠ 0 := by
      have := nonZeroDivisors.coe_ne_zero t
      exact_mod_cast this
    have h1 : ((t : 𝓞 K) : K) • x ∈ Submodule.span K ((subHLat A U c Y).L : Set U) := by
      refine Submodule.subset_span ?_
      show ((t : 𝓞 K) : K) • (x : A.V) ∈ A.L
      have : ((t : 𝓞 K) : K) • (x : A.V) = (t : 𝓞 K) • (x : A.V) := algebraMap_smul K (t : 𝓞 K) (x : A.V)
      rw [this]; exact ht
    exact (Submodule.smul_mem_iff _ ht0).1 h1
end GlobalTheory.Mem.DivInhab
