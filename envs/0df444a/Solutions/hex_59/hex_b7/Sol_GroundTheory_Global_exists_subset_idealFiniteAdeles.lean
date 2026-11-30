-- Prove2me | solution 1 for GroundTheory.Global.exists_subset_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:42.016745+00:00
-- url     : https://prove2.me/submissions/6eda133c-8d03-4d46-9a3a-39b6bc0b7bde

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Theorems.hex_04.hex_84.Thm_GroundTheory_Global_idealFiniteAdeles_subset
import Theorems.hex_90.hex_a9.Thm_GroundTheory_Global_exists_mem_idealFiniteAdeles
import Theorems.hex_e3.hex_27.Thm_GroundTheory_Global_isOpen_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero
namespace GroundTheory.Global
theorem _root_.solution {C : Set (FiniteAdeleRing (𝓞 K) K)} (hC : IsCompact C) :
    ∃ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ, C ⊆ idealFiniteAdeles L := by
  have hcov : C ⊆ ⋃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (idealFiniteAdeles J : Set (FiniteAdeleRing (𝓞 K) K)) :=
    fun a _ ↦ Set.mem_iUnion.2 (exists_mem_idealFiniteAdeles a)
  have hdir : Directed (· ⊆ ·) fun J : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
      (idealFiniteAdeles J : Set (FiniteAdeleRing (𝓞 K) K)) := fun I J ↦
    ⟨fractionalIdealSupUnit I J, idealFiniteAdeles_subset le_sup_left, idealFiniteAdeles_subset le_sup_right⟩
  exact hC.elim_directed_cover _ (fun J ↦ isOpen_idealFiniteAdeles J) hcov hdir
end GroundTheory.Global
