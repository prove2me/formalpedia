-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_entry_le_norm_archMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:16.784493+00:00
-- url     : https://prove2.me/submissions/3bd1c8d1-41c9-4d6d-964f-e3234887db4c

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (M : ArchMatrix K n) (i j : Fin n) :
    ‖(M : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ ≤ ‖M‖ := by
  let M' : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K) := M
  have hdef : ‖M‖ = ((Finset.univ.sup fun i => ∑ j, ‖M' i j‖₊ : NNReal) : ℝ) :=
    Matrix.linfty_opNorm_def M'
  rw [hdef]
  have h1 : ‖M' i j‖₊ ≤ ∑ j', ‖M' i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖M' i j'‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 := Finset.le_sup (f := fun i => ∑ j', ‖M' i j'‖₊) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.2 (h1.trans h2)
end GroundTheory.Automorphic.CuspidalSpectrum
