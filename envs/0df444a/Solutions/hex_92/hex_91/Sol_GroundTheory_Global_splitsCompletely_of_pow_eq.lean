-- Prove2me | solution 1 for GroundTheory.Global.splitsCompletely_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:02.500415+00:00
-- url     : https://prove2.me/submissions/f9dad29d-f8a2-4909-88ae-d15a17af3e0f

import Mathlib
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
import Theorems.hex_52.hex_3e.Thm_GroundTheory_Global_algHom_mem_fieldRange_of_pow_eq
import Theorems.hex_58.hex_f1.Thm_GroundTheory_Global_InfinitePlace_splitsCompletely_iff_forall_finrank
import Theorems.hex_f5.hex_44.Thm_GroundTheory_Global_finrank_eq_one_of_tensor_surjective
import Theorems.hex_bc.hex_00.Thm_GroundTheory_Global_splitsCompletely_iff_forall_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Module IntermediateField
open GroundTheory.ProfCoh IdeleGroup IdeleNorm SemiLocal
open scoped TensorProduct NumberField.LiesOver
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
variable [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Global
theorem _root_.solution {a : K} {α : L} (hα : α ^ n = algebraMap K L a)
    (hgen : K⟮α⟯ = ⊤) (v : HeightOneSpectrum (𝓞 K))
    (h : ∃ x : v.adicCompletion K, x ^ n = algebraMap K (v.adicCompletion K) a) :
    SplitsCompletely L v := by
  obtain ⟨x, hx⟩ := h
  rw [splitsCompletely_iff_forall_finrank]
  intro w
  let g := (Pi.evalAlgHom (v.adicCompletion K) _ w).comp (tensorEquiv L v).toAlgHom
  exact finrank_eq_one_of_tensor_surjective g
    ((Function.surjective_eval w).comp (tensorEquiv L v).surjective)
    fun m ↦ algHom_mem_fieldRange_of_pow_eq hα hgen
      ((g.restrictScalars K).comp Algebra.TensorProduct.includeRight) hx m
end GroundTheory.Global
