-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:07:49.265085+00:00
-- url     : https://prove2.me/submissions/3ade68ae-cbe0-4365-b8f9-5ac470bfa405

import Definitions.hex_49.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyT
import Definitions.hex_57.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_Assembly
import Theorems.hex_0d.hex_5a.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_Tlin_injective
import Theorems.hex_29.hex_e4.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_Tf_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped ComplexOrder Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps
open AsmT
namespace PositivityTheory.Rg.Sw.FFTSteps
theorem _root_.solution : Assembly := by
  intro hS hE hA hP ι A B _ _ _ _ p hp
  have hpI : IsInv p := fun u hu => hp u hu
  have hsurj := LinearMap.injective_iff_surjective.mp (Tlin_injective (ι := ι) (A := A) (B := B) hS hE hA hP p.totalDegree)
  obtain ⟨q, hq⟩ := hsurj ⟨p, Submodule.mem_inf.mpr ⟨(mem_restrictTotalDegree _ _ _).mpr le_rfl, hpI⟩⟩
  have h : Tf hA (q : PV ι A B) = p := congrArg Subtype.val hq
  rw [← h]
  exact Tf_mem hS hA _
end PositivityTheory.Rg.Sw.FFTSteps
