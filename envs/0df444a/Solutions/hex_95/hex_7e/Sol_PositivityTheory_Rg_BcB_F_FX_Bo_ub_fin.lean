-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.Bo.ub_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:52.348178+00:00
-- url     : https://prove2.me/submissions/e26d279f-bfdf-475e-8aaa-bb36080f023c

import Definitions.hex_fe.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_FinReps
import Definitions.hex_dd.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_PreEquivSymm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.F.FX.Bo
theorem _root_.solution {α ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] (T : Finset α) (f : ∀ i, κ i → α → ℕ) :
    ∃ m, ∀ i k, ∀ w ∈ T, f i k w ≤ m := by
  refine ⟨∑ i, ∑ k, ∑ w ∈ T, f i k w, fun i k w hw => ?_⟩
  calc f i k w ≤ ∑ w' ∈ T, f i k w' := Finset.single_le_sum (f := fun w' => f i k w') (fun _ _ => Nat.zero_le _) hw
    _ ≤ ∑ k', ∑ w' ∈ T, f i k' w' := Finset.single_le_sum (f := fun k' => ∑ w' ∈ T, f i k' w') (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ ∑ i', ∑ k', ∑ w' ∈ T, f i' k' w' := Finset.single_le_sum (f := fun i' => ∑ k', ∑ w' ∈ T, f i' k' w') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
end PositivityTheory.Rg.BcB.F.FX.Bo
