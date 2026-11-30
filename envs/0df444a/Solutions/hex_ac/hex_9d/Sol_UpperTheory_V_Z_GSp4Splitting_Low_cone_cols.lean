-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.Low.cone_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:36.183836+00:00
-- url     : https://prove2.me/submissions/d0f3bf61-f7f1-42e3-944a-fe20fff140c2

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Theorems.hex_ff.hex_fd.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_sum
import Theorems.hex_8e.hex_c2.Thm_UpperTheory_V_Z_GSp4Splitting_Low_cone_maps
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ}
namespace UpperTheory.V.Z.GSp4Splitting.Low
theorem _root_.solution {P C : Type} [DecidableEq C] (col : P → C) (b I : P → Fin n) (S : Finset P)
    (hS : ∀ p q, col p = col q → p ∈ S → q ∈ S) (hb : IsTab col b) (hI : ∀ p q, col p = col q → I p = I q → p = q) :
    Cone (∑ p ∈ S, (ev (I p) - ev (b p))) ∧ Cone (∑ p ∈ S, (ev (b p).rev - ev (I p))) := by
  have inj : ∀ (f : P → Fin n), (∀ p q, col p = col q → f p = f q → p = q) → ∀ c,
      Set.InjOn f (S.filter fun p => col p = c) := fun f hf c p hp q hq e =>
    hf p q ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) e
  have up : ∀ c, ∀ q ∈ S.filter (fun p => col p = c), ∀ i, b q < i → ∃ r ∈ S.filter (fun p => col p = c), b r = i := by
    intro c q hq i hi
    obtain ⟨r, hr, e⟩ := hb.2 q i hi
    exact ⟨r, mem_filter.2 ⟨hS q r hr.symm (mem_filter.1 hq).1, hr.trans (mem_filter.1 hq).2⟩, e⟩
  constructor
  · rw [← sum_fiberwise_of_maps_to (g := col) (t := S.image col) fun p hp => mem_image_of_mem _ hp]
    refine cone_sum _ _ fun c _ => cone_maps _ _ _ (inj I hI c) (inj b hb.1 c) fun p _ h1 q hq _ => ?_
    rcases lt_trichotomy (I p) (b q) with h | h | h
    · exact h
    · exact absurd h.symm (h1 q hq)
    · obtain ⟨r, hr, e⟩ := up c q hq _ h
      exact absurd e (h1 r hr)
  · rw [← sum_fiberwise_of_maps_to (g := col) (t := S.image col) fun p hp => mem_image_of_mem _ hp]
    refine cone_sum _ _ fun c _ => cone_maps _ (fun p => (b p).rev) _
      (inj _ (fun p q h e => hb.1 p q h (Fin.rev_injective e)) c) (inj I hI c) fun p hp _ q _ h2 => ?_
    rcases lt_trichotomy (b p).rev (I q) with h | h | h
    · exact h
    · exact absurd h (h2 p hp)
    · obtain ⟨r, hr, e⟩ := up c p hp (I q).rev (Fin.lt_rev_iff.1 h)
      exact absurd (by rw [e, Fin.rev_rev]) (h2 r hr)
end UpperTheory.V.Z.GSp4Splitting.Low
