-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.One.full_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:47.646735+00:00
-- url     : https://prove2.me/submissions/4555a9d4-8399-4a2d-baca-a92aff8d624b

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_87.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FieldNOf
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.One
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.One
theorem _root_.solution (h : RunFin) (hE : Unr E) (hn : 1 ≤ n) (π : Submodule ℂ (UA E n → ℂ)) (hπ : IsAutRepU π)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (hS : S.card ≤ 1) :
    ∃ D : Pre E n, Full π D ∧ ∀ w ∈ S, IsSplitAt w → D.SplitAt π w := by
  classical
  obtain ⟨k, D, hD, hT⟩ := h E hE n hn π hπ S hS
  have key : ∃ j, ∀ w, IsUnramU π w → ¬ IsSplitAt w → InertAt π (D j) w := by
    by_contra hcon
    push Not at hcon
    choose w hw1 hw2 hw3 using hcon
    obtain ⟨j, hj⟩ := hT (Finset.univ.image w)
    exact hw3 j (hj (w j) (Finset.mem_image_of_mem w (Finset.mem_univ j)) (hw1 j) (hw2 j))
  obtain ⟨j, hj⟩ := key
  exact ⟨D j, ⟨(hD j).1, hj⟩, (hD j).2⟩
end PositivityTheory.Rg.BcB.One
