-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Oasm.isClosed_diff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:09:15.874262+00:00
-- url     : https://prove2.me/submissions/39647fb3-f90b-4f8e-985f-5201ec48b281

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Theorems.hex_75.hex_be.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isOpen_UU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instT2k3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCk3
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.instSCM3
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.T.Nil.Orb.Oasm
theorem _root_.solution {D O : Set (Sp k n)} (hD : IsClosed D) (hO : O ⊆ UU)
    (h : IsClosed {u : (UU : Set (Sp k n)) | u.1 ∈ D \ O}) : IsClosed (D \ O) := by
  obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.1 h
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxD : x ∈ D := closure_minimal Set.sdiff_subset hD hx
  by_contra hxn
  have hxO : x ∈ O := by
    by_contra h'
    exact hxn ⟨hxD, h'⟩
  have hxU : x ∈ UU := hO hxO
  have hsub : D \ O ⊆ F ∪ UUᶜ := by
    intro q hq
    by_cases hqU : q ∈ UU
    · left
      have : (⟨q, hqU⟩ : (UU : Set (Sp k n))) ∈ {u : (UU : Set (Sp k n)) | u.1 ∈ D \ O} := hq
      rw [← hFeq] at this
      exact this
    · right
      exact hqU
  rcases closure_minimal hsub (hF.union isOpen_UU.isClosed_compl) hx with hxF | hxU'
  · have : (⟨x, hxU⟩ : (UU : Set (Sp k n))) ∈ Subtype.val ⁻¹' F := hxF
    rw [hFeq] at this
    exact hxn this
  · exact hxU' hxU
end PositivityTheory.RgUd.T.Nil.Orb.Oasm
