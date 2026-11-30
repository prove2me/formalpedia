-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.Oasm.comp_mem_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:01:45.395842+00:00
-- url     : https://prove2.me/submissions/0052c2b8-3552-4bf6-a8da-83b161f1eb08

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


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
attribute [local instance] PositivityTheory.RgUd.T.Nil.Orb.Oasm.t2SpaceLocalField
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.T.Nil.Orb.Oasm
theorem _root_.solution (h : Sp k n ≃ₜ Sp k n) {U : Set (Sp k n)} {f : Sp k n → ℂ} (hf : f ∈ supportedIn U) :
    (fun p => f (h p)) ∈ supportedIn (h ⁻¹' U) :=
  ⟨⟨hf.1.1.comp_continuous h.continuous, hf.1.2.comp_homeomorph h⟩, fun _ hx => hf.2 hx⟩
end PositivityTheory.RgUd.T.Nil.Orb.Oasm
