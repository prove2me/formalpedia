-- Prove2me | solution 1 for GlobalTheory.FitHecke.sameO_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:05:01.195387+00:00
-- url     : https://prove2.me/submissions/4333c937-9922-44e9-a980-54b9403688ee

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (i i' : D.nd.Loc) (hj : D.nd.j i = D.nd.j i') (hw : D.nd.w i = D.nd.w i') :
    ∃ φ : D.nd.O i ≃+* D.nd.O i', ∀ z, iotaOC D i z = iotaOC D i' (φ z) := by
  have hi := mem_locs_self (D := D) i
  have hi' : i' ∈ D.nd.locs (D.nd.j i) (D.nd.w i) := (D.nd.locs_mem _ _ i').2 ⟨hj.symm, hw.symm⟩
  refine ⟨(T.phO _ _ i hi).trans (T.phO _ _ i' hi').symm, fun z => ?_⟩
  rw [T.iotaC_coh _ _ i hi, T.iotaC_coh _ _ i' hi', RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
end GlobalTheory.FitHecke
