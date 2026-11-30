-- Prove2me | solution 1 for GlobalTheory.Published.isGLSubmodule_delSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:35:08.848121+00:00
-- url     : https://prove2.me/submissions/6b36bded-dcf2-40ce-95ca-3ed5473f2737

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_Published_span_map_delSq
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (k : Type) [Field k] (N : ℕ) (lam : DomWeight N) :
    IsGLSubmodule k N lam (delSq k N lam) := by
  intro A _ _ g f hf
  rw [span_map_delSq]
  refine (factSqStable A N lam g).2 _ ?_
  rw [← span_map_delSq k A (algebraMap k A)]
  exact Submodule.subset_span ⟨f, hf, rfl⟩
end GlobalTheory.Published
