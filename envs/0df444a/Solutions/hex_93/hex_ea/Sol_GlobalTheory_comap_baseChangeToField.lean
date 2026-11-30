-- Prove2me | solution 1 for GlobalTheory.comap_baseChangeToField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:13:56.835286+00:00
-- url     : https://prove2.me/submissions/0440b71d-77e6-4d1a-8882-43db89f9fe01

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Theorems.hex_42.hex_05.Thm_GlobalTheory_baseChangeToField_naturality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (K S L : Type*) [CommRing R] [Field K] [CommRing S] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra S L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [IsFractionRing R K] [FaithfulSMul S L]
namespace GlobalTheory
theorem _root_.solution (W : Submodule K V) :
    ((W.baseChange L).restrictScalars S).comap (baseChangeToField R K S L V) =
      (W.restrictScalars R).baseChange S := by
  ext x
  have hker : (W.restrictScalars R).baseChange S =
      LinearMap.ker ((W.mkQ.restrictScalars R).baseChange S) :=
    (ker_baseChange_mkQ S (W.restrictScalars R)).symm
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ← ker_baseChange_mkQ L W, hker,
    LinearMap.mem_ker, LinearMap.mem_ker, baseChangeToField_naturality,
    map_eq_zero_iff _ (baseChangeToField_injective R K S L (V ⧸ W))]
end GlobalTheory
