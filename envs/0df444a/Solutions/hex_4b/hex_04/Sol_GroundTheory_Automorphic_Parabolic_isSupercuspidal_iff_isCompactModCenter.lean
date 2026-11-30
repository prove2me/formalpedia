-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSupercuspidal_iff_isCompactModCenter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:02.964374+00:00
-- url     : https://prove2.me/submissions/487ecf23-86ec-4e7c-9c34-22eea852c716

import Mathlib
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Theorems.hex_62.hex_ba.Thm_GroundTheory_Automorphic_Parabolic_isCompactModCenter_matrixCoeff
import Theorems.hex_bd.hex_fc.Thm_GroundTheory_Automorphic_Parabolic_isSupercuspidal_of_isCompactModCenter
import Theorems.hex_16.hex_04.Thm_GroundTheory_Automorphic_Parabolic_isAdmissible_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π) :
    IsSupercuspidal π ↔ ∀ v : V, ∀ f ∈ smoothVectors (Representation.dual π),
      IsCompactModCenter (matrixCoeff π v f) :=
  ⟨fun hsc v _ hf => isCompactModCenter_matrixCoeff hπ hsc v hf,
    isSupercuspidal_of_isCompactModCenter (isAdmissible_of_isIrreducible hπ)⟩
end GroundTheory.Automorphic.Parabolic
