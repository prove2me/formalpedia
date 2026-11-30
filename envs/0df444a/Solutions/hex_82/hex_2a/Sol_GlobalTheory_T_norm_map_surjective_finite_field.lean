-- Prove2me | solution 1 for GlobalTheory.T.norm_map_surjective_finite_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:59:59.322224+00:00
-- url     : https://prove2.me/submissions/2843127a-37c6-4673-8153-418247c632bb

import Mathlib
import Definitions.hex_a6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLatticePrimeScaling
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMapSurjectiveFiniteField
import Theorems.hex_c7.hex_08.Thm_GlobalTheory_Shin_NormSurj_nrm_surj_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (γ : GL (Fin n) F), ∃ δ : GL (Fin n) F', (δ : Matrix (Fin n) (Fin n) F') ∈ Algebra.adjoin F' {((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F')} ∧ nrm s δ = incl F F' n γ := by
  first | (exact @GlobalTheory.Shin.NormSurj.nrm_surj_adjoin) | (exact GlobalTheory.Shin.NormSurj.nrm_surj_adjoin) | (intros; apply GlobalTheory.Shin.NormSurj.nrm_surj_adjoin  <;> assumption)
end _root_.GlobalTheory.T
