-- Prove2me | solution 1 for GlobalTheory.T.exists_spherically_complete_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:51:28.707547+00:00
-- url     : https://prove2.me/submissions/8460864a-5061-430f-90c6-f5fcf416acda

import Mathlib
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbedding
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_ea.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbeddingStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3c.hex_4f.Thm_GlobalTheory_TriFrame_exists_local_scf_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K], (p : R) ∈ maximalIdeal R → Cardinal.mk R ≤ Cardinal.continuum → ∃ (C : SCF p) (θ : K →+* ↥C.S), (∀ a, ‖θ (algebraMap R K a)‖ ≤ 1) ∧ ∀ a ∈ maximalIdeal R, ‖θ (algebraMap R K a)‖ < 1 := by
  first | exact @GlobalTheory.TriFrame.exists_local_scf_embedding | exact GlobalTheory.TriFrame.exists_local_scf_embedding | (intros; apply GlobalTheory.TriFrame.exists_local_scf_embedding <;> assumption)
end _root_.GlobalTheory.T
