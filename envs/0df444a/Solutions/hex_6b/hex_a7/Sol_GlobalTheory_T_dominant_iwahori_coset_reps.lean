-- Prove2me | solution 1 for GlobalTheory.T.dominant_iwahori_coset_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:09:34.83703+00:00
-- url     : https://prove2.me/submissions/e8e619ef-82f5-4528-b417-b8bfb903e721

import Mathlib
import Definitions.hex_3c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetReps
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e3.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantIwahoriCosetRepsStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_CompanionTheory_Casselman_exists_fin_KN_coset_reps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ t : Levi k (Bl d), IsDominant k N J d hd t → ∃ r : ℕ, 0 < r ∧ ∃ x : Fin r → GL (Fin N) k, (∀ i, x i ∈ KN k N J d hd) ∧ ∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ J ⊓ J.map (MulAut.conj (leviEmb k (stdBlocks d hd) t)).toMonoidHom := by
  first | exact @GlobalTheory.CompanionTheory.Casselman.exists_fin_KN_coset_reps | exact GlobalTheory.CompanionTheory.Casselman.exists_fin_KN_coset_reps | (intros; apply GlobalTheory.CompanionTheory.Casselman.exists_fin_KN_coset_reps <;> assumption)
end _root_.GlobalTheory.T
