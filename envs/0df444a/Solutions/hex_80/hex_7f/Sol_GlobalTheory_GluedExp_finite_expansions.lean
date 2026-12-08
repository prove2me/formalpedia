-- Prove2me | solution 1 for GlobalTheory.GluedExp.finite_expansions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:18:41.84558+00:00
-- url     : https://prove2.me/submissions/ec67ea40-d12c-47e7-acbf-9fb53ce69e98

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_93.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalField
import Theorems.hex_76.hex_4b.Thm_GlobalTheory_GluedExp_glued_col
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_GluedExp_glued_sum
import Theorems.hex_d0.hex_0f.Thm_GlobalTheory_GluedExp_glued_row
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_GluedExp_last_ker
import Theorems.hex_0f.hex_7a.Thm_GlobalTheory_GluedExp_last_lat
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_db.hex_94.Thm_GlobalTheory_LastSteps_cosetInd_eq
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_LastSteps_datum_eq
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_LastSteps_dual_ext
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_LastSteps_exists_dual
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_LastSteps_exists_lifts
import Theorems.hex_c0.hex_ae.Thm_GlobalTheory_LastSteps_finsum_ofDual
import Theorems.hex_56.hex_a1.Thm_GlobalTheory_LastSteps_finsum_split
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_LastSteps_inDual_of_lifts
import Theorems.hex_5b.hex_d7.Thm_GlobalTheory_LastSteps_lastPair_hasVal
import Theorems.hex_ce.hex_0c.Thm_GlobalTheory_LastSteps_lifts_unique
import Theorems.hex_f8.hex_84.Thm_GlobalTheory_LastSteps_term_ne_zero
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_LastSteps_term_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData ValuativeRel IsLocalRing Matrix
open GlobalTheory.LastSteps (exists_dual dual_ext finsum_split finsum_ofDual exists_lifts lifts_unique cosetInd_eq
  inDual_of_lifts term_ne_zero term_zero datum_eq lastPair_hasVal)
noncomputable section
open GlobalTheory GlobalTheory.GluedExp
namespace GlobalTheory.GluedExp
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (q : Unif k) (χ : AddChar 𝓀[k] ℂ), χ ≠ 1 → ∀ (Λ : Submodule 𝒪[k] (n → k)) [Λ.IsLattice k], (∀ P : Pair k n', latInd (gluedS q 1 P.ker P.vec) Λ = ((resCard k : ℂ) ^ Fintype.card n)⁻¹ • (tensCol (latInd P.ker Λ) (vecInd Λ) + ∑ Q ∈ withLat Λ, tensCol (latInd P.ker Q.ker + mainDatum q χ 1 P Q) (charInd χ Q)) ∧ latInd P.ker Λ + ∑ Q ∈ withLat Λ, (latInd P.ker Q.ker + mainDatum q χ 1 P Q) = ((resCard k : ℂ) ^ Fintype.card n) • latInd P.lat Λ) ∧ (∀ R : Pair k n', latInd Λ (gluedS q 1 R.ker R.vec) = tensRow (latInd Λ R.ker) (dualInd Λ) + ∑ Q ∈ withLat Λ, tensRow (phiOne Q R) (cosetInd q Q.lat Q.red)) ∧ ∀ (L : Submodule 𝒪[k] (n' → k)) [L.IsLattice k], latInd Λ (lastKer L) = tensRow (latInd Λ L) (dualInd Λ) ∧ latInd Λ (lastPair q L).lat = tensRow (latInd Λ L) (dualInd Λ + ∑ Q ∈ withLat Λ, cosetInd q Q.lat Q.red) := by
  intro k _ _ _ _ n n' _ _ _ _ q χ hχ Λ _
  exact ⟨fun P => ⟨glued_col q χ hχ Λ P, glued_sum q χ hχ Λ P⟩, fun R => glued_row q Λ R,
    fun L _ => ⟨last_ker Λ L, last_lat q Λ L⟩⟩
end GlobalTheory.GluedExp
