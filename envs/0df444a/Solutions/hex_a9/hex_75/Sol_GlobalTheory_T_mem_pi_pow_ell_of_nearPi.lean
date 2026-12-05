-- Prove2me | solution 1 for GlobalTheory.T.mem_pi_pow_ell_of_nearPi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:29:03.96254+00:00
-- url     : https://prove2.me/submissions/05814ee7-21e0-4318-baf9-06ea19194251

import Mathlib
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPiPowEllOfNearPi
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPiPowEllOfNearPiStatement
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_Decompl_mem_pow_pi_of_nearPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (W : Wach P K LL) (E : EtSit P AI K s LL h W) (m : ℕ) (a : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))), NearPi AI LL s m (inclR LL (E.tie.io a)) → ∃ a1 a2 : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)), a = letπ ^ m * a1 + (l : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) * a2 := by
  first | exact @GlobalTheory.Decompl.mem_pow_pi_of_nearPi | exact GlobalTheory.Decompl.mem_pow_pi_of_nearPi | (intros; apply GlobalTheory.Decompl.mem_pow_pi_of_nearPi <;> assumption)
