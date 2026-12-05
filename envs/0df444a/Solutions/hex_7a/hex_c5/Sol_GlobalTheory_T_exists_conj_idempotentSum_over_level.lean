-- Prove2me | solution 1 for GlobalTheory.T.exists_conj_idempotentSum_over_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:58:45.74521+00:00
-- url     : https://prove2.me/submissions/ac5c0168-fa44-443d-8fbe-36d55d114338

import Mathlib
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjIdempotentSumOverLevel
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjIdempotentSumOverLevelStatement
import Theorems.hex_a8.hex_63.Thm_GlobalTheory_HalfLevelConj_exists_conj_idemSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (N : ℕ) (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)), IsIdemSum e P → (∀ PP ∈ P, ((N : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → ∃ (e' : AE D) (P' : Finset (Formalism.L2.DIV.Pl D.host.E)), IsIdemSum e' P' ∧ (∀ PP ∈ P', ((N : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) ∧ cA D e' = e := by
  first | exact @GlobalTheory.HalfLevelConj.exists_conj_idemSum | exact GlobalTheory.HalfLevelConj.exists_conj_idemSum | (intros; apply GlobalTheory.HalfLevelConj.exists_conj_idemSum <;> assumption)
