-- Prove2me | solution 1 for GlobalTheory.HeckeEps.out_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:05:34.892494+00:00
-- url     : https://prove2.me/submissions/38bb877c-4a9c-49d5-be48-95c5a176b2de

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (AF psiV)
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.HeckeEps
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.HeckeEps
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) {a : ℕ} (ha : a ≠ 0) (y : (𝓞 E ⧸ w.asIdeal ^ a)ˣ) :
    (Quotient.out (y : 𝓞 E ⧸ w.asIdeal ^ a) : 𝓞 E) ∉ w.asIdeal := by
  intro h
  have h1 := (y.isUnit.map (Ideal.Quotient.factor (Ideal.pow_le_self ha : w.asIdeal ^ a ≤ w.asIdeal)))
  rw [← Ideal.Quotient.mk_out (y : 𝓞 E ⧸ w.asIdeal ^ a), Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 h] at h1
  have := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  exact not_isUnit_zero h1
end GlobalTheory.HeckeEps
