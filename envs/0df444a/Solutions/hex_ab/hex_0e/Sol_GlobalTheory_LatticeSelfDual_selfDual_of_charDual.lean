-- Prove2me | solution 1 for GlobalTheory.LatticeSelfDual.selfDual_of_charDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:41.785497+00:00
-- url     : https://prove2.me/submissions/e9792185-1e63-4fbf-b1f6-62258596e65a

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_04.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearMapOfTraceEq
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeOfConjDualCharpoly
import Theorems.hex_62.hex_c8.Thm_P2M_GlobalTheory_LatticeSelfDual_trace_eq_of_charpoly_eq__6d303f184a3f
import Theorems.hex_f7.hex_66.Thm_GlobalTheory_LatticeSelfDual_conjC_apply
import Theorems.hex_7f.hex_db.Thm_GlobalTheory_LatticeSelfDual_span_twist
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_ca.Thm_GlobalTheory_TraceConj_exists_gl_conj_of_trace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeSelfDual
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.AntiRamConj
namespace GlobalTheory.LatticeSelfDual
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i), ValuationStabilityAtRing D.ntw i s → CharDual i s → SelfDual i s := by
  intro D i s h2 hc
  have : CharZero (FractionRing (D.ntw.O0 i)) := charZero_of_injective_ringHom (D.ntw.emb0 i).injective
  have : CharZero (D.ntw.O0 i) :=
    ((algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))).charZero_iff (IsFractionRing.injective _ _)).2 inferInstance
  obtain ⟨U, hU⟩ := GlobalTheory.TraceConj.exists_gl_conj_of_trace_eq (D.ntw.O0 i) (Gen.GE D.nd) D.R.r (twistHom i s).toHomUnits
    ((dualHom i s).comp (conjC D)).toHomUnits (span_twist i s h2.1)
    (fun g => trace_eq_of_charpoly_eq' (hc g (conjC D g) (conjC_apply D g)))
  refine ⟨U, fun g g' hg => ?_⟩
  obtain rfl : g' = conjC D g := by ext x; rw [hg, conjC_apply]
  have := congrArg Units.val (eq_mul_inv_of_mul_eq (hU g))
  rw [Units.val_mul, Units.val_mul] at this
  exact this
end GlobalTheory.LatticeSelfDual
