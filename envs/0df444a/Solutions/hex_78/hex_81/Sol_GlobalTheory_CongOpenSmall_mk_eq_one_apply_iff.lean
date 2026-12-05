-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.mk_eq_one_apply_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:23:29.031686+00:00
-- url     : https://prove2.me/submissions/a4c3732c-bd8b-464d-b61e-fcc21001c322

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_fd.hex_99.Thm_GlobalTheory_CongOpenSmall_coe_one_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
variable {w a}
theorem solution (t x : w.adicCompletionIntegers E) (i j : Fin a) :
    Ideal.Quotient.mk (Ideal.span {t}) x =
        (1 : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E ⧸ Ideal.span {t})) i j ↔
      Valued.v ((x : w.adicCompletion E) - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤
        Valued.v (t : w.adicCompletion E) := by
  have e2 : (1 : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E ⧸ Ideal.span {t})) i j =
      Ideal.Quotient.mk (Ideal.span {t}) ((1 : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hI := Valuation.integer.integers (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)))
  rw [e2, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← coe_one_apply]
  exact hI.dvd_iff_le
