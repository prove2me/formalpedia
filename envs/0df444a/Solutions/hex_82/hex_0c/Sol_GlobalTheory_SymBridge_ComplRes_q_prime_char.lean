-- Prove2me | solution 1 for GlobalTheory.SymBridge.ComplRes.q_prime_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:18.634938+00:00
-- url     : https://prove2.me/submissions/15b070bf-0167-410a-a0ad-a22a60e6475b

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_9c.hex_43.Thm_P2M_GlobalTheory_SymBridge_ComplRes_coe_nat__25ece2696984
import Theorems.hex_99.hex_a8.Thm_GlobalTheory_SymBridge_ComplRes_mem_P_iff
import Theorems.hex_33.hex_42.Thm_GlobalTheory_SymBridge_ComplRes_card_quot
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
namespace GlobalTheory.SymBridge.ComplRes
theorem _root_.solution (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) :
    q.Prime ∧ CharP (𝓞 E ⧸ P.asIdeal) q := by
  haveI := P.isMaximal
  letI := Ideal.Quotient.field P.asIdeal
  have hq0 : q ≠ 0 := by
    intro h0; apply q_ne_zero h; rw [h0, Nat.cast_zero]
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero (by rw [card_quot h]; exact hq0)
  letI := Fintype.ofFinite (𝓞 E ⧸ P.asIdeal)
  haveI := ringChar.charP (𝓞 E ⧸ P.asIdeal)
  obtain ⟨n, hp, hcard⟩ := FiniteField.card (𝓞 E ⧸ P.asIdeal) (ringChar (𝓞 E ⧸ P.asIdeal))
  set p := ringChar (𝓞 E ⧸ P.asIdeal) with hpdef
  have hqp : q = p ^ (n : ℕ) := by rw [← card_quot h, Nat.card_eq_fintype_card, hcard]
  have hpP : ((p : ℕ) : 𝓞 E) ∈ P.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero _ p
  have hv : valuation k (ι (p : E)) < 1 := by
    have := (mem_P_iff h hu _).mp hpP; rwa [coe_nat'] at this
  have hv0 : 0 < valuation k (ι (p : E)) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero]; exact_mod_cast hp.ne_zero
  have hle : valuation k (ι (p : E)) ^ 1 ≤ valuation k (ι (p : E)) ^ (n : ℕ) := by
    rw [pow_one, ← map_pow, ← map_pow, ← Nat.cast_pow, ← hqp, ← h.unif, ← hu]
    exact hv
  have hn1 : (n : ℕ) ≤ 1 := (pow_le_pow_iff_right_of_lt_one₀ hv0 hv).mp hle
  have hn : (n : ℕ) = 1 := le_antisymm hn1 n.pos
  rw [hn, pow_one] at hqp
  subst hqp
  exact ⟨hp, inferInstance⟩
end GlobalTheory.SymBridge.ComplRes
