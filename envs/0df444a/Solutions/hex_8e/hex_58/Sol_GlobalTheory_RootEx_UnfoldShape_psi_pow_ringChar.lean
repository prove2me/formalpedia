-- Prove2me | solution 1 for GlobalTheory.RootEx.UnfoldShape.psi_pow_ringChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:24.924721+00:00
-- url     : https://prove2.me/submissions/b5fd0106-f17c-47fc-b2cc-082f5c0c2ee4

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_c7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeStdLatAndAct
import Definitions.hex_5a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLatticeChainLatAndComap
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRepsOfFg
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabiliserFiniteCosetsMod
import Definitions.hex_4d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotent
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralPeriodicEqMeasureMulSumCosets
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolFreePerLatStdLat
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexPerLat
import Definitions.hex_f3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecAuxiliaryBasisVectorSumFinApply
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_RootEx_UnfoldShape_coe_ne_zero
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_RootEx_UnfoldShape_psi_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
set_option linter.unusedSectionVars false
variable [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.RootEx.UnfoldShape
theorem _root_.solution {ϖ : 𝒪[k]} (hϖ : Irreducible ϖ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1)
    {s : k} (hs : s ∈ 𝒪[k]) : ψ (s / ϖ) ^ ringChar 𝓀[k] = 1 := by
  have h0 := coe_ne_zero hϖ
  have h1 : ((ringChar 𝓀[k] : ℕ) : 𝒪[k]) ∈ IsLocalRing.maximalIdeal 𝒪[k] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact (ringChar.spec _ _).2 dvd_rfl
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at h1
  obtain ⟨a, ha⟩ := h1
  have h2 : (a : k) * ϖ = (ringChar 𝓀[k] : ℕ) := by exact_mod_cast congrArg Subtype.val ha
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← h2]
  refine psi_int hψ ?_
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem a.2 hs
end GlobalTheory.RootEx.UnfoldShape
