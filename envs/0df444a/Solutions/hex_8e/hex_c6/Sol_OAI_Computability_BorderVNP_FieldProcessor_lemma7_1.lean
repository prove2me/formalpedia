-- Prove2me | solution 1 for OAI.Computability.BorderVNP.FieldProcessor.lemma7_1
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T17:54:22.729146+00:00
-- url     : https://prove2.me/submissions/e865d977-47ef-4254-9c33-d3c94f314873

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_cc.hex_17.Thm_OAI_Computability_BorderVNP_FieldProcessor_row_leaf
import Theorems.hex_56.hex_0e.Thm_OAI_Computability_BorderVNP_TeamSite_Processor_Row_Context_finish
import Theorems.hex_c2.hex_45.Thm_OAI_Computability_BorderVNP_TeamSite_SupplyRun_Run_replay
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
-- OAI.Computability.VPVNP.RAMTapeCeilLogCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

/-- For fixed output width the total instruction count is linear in the initial tally. -/
theorem cost_le (B n : ℕ) : cost B n ≤ (B + 32) * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hhalf : (n + 1) / 2 < n := by omega
      have hB : B * ((n + 1) / 2 + 1) + B ≤ B * (n + 1) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left B (by omega)
      rw [cost_step B hn]
      calc
        _ ≤ roundCost B n + (B + 32) * ((n + 1) / 2 + 1) :=
          Nat.add_le_add_left (ih _ hhalf) _
        _ ≤ (B + 32) * (n + 1) := by simp only [roundCost, Nat.add_mul]; omega
    · rw [cost, dite_eq_right hn]
      exact Nat.le_mul_of_pos_left _ (by omega)

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

variable {d : ℕ}

variable {H w : ℕ}

theorem offset_successor (dir : Fin 2) (j : Fin (8 * w)) :
    (offset d H w (.inl (dir, j))).val = 8 * w * dir.val + j.val := by
  change j.val + 8 * w * dir.val = _
  omega

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

variable {α : Type*}

variable {cap : ℕ}

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSharedFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

variable {d H w : ℕ}

theorem incident_send (a : SendArrays d H w) (i : SendIndex d H w) :
    (incidentEquiv d H w a).val (sendBit i).val =
      match i with
      | .inl (v, j) => a.1 v j
      | .inr (s, v, j) => a.2 s v j := by
  have hinv := (assignmentEquiv d H w).symm_apply_apply ((sendArraysEquiv d H w).symm a)
  have he := congrFun hinv (sendBit i)
  rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> exact he

theorem incident_receive_sort (a : SendArrays d H w) (s : Layer d) (v : Fin (2 ^ d))
    (j : Fin (blockBits H w)) :
    (incidentEquiv d H w a).val (v, .inr (s, 1, j)) = a.2 s (s.partner v) j := by
  have h : peer v (.inr (s, 1, j)) = some (sendBit (.inr (s, s.partner v, j))).val := rfl
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inr (s, s.partner v, j)))

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Dividing the exterior budget among all other teams cannot exceed it. -/
theorem exterior_links_le (ξ : ℝ) (R n : ℕ) : (R - 1) * link ξ R n ≤ width n (1 - ξ) :=
  (Nat.mul_le_mul_right _ (Nat.sub_le R 1)).trans (Nat.mul_div_le _ _)

/-- Literal, optional pin field, and physical exterior fields give at most three blocks
of initialization records per processor. -/
theorem input_fields_le {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hα : ξ ≤ α)
    (R : ℕ) : 2 * literal α n + (R - 1) * link ξ R n ≤ 3 * block ξ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ {a b : ℝ}, a ≤ b → width n a ≤ width n b :=
    fun hab => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' hab)
  have ht : literal α n ≤ block ξ n := hw (by linarith)
  have hl := (exterior_links_le ξ R n).trans (hw (show 1 - ξ ≤ 1 - ξ / 3 by linarith))
  change _ ≤ 3 * width n (1 - ξ / 3)
  change literal α n ≤ width n (1 - ξ / 3) at ht
  omega

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- The team can schedule the logical tick budget despite unused ticks at each handoff.
The length threshold is independent of `r`, including a one-processor team. -/
theorem eventually_ticks_fit {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      ticks ξ r n < r * (block ξ n - width n (1 / 2)) := by
  have hbig : 0 < 1 - ξ / 3 := by linarith
  filter_upwards [eventually_rpow_gap (show 1 - ξ / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap (show 1 / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap hbig 4] with n htime hidle hround
  rw [Real.rpow_zero, mul_one] at hround
  have hround' := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ξ / 3))
  have hidle' := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 / 2))
  change (width n (1 / 2) : ℝ) ≤ _ at hidle'
  change _ < (block ξ n : ℝ) + 1 at hround'
  have hpos := Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)
  have hslack : (n : ℝ) ^ (1 - ξ / 2) + width n (1 / 2) < block ξ n := by linarith
  have hle : width n (1 / 2) ≤ block ξ n := by
    exact_mod_cast (show (width n (1 / 2) : ℝ) ≤ block ξ n by linarith)
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht := Nat.floor_le (mul_nonneg hr'.le hpos)
  change (ticks ξ r n : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (1 - ξ / 2) at ht
  have hfit := ht.trans_lt (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr hslack) hr')
  rwa [← Nat.cast_sub hle, ← Nat.cast_mul, Nat.cast_lt] at hfit

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

/-- All fixed multiples of the per-processor sorting traffic eventually fit in
`n` physical inputs, for the *same* positive exponent `ω`. This includes both
the word size and the bitonic layer count in the fixed power `D`. -/
theorem eventually_sorting_links (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → c * block ξ n * logWidth r n ^ D ≤ n := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 6 by positivity)
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hpoly, eventually_rpow_gap (show 1 - ξ / 3 + ξ / 6 < 1 by linarith) c,
    eventually_ge_atTop 1] with n hp hgap hn
  intro r hr hrmax
  have hblock := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 3))
  have hlocal := mul_le_mul hblock (hp r hr hrmax) (by positivity) (by positivity)
  change (block ξ n : ℝ) * (logWidth r n : ℝ) ^ D ≤ _ at hlocal
  rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))] at hlocal
  rw [Real.rpow_one] at hgap
  have htotal := (mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (c : ℝ))).trans hgap
  rw [← mul_assoc] at htotal
  exact_mod_cast htotal

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTape
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine

variable {Q : Type*} [Fintype Q]

/-- The two halting states precede every encoded control state. -/
theorem running_state_ge_two (start q : Q) (t u : Turing.Tape Symbol) :
    2 ≤ (running start q t u).state.val := by
  change 2 ≤ (number start q).val + 2
  omega

theorem initial_eq_running (start : Q) (code : Control Q) (input : Word) :
    initial (compile start code) input =
      running start start (Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1))
        (Turing.Tape.mk₁ []) := by
  unfold initial running
  congr 1
  apply Fin.ext
  simp [compile, (card_pos start).ne', target, number]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRun
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine Turing

variable {Q : Type*}

theorem Runs.single {code : Control Q} {q t u q' a d b e}
    (h : code q t.head u.head = .one (.next q' a d b e)) :
    Runs code 1 q t u q' (updateTape t a d) (updateTape u b e) :=
  .cons h (.nil ..)

theorem Runs.trans {code : Control Q} {a b q t u q' x y r x' y'}
    (h : Runs code a q t u q' x y) (g : Runs code b q' x y r x' y') :
    Runs code (a+b) q t u r x' y' := by
  induction h with
  | nil => simpa using g
  | cons hs _ ih => simpa [Nat.succ_add] using Runs.cons hs (ih g)

theorem left_for_push (s : List Symbol) :
    updateTape (tapeList s) (tapeList s).head 1 = tapeList (0 :: s) := by
  change ((tapeList s).write (tapeList s).head).move .left = _
  rw [Tape.write_self]
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk s)).move .left = _
  rw [Tape.move_left_mk']
  rfl

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackLift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

variable [DecidableEq K] [DecidableEq L]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackCall
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq Q]

theorem runs_ofCode [DecidableEq K] {code : StackCode K Q} {entry done : Q}
    {t : ℕ} {s out : Stacks K} (hentry : entry ≠ done) (hdone : (code done).returns = true)
    (run : StackRuns code t entry s done out) : (ofCode code entry done).Runs t s out := by
  let labels (q : Q) : Option Q := if q = done then none else some q
  let target := (ofCode code entry done).standalone
  have hc (q : Q) (hq : (code q).returns = false) : target (labels q) = (code q).rename id labels := by
    have hne : q ≠ done := fun h => by subst q; exact Bool.noConfusion (hdone.symm.trans hq)
    simp [target, standalone, close, ofCode, labels, hne]
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  change StackRuns target t (some entry) s none out
  simpa only [labels, ite_eq_right hentry, ite_eq_left rfl, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FPath

open VPVNP.UniversalMachine

variable (F : Type*) [Field F] [Fintype F]

omit [Field F] in
/-- Distinct field elements receive distinct output words. -/
theorem code_injective : Function.Injective (code F) := by
  intro a b h
  have he := congrFun h (Fintype.equivFin F a)
  simpa [code] using he

/-- Every field element is available as a path output. -/
theorem decodeWord_code (a : F) : decodeWord F (code F a) = a := by
  classical
  unfold decodeWord
  split
  next h => exact code_injective F h.choose_spec
  next h => exact (h ⟨a, rfl⟩).elim

private theorem paths_halt (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 1) :
    paths F p t c = output F c := by cases t <;> simp [paths, h]

private theorem paths_reject (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 0) :
    paths F p t c = 0 := by cases t <;> simp [paths, output, h]

private theorem paths_step (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p (t + 1) c = paths F p t (choiceStep p c false) + paths F p t (choiceStep p c true) := by
  have hbad := paths_reject F p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [paths, choiceStep, ha, hbad, paths_halt F p t c ha]
  by_cases hr : c.state.val = 0
  · simp [paths, choiceStep, hr, paths_reject F p t c hr]
  cases h : branches p c <;> simp [paths, choiceStep, ha, hr, h, hbad]

/-- Early halts contribute exactly once to the field sum, with unused choice bits zero. -/
theorem paths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p t c = ∑ w : Fin t → Bool, output F ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [paths]
  | succ t ih =>
    rw [paths_step, ih, ih, ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- The witness definition is the finite-field sum over the decoded machine's paths. -/
theorem U_eq_paths {n : ℕ} (x : Fin n → Bool) :
    U F x = (decode (List.ofFn x)).elim 0 (fun p => paths F p (n ^ 100) (initial p (List.ofFn x))) := by
  cases h : decode (List.ofFn x) <;> simp [U, witness, h, paths_eq_sum]

end FPath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing
open TeamTape (lookup_signed encodeRow)

variable {Q F : Type*} [Fintype Q] [Fintype F] [Field F]

private theorem next_eq (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) (cmd : Command (State Q F)) :
    FPath.paths F (machine start code weight) ticks
      (advance (running (.inl start) q t u) (TeamTape.signedInstruction (.inl start) (finalMark q) cmd)) =
        nextValue start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases ticks <;>
      simp [FPath.paths, FPath.output, TeamTape.signedInstruction, nextValue, instruction, advance, updateTape, running]

private theorem physical_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : State Q F) (t u : Tape Symbol) : physical start code weight (ticks + 1) q t u =
      match writerRows code weight q t.head u.head with
      | .stop => 0
      | .one a => nextValue start code weight ticks q t u a
      | .two a b => nextValue start code weight ticks q t u a + nextValue start code weight ticks q t u b := by
  have h := running_state_ge_two (.inl start) q t u
  have h₁ : (running (.inl start) q t u).state.val ≠ 1 := by omega
  have h₀ : (running (.inl start) q t u).state.val ≠ 0 := by omega
  unfold physical
  rw [FPath.paths.eq_def]
  simp only [h₀, h₁, ite_false, machine, lookup_signed]
  cases writerRows code weight q t.head u.head <;> simp only [encodeRow, next_eq]

omit [Field F] in
private theorem mark_eq_code (v : F) (i : Fin (Fintype.card F)) :
    mark v i.val = FPath.code F v i := by
  simp [mark, FPath.code, Fin.ext_iff]

omit [Field F] in
private theorem bit_symbol (v : F) (k : ℕ) : decide ((symbol v k).val = 2) = mark v k := by
  unfold symbol
  cases mark v k <;> rfl

private theorem written (start : Q) (code : Control Q) (weight : Q → F) (v : F) (i : ℕ)
    (hi : i < Fintype.card F) (t u : Tape Symbol) (ticks : ℕ) (hc : i + 1 ≤ ticks)
    (tail : ∀ k, i+1+k < Fintype.card F → u.right.nth k = symbol v (i+1+k)) :
    physical start code weight ticks (.inr (v, ⟨i, hi⟩)) t u = v := by
  induction i generalizing t u ticks with
  | zero =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, ite_true, nextValue, finalMark]
    refine Eq.trans ?_ (FPath.decodeWord_code F v)
    congr 1
    funext j
    rw [← mark_eq_code]
    change decide (((u.write (symbol v 0)).right₀.nth j.val).val = 2) = mark v j.val
    rcases j with ⟨k,hk⟩
    cases k with
    | zero => simpa [Tape.right₀, Tape.write] using bit_symbol v 0
    | succ k =>
      have ht : u.right.nth k = symbol v (k+1) := by
        simpa only [Nat.zero_add, Nat.add_comm 1 k] using tail k (by omega)
      simpa only [Tape.right₀, ListBlank.nth_succ, ListBlank.tail_cons, Tape.write, ht] using
        bit_symbol v (k+1)
  | succ i ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nextValue, update_stay]
    apply ih _ _ _ _ (by omega)
    intro k hk
    change ((u.write (symbol v (i+1))).move .left).right.nth k = symbol v (i+1+k)
    cases k with
    | zero => simp [Tape.move, Tape.write]
    | succ k =>
      simpa only [Tape.move, Tape.write, ListBlank.nth_succ, ListBlank.tail_cons,
        Nat.add_succ, Nat.succ_add] using tail k (by omega)

private theorem lift_value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (h : Fintype.card F ≤ ticks) (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    nextValue start code weight ticks (.inl q) t u (liftCommand (weight q) t.head u.head cmd) =
      after start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b with
    | false => rfl
    | true =>
      simp only [liftCommand, nextValue, update_stay, after, ite_true]
      have pos := Fintype.card_pos (α := F)
      exact written start code weight (weight q) _ (lastCell F).isLt t u ticks
        (by dsimp [lastCell]; omega) (fun k hk => by dsimp [lastCell] at hk; omega)

/-- One logical tick has its prescribed weighted continuations as long as the fixed field
output trailer fits the remaining clock. -/
theorem value_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) (h : Fintype.card F ≤ ticks) :
    value start code weight (ticks+1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code weight ticks q t u a
      | .two a b => after start code weight ticks q t u a + after start code weight ticks q t u b := by
  unfold value
  rw [physical_step]
  simp only [writerRows]
  cases code q t.head u.head <;> simp only [liftChoices, lift_value start code weight ticks h]

/-- An ordinary deterministic run retains its exact step count and every subsequent path
weight. This includes runs that leave no time to finish an output. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (weight : Q → F) (fuel : ℕ) :
    value start code weight (fuel+n) q t u = value start code weight fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [Nat.add_succ, value, physical_step]
    simp only [writerRows, hs, liftChoices, liftCommand, nextValue]
    exact ih

/-- Executing the prefixed program inside the finite-field processor reads the entire word,
including its own literal transition table. -/
theorem initial_value (start : Q) (code : Control Q) (weight : Q → F) (payload : Word) :
    let raw := programPrefix (machine start code weight) ++ payload
    FPath.U F raw.get = value start code weight (raw.length^100) start
      (Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (Tape.mk₁ []) := by
  intro raw
  rw [FPath.U_eq_paths, List.ofFn_get]
  simp only [raw, decode_programPrefix, Option.elim_some]
  have he := initial_eq_running (Sum.inl start : State Q F) (writerRows code weight) raw
  change FPath.paths F (machine start code weight)
    (raw.length^100) (initial (compile (Sum.inl start) (writerRows code weight)) raw) = _
  rw [he]
  rfl

end FieldTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*}

variable (code : StackCode (Fin k) Q)

theorem restore_run (q : Q) (saved data : List Symbol) :
    Runs (rows code) (3 * saved.length + 1) (.restore q) (tapeList data)
      (tapeList (scratch saved)) (.ready q) (tapeList (saved.reverse ++ data)) (tapeList []) := by
  induction saved generalizing data with
  | nil =>
    change Runs (rows code) 1 (.restore q) (tapeList data) (tapeList []) (.ready q) (tapeList data) (tapeList [])
    apply Runs.cons rfl
    rw [update_stay]
    exact .nil ..
  | cons x xs ih =>
    have h := ih (x :: data)
    simp only [scratch, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ] at *
    rw [show 3 * xs.length + 3 + 1 = ((3 * xs.length + 1 + 1) + 1) + 1 by omega]
    apply Runs.cons rfl
    simp only [update_stay, pop_cell]
    apply Runs.cons rfl
    simp only [left_for_push, pop_cell]
    apply Runs.cons rfl
    simpa only [replace_top, update_stay, cells_head] using h

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem scan_cell (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (x : Symbol)
    (data saved : List Symbol) :
    Runs (rows code) 3 (.seek q i) (tapeList (x :: data)) (tapeList (scratch saved))
      (.seek q (remaining i x)) (tapeList data) (tapeList (scratch (x :: saved))) := by
  apply Runs.cons (show rows code (.seek q i) (tapeList (x :: data)).head
    (tapeList (scratch saved)).head = .one (.next (.stash q (remaining i x) x) 0 2
    (tapeList (scratch saved)).head 1) by simp [rows, hi])
  simp only [pop_cell, left_for_push]
  apply Runs.cons rfl
  simp only [update_stay, write_left]
  apply Runs.cons rfl
  simp only [update_stay, replace_top]
  exact .nil ..

private theorem scan_field (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (s : List Bool)
    (data saved : List Symbol) :
    Runs (rows code) (3 * (s.length + 1)) (.seek q i) (tapeList (s.map bit ++ 0 :: data))
      (tapeList (scratch saved)) (.seek q (remaining i 0)) (tapeList data)
      (tapeList (scratch (0 :: (s.map bit).reverse ++ saved))) := by
  induction s generalizing saved with
  | nil => exact scan_cell code q i hi 0 data saved
  | cons b s ih =>
    have hcell := scan_cell code q i hi (bit b) (s.map bit ++ 0 :: data) saved
    have hbit : remaining i (bit b) = i := by cases b <;> simp [bit, remaining]
    rw [hbit] at hcell
    have h := hcell.trans (ih (bit b :: saved))
    simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using h

/-- The target stack follows the explicitly listed prefix of stacks. -/
theorem seek_run (q : Q) (ss : List (List Bool)) (hs : ss.length ≤ k) (data saved : List Symbol) :
    Runs (rows code) (3 * (fields ss).length) (.seek q ⟨ss.length, by omega⟩)
      (tapeList (fields ss ++ data)) (tapeList (scratch saved))
      (.seek q 0) (tapeList data) (tapeList (scratch ((fields ss).reverse ++ saved))) := by
  induction ss generalizing saved with
  | nil => exact .nil ..
  | cons s ss ih =>
    let i : Fin (k+1) := ⟨ss.length+1, by simp only [List.length_cons] at hs; omega⟩
    have hr : remaining i 0 = ⟨ss.length, by simp at hs; omega⟩ := by
      apply Fin.ext
      simp [remaining, i]
    have hfield := scan_field code q i (by simp [i]) s (fields ss ++ data) saved
    rw [hr] at hfield
    have htail := ih (by simp at hs; omega) (0 :: (s.map bit).reverse ++ saved)
    simpa [i, Nat.mul_add, Nat.mul_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hfield.trans htail

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackAccess
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

theorem length_before (s : Stacks (Fin k)) (i : Fin k) : (before s i).length = i.val := by
  simp [before]

private theorem fields_append (ss tt : List (List Bool)) :
    fields (ss ++ tt) = fields ss ++ fields tt := List.flatMap_append ..

private theorem ofFn_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    List.ofFn (Function.update s i a) = (List.ofFn s).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_ofFn, List.getElem_set]
  by_cases he : i.val = j
  · subst j
    simp
  · simp [he, Function.update_of_ne (show (⟨j, by simpa using hj⟩ : Fin k) ≠ i by
      intro h; exact he (congrArg Fin.val h).symm)]

theorem packed_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    packed (Function.update s i a) = fields (before s i) ++ a.map bit ++ 0 :: fields (later s i) := by
  simp only [packed, ofFn_set, List.set_eq_take_append_cons_drop, List.length_ofFn,
    i.isLt, ↓reduceIte, fields_append, fields_cons, List.append_assoc, before, later]

theorem packed_split (s : Stacks (Fin k)) (i : Fin k) :
    packed s = fields (before s i) ++ (s i).map bit ++ 0 :: fields (later s i) := by
  simpa using packed_set s i (s i)

private theorem reach (q : Q) (s : Stacks (Fin k)) (i : Fin k)
    (h : ∀ a b, rows code (.ready q) a b = .one (.next (.seek q i.castSucc) a 0 b 0)) :
    Runs (rows code) (3 * (fields (before s i)).length + 1) (.ready q) (tapeList (packed s))
      (tapeList []) (.seek q 0) (tapeList ((s i).map bit ++ 0 :: fields (later s i)))
      (tapeList (scratch (fields (before s i)).reverse)) := by
  apply Runs.cons (h _ _)
  simp only [update_stay]
  rw [packed_split s i, List.append_assoc]
  have hp := seek_run code q (before s i) (by simp [length_before]) ((s i).map bit ++ 0 :: fields (later s i)) []
  have hi : (⟨(before s i).length, by rw [length_before]; omega⟩ : Fin (k+1)) = i.castSucc :=
    Fin.ext (length_before s i)
  rw [hi] at hp
  simpa [scratch] using hp

theorem push_run {q q' : Q} {i : Fin k} {b : Bool} (h : code q = .push i b q')
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 4) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready q') (tapeList (packed (Function.update s i (b :: s i)))) (tapeList []) := by
  let pre := fields (before s i)
  let data := (s i).map bit ++ 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 2 (.seek q 0) (tapeList data) (tapeList (scratch pre.reverse))
      (.restore q') (tapeList (bit b :: data)) (tapeList (scratch pre.reverse)) := by
    apply Runs.cons (show rows code (.seek q 0) _ _ = .one (.next (.pushing q' b) (tapeList data).head 1 (tapeList (scratch pre.reverse)).head 0)
      by simp [rows, h])
    simp only [left_for_push, update_stay]
    apply Runs.cons rfl
    simp only [replace_top, update_stay]
    exact .nil ..
  have hs := (hr.trans hp).trans (restore_run code q' pre.reverse (bit b :: data))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc, List.map_cons, List.cons_append]
  convert hs using 1
  dsimp [pre]
  omega

theorem pop_run {q : Q} {i : Fin k} {f : Option Bool → Q} (h : code q = .pop i f)
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 3) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready (f (s i).head?)) (tapeList (packed (Function.update s i (s i).tail))) (tapeList []) := by
  let pre := fields (before s i)
  let suffix := 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 1 (.seek q 0) (tapeList ((s i).map bit ++ suffix))
      (tapeList (scratch pre.reverse)) (.restore (f (s i).head?))
      (tapeList ((s i).tail.map bit ++ suffix)) (tapeList (scratch pre.reverse)) := by
    cases hh : s i with
    | nil =>
      have hs := Runs.single (code := rows code) (q := .seek q 0) (t := tapeList suffix)
        (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f none)) (tapeList suffix).head 0 (tapeList (scratch pre.reverse)).head 0) by simp [rows, h, suffix])
      simpa [update_stay] using hs
    | cons b bs =>
      have hs := Runs.single (code := rows code) (q := .seek q 0)
        (t := tapeList (bit b :: (bs.map bit ++ suffix))) (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f (some b))) 0 2 (tapeList (scratch pre.reverse)).head 0)
          by cases b <;> simp [rows, h, bit])
      simpa [pop_cell, update_stay] using hs
  have hs := (hr.trans hp).trans (restore_run code (f (s i).head?) pre.reverse ((s i).tail.map bit ++ suffix))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc]
  convert hs using 1
  dsimp [pre]
  omega

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputLength
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

private theorem write_input (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .input v = lengthStore s v t n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_tmp (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .tmp v = lengthStore s x v n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem write_size (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .size v = lengthStore s x t v := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

private theorem scan_length (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (3 * x.length + 1) .scan (lengthStore s x t n) .restore
      (lengthStore s [] (x.reverse ++ t) (List.replicate x.length true ++ n)) := by
  induction x generalizing t n with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: t) (true :: n)

private theorem restore_input (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (2 * t.length + 1) .restore (lengthStore s x t n) .done
      (lengthStore s (t.reverse ++ x) [] n) := by
  induction t generalizing x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: x)

/-- Exactly five stack instructions per input bit and two end tests. With an
empty size stack the output is the unary input length. Every other stack,
including the complete input, agrees with its value on entry. -/
theorem length_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    StackRuns lengthCode (5 * (s .input).length + 2) .scan s .done
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) := by
  let x := s .input
  let n := List.replicate x.length true ++ s .size
  have hscan := scan_length s x [] (s .size)
  have hrestore := restore_input s [] x.reverse n
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hscan hrestore
  have hstart : lengthStore s x [] (s .size) = s := by
    funext k
    cases k <;> simp [lengthStore, x, ht]
  have hdone : lengthStore s x [] n = Function.update s .size n := by
    funext k
    cases k <;> simp [lengthStore, Function.update, x, ht]
  have h := hscan.trans hrestore
  rw [hstart, hdone, show 3 * x.length + 1 + (2 * x.length + 1) = 5 * x.length + 2 by omega] at h
  exact h

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputPrefix
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

private theorem update_input (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .input new =
      workStacks base new tmp count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_tmp (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .tmp new =
      workStacks base bits new count result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_count (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .count new =
      workStacks base bits tmp new result := by
  funext i
  cases i <;> simp [workStacks]

private theorem update_result (base : Stacks InputPort) (bits tmp count result new : List Bool) :
    Function.update (workStacks base bits tmp count result) .prefix new =
      workStacks base bits tmp count new := by
  funext i
  cases i <;> simp [workStacks]

private theorem digits_runs (base : Stacks InputPort) (n : ℕ) (rest tmp count result : List Bool) :
    StackRuns prefixCode (3*n+2) .entry
      (workStacks base (List.replicate n true ++ false :: rest) tmp count result)
      .nextBit (workStacks base rest (false :: (List.replicate n true ++ tmp))
        (List.replicate n true ++ count) result) := by
  induction n generalizing tmp count with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    exact .nil ..
  | succ n ih =>
    rw [show 3*(n+1)+2 = (3*n+2)+1+1+1 by omega]
    rw [List.replicate_succ, List.cons_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    have hrep : true :: List.replicate n true = List.replicate n true ++ [true] := by
      rw [← List.replicate_succ, List.replicate_succ']
    simpa only [hrep, List.append_assoc, List.singleton_append] using ih (true :: tmp) (true :: count)

private theorem payload_runs (base : Stacks InputPort) (t rest tmp result : List Bool) :
    StackRuns prefixCode (3*t.length+1) .nextBit
      (workStacks base (t ++ rest) tmp (List.replicate t.length true) result)
      .restore (workStacks base rest (t.reverse ++ tmp) [] result) := by
  induction t generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, List.replicate_zero, Nat.mul_zero,
      Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc]
    rw [show 3*(t.length+1)+1 = (3*t.length+1)+1+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    exact ih (b :: tmp)

private theorem restore_runs (base : Stacks InputPort) (rest tmp result : List Bool) :
    StackRuns prefixCode (2*tmp.length+1) .restore (workStacks base rest tmp [] result)
      .done (workStacks base rest [] [] (tmp.reverse ++ result)) := by
  induction tmp generalizing result with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [show 2*(tmp.length+1)+1 = (2*tmp.length+1)+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [workStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ↓reduceIte, Bool.false_eq_true, update_input, update_tmp, update_count, update_result])
    exact ih (b :: result)

/-- The machine consumes precisely the self-delimiting table prefix. It leaves
the suffix at the input head, restores both scratch stacks and preserves the
values of every other port. The run length depends only on the table length. -/
theorem prefix_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    StackRuns prefixCode (10*t.length+6) .entry s .done
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) := by
  let digits := List.replicate t.length true
  have h₁ := digits_runs s t.length (t ++ suffix) [] [] []
  have h₂ := payload_runs s t suffix (false :: digits) []
  have h₃ := restore_runs s suffix (t.reverse ++ false :: digits) []
  simp only [List.append_nil] at h₁ h₃
  have h := (h₁.trans h₂).trans h₃
  have hs : workStacks s (digits ++ false :: (t ++ suffix)) [] [] [] = s := by
    funext i
    cases i <;> simp [workStacks, hin, ht, hc, hp, UniversalMachine.unary, digits, List.append_assoc]
  have he : workStacks s suffix [] [] (t.reverse ++ false :: digits).reverse =
      Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t) := by
    funext i
    cases i <;> simp [workStacks, ht, hc, UniversalMachine.unary, digits]
  rw [hs, he] at h
  convert h using 1
  simp [digits]
  omega

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutinePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackLoop
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

private theorem frame_eq (s : Stacks InputPort) (f : Field) :
    frame s f (s .input) (s f.counter) (s .tmp) (s f.output) = s := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_in (s : Stacks InputPort) (f : Field) (x c t o x' : List Bool) :
    Function.update (frame s f x c t o) .input x' = frame s f x' c t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_count (s : Stacks InputPort) (f : Field) (x c t o c' : List Bool) :
    Function.update (frame s f x c t o) f.counter c' = frame s f x c' t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_tmp (s : Stacks InputPort) (f : Field) (x c t o t' : List Bool) :
    Function.update (frame s f x c t o) .tmp t' = frame s f x c t' o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_out (s : Stacks InputPort) (f : Field) (x c t o o' : List Bool) :
    Function.update (frame s f x c t o) f.output o' = frame s f x c t o' := by
  funext j
  cases j <;> cases f <;> rfl

private theorem at_count (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.counter = c := by cases f <;> rfl

private theorem at_tmp (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o .tmp = t := by cases f <;> rfl

private theorem at_out (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.output = o := by cases f <;> rfl

private theorem copyBit_runs (s : Stacks InputPort) (f : Field) (b : Bool) (x c t o : List Bool) :
    copyBit.Runs 2 (frame s f (b::x) c t o) (frame s f x c (b::t) o) := by
  have put := runs_push InputPort.tmp b (frame s f x c t o)
  rw [at_tmp, write_tmp] at put
  have hi : frame s f (b::x) c t o .input = b :: x := rfl
  cases b with
  | false => exact runs_popCase_false InputPort.input _ _ _ hi (by rw [write_in]; exact put)
  | true => exact runs_popCase_true InputPort.input _ _ _ hi (by rw [write_in]; exact put)

private theorem collect_runs (s : Stacks InputPort) (f : Field) (xs suffix t o : List Bool) :
    (collect f).Runs (3*xs.length+1) (frame s f (xs++suffix) (List.replicate xs.length true) t o)
      (frame s f suffix [] (xs.reverse ++ t) o) := by
  induction xs generalizing t with
  | nil =>
    exact Runs.popLoop_empty f.counter (fun _ => true) (Routine.halt false) copyBit (at_count s f suffix [] t o)
  | cons b bs ih =>
    let c := List.replicate bs.length true
    let x := bs ++ suffix
    have h := Runs.popLoop_true_continue (mid := frame s f x c (b::t) o) (n := 2) f.counter (fun _ => true) (Routine.halt false) copyBit
      (at_count s f (b::x) (true::c) t o) rfl
      (by rw [write_count]; exact copyBit_runs s f b x c t o) (ih (b::t))
    simpa [collect, c, x, List.replicate_succ, List.reverse_cons, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem restore_runs (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    (restore f).Runs (2*t.length+1) (frame s f x c t o) (frame s f x c [] (t.reverse++o)) := by
  induction t generalizing o with
  | nil => exact Runs.popLoop_empty .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true) (at_tmp s f x c [] o)
  | cons b bs ih =>
    have put : (Routine.push f.output b).Runs 1 (frame s f x c bs o) (frame s f x c bs (b::o)) := by
      rw [← write_out s f x c bs o (b::o)]
      have hs : StackStep (Routine.push f.output b).standalone (some ()) (frame s f x c bs o)
          none (Function.update (frame s f x c bs o) f.output (b :: frame s f x c bs o f.output)) :=
        .push rfl
      rw [at_out] at hs
      exact .cons hs (.nil ..)
    have h := Runs.popLoop_continue (mid := frame s f x c bs (b::o)) (n := 1) InputPort.tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)
      (at_tmp s f x c (b::bs) o) rfl (by rw [write_tmp]; cases b <;> exact put) (ih (b::o))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

/-- One counter mark and one input bit are consumed in three stack steps,
then two steps restore each bit to its original order. -/
theorem readField_runs (s : Stacks InputPort) (f : Field) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hc : s f.counter = List.replicate data.length true)
    (ht : s .tmp = []) :
    (readField f).Runs (5*data.length+2) s (fieldResult s f data suffix) := by
  have h₁ := collect_runs s f data suffix [] (s f.output)
  simp only [List.append_nil] at h₁
  have h₂ := restore_runs s f suffix [] data.reverse (s f.output)
  simp only [List.length_reverse, List.reverse_reverse] at h₂
  have hs := frame_eq s f
  rw [hin, hc, ht] at hs
  have he : frame s f suffix [] [] (data ++ s f.output) = fieldResult s f data suffix := by
    funext i
    cases f <;> cases i <;> first | rfl | exact ht.symm
  rw [hs] at h₁
  rw [he] at h₂
  exact (show 3*data.length+1+(2*data.length+1) = 5*data.length+2 by omega) ▸ h₁.followedBy h₂

theorem padding_runs (s : Stacks InputPort) (n : ℕ) (hi : s .input = List.replicate n false) :
    padding.Runs (2*n+1) s (Function.update s .input []) := by
  induction n generalizing s with
  | zero =>
    change s .input = [] at hi
    have he : Function.update s .input [] = s := by rw [← hi]; exact Function.update_eq_self _ _
    rw [he]
    exact Runs.popLoop_empty InputPort.input _ _ _ hi
  | succ n ih =>
    rw [List.replicate_succ] at hi
    let t := Function.update s InputPort.input (List.replicate n false)
    have hh := Runs.popLoop_false_continue InputPort.input (fun _ => true) Routine.ret (Routine.halt false)
      hi rfl (runs_ret t) (ih t (Function.update_self ..))
    have he : Function.update t .input [] = Function.update s .input [] := by
      simp [t, Function.update_idem]
    rw [he] at hh
    exact (show 1+1+(2*n+1) = 2*(n+1)+1 by omega) ▸ hh

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordOperands
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

variable {A : Type*}

private theorem emitted_length (step : A → Bool → Bool × A) (a : A) (xs : List Bool) :
    (emitted step a xs).1.length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [emitted, ih]

private theorem update_stacks (x s t o word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x s t o) k word = match k with
      | .left => scanStacks word s t o
      | .right => scanStacks x word t o
      | .tmp => scanStacks x s word o
      | .out => scanStacks x s t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

private theorem clear_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (o.length + 1) (.clear a) (scanStacks x s t o) (.read a) (scanStacks x s t []) := by
  induction o with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b o ih => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact ih

private theorem read_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (3 * x.length + 1) (.read a) (scanStacks x s t o)
      (.restore (emitted step a x).2) (scanStacks [] (x.reverse ++ s) ((emitted step a x).1.reverse ++ t) o) := by
  induction x generalizing a s t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, emitted, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact ih _ _ _

private theorem restore_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool)
    (hlen : s.length = t.length) :
    StackRuns (code step) (4 * s.length + 1) (.restore a) (scanStacks x s t o)
      (.done a) (scanStacks (s.reverse ++ x) [] [] (t.reverse ++ o)) := by
  induction s generalizing x t o with
  | nil =>
    have ht : t = [] := List.length_eq_zero_iff.mp hlen.symm
    subst t
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- The source is preserved, the destination is overwritten, and both
scratch stacks are empty on return. -/
theorem run (step : A → Bool → Bool × A) (a : A) (x old : List Bool) :
    StackRuns (code step) (old.length + 7 * x.length + 3) (.clear a) (scanStacks x [] [] old)
      (.done (emitted step a x).2) (scanStacks x [] [] (emitted step a x).1) := by
  have hc := clear_run step a x [] [] old
  have hr := read_run step a x [] [] []
  simp only [List.append_nil] at hr
  have hs := restore_run step (emitted step a x).2 [] x.reverse (emitted step a x).1.reverse []
    (by simp [emitted_length])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hs
  convert (hc.trans hr).trans hs using 1
  omega

private theorem emitted_copy (x : List Bool) : emitted copyBit () x = (x, ()) := by
  induction x <;> simp [emitted, copyBit, *]

theorem copy_run (x old : List Bool) :
    StackRuns (code copyBit) (old.length + 7 * x.length + 3) (.clear ()) (scanStacks x [] [] old)
      (.done ()) (scanStacks x [] [] x) := by simpa [emitted_copy] using run copyBit () x old

private theorem emitted_literal (k : ℕ) (a : Fin (k + 1)) (x : List Bool) :
    value (emitted (literalBit k) a x).1 + 2^x.length * (emitted (literalBit k) a x).2.val = a.val := by
  induction x generalizing a with
  | nil => simp [emitted, value]
  | cons b x ih =>
    have h := ih (literalBit k a b).2
    have hl : (literalBit k a b).1.toNat = a.val % 2 := by
      by_cases hz : a.val % 2 = 1 <;> simp [literalBit, hz]
      omega
    simp only [emitted, value, hl, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    change _ + _ = a.val / 2 at h
    omega

/-- Load a width-dependent residue of a fixed constant. -/
theorem literal_run {w : ℕ} (k : ℕ) (widthTemplate : Word w) (old : List Bool) :
    ∃ final : Fin (k + 1), StackRuns (code (literalBit k)) (old.length + 7*w + 3)
      (.clear (Fin.last k)) (scanStacks (wordBits widthTemplate) [] [] old) (.done final)
      (scanStacks (wordBits widthTemplate) [] [] (wordBits (Fin.ofNat (2^w) k))) := by
  let x := wordBits widthTemplate
  let a := Fin.last k
  let z := emitted (literalBit k) a x
  have hx : x.length = w := length_wordBits _
  have hz : z.1.length = w := (emitted_length _ _ _).trans hx
  have hv := emitted_literal k a x
  change value z.1 + 2^x.length * z.2.val = k at hv
  have hlo := value_lt z.1
  rw [hz] at hlo
  have he : z.1 = wordBits (Fin.ofNat (2^w) k) := by
    apply eq_of_length_value (by simpa using hz)
    have hm := congrArg (fun n => n % 2^w) hv
    simpa only [value_wordBits, Fin.val_ofNat, hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo] using hm
  refine ⟨z.2, ?_⟩
  have hr := run (literalBit k) a x old
  change StackRuns _ _ (State.clear a) (scanStacks x [] [] old) (State.done z.2) (scanStacks x [] [] z.1) at hr
  simpa only [hx, he] using hr

end TapeWord.Operand

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordSimple
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Unsigned comparison of the operands can branch directly on the final
borrow of the subtraction scan. -/
theorem subScan_borrow {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).2 = true ↔ value x < value y + c.toNat := by
  have hv := subScan_spec (c := c) hlen
  have hz := value_lt (subScan c x y).1
  rw [length_subScan hlen] at hz
  cases h : (subScan c x y).2 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero] at hv <;> simp <;> omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

private theorem update_left (xs ys us : List Bool) :
    Function.update (streams xs ys) false us = streams us ys := by
  funext b; cases b <;> simp [streams]

private theorem update_right (xs ys vs : List Bool) :
    Function.update (streams xs ys) true vs = streams xs vs := by
  funext b; cases b <;> simp [streams]

private theorem pair_run (xs ys : List Bool) (eq : Bool) :
    StackRuns compareCode 2 (.left eq) (streams xs ys) (afterPair eq xs.head? ys.head?) (streams xs.tail ys.tail) := by
  refine .cons (.pop (k := false) (f := fun b => .right b eq) rfl) ?_
  change StackRuns compareCode 1 (.right xs.head? eq) (Function.update (streams xs ys) false xs.tail) _ _
  rw [update_left]
  refine .cons (.pop (k := true) (f := afterPair eq xs.head?) rfl) ?_
  change StackRuns compareCode 0 _ (Function.update (streams xs.tail ys) true ys.tail) _ _
  rw [update_right]
  exact .nil ..

/-- The comparison halts within two instructions per common bit and two end tests,
including malformed input with unequal lengths. -/
theorem compare_run (xs ys : List Bool) (eq : Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min xs.length ys.length + 2)
      (.left eq) (streams xs ys) (.done (eq && decide (xs = ys))) st := by
  induction xs generalizing ys eq with
  | nil =>
    refine ⟨streams [] ys.tail, ?_⟩
    cases ys with
    | nil => simpa [afterPair] using pair_run [] [] eq
    | cons y ys => simpa [afterPair] using pair_run [] (y :: ys) eq
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨streams xs [], by simpa [afterPair] using pair_run (x :: xs) [] eq⟩
    | cons y ys =>
      obtain ⟨st, hr⟩ := ih ys (eq && (x == y))
      refine ⟨st, ?_⟩
      rw [List.length_cons, List.length_cons, show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
        show 2*(min xs.length ys.length + 1)+2 = 2+(2*min xs.length ys.length + 2) by omega]
      have h := (pair_run (x :: xs) (y :: ys) eq).trans hr
      cases x <;> cases y <;> simpa [List.cons.injEq, Bool.and_assoc] using h

/-- A raw outgoing message passes the concrete bit comparison exactly when it is the
prescribed frame, including the canonical zero fields in an accepted halt. -/
theorem outgoing_checked (f : Frame w k) (raw : List Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min (1+(k+2)*w) raw.length + 2)
      (.left true) (streams f.bits raw) (.done (decide (f.bits = raw))) st := by
  simpa only [Frame.bits_length, Bool.true_and] using compare_run f.bits raw true

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem before_le (s : Stacks (Fin k)) (i : Fin k) :
    (fields (before s i)).length ≤ (packed s).length := by
  rw [packed_split s i]
  simp

theorem step_size {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    (packed s').length ≤ (packed s).length + 1 := by
  cases h with
  | goto => omega
  | push =>
    rename_i i b _
    rw [packed_set, packed_split s i]
    simp
    omega
  | pop =>
    rename_i i _ _
    rw [packed_set, packed_split s i]
    simp
    omega

theorem step_run {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    ∃ ticks ≤ 6*(packed s).length+4, Runs (rows code) ticks
      (.ready q) (tapeList (packed s)) (tapeList []) (.ready q') (tapeList (packed s')) (tapeList []) := by
  cases h with
  | push h =>
    exact ⟨_, Nat.add_le_add_right (Nat.mul_le_mul_left 6 (before_le ..)) _, push_run code h s⟩
  | pop h =>
    rename_i i f
    have hb := before_le s i
    exact ⟨_, by omega, pop_run code h s⟩
  | goto h =>
    refine ⟨1, by omega, ?_⟩
    apply Runs.cons (show rows code (.ready q) _ _ =
      .one (.next (.ready q') (tapeList (packed s)).head 0 (tapeList []).head 0) by simp [rows, h])
    simp only [update_stay]
    exact .nil ..

variable [Fintype Q]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputRoutines
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

theorem lengthRoutine_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    lengthRoutine.Runs (5*(s .input).length+2) s
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) :=
  Routine.runs_ofCode (by decide) rfl (length_runs s ht)

theorem prefixRoutine_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    prefixRoutine.Runs (10*t.length+6) s
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) :=
  Routine.runs_ofCode (by decide) rfl (prefix_runs s t suffix hin ht hc hp)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeMapWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

variable [DecidableEq K] {src : K}

private theorem frame_eq (src : K) (s : Stacks K) :
    frame tmpPort outPort src s (s src) (s tmpPort) (s outPort) = s := by
  funext j
  simp only [frame]
  split_ifs <;> subst_vars <;> rfl

private theorem set_src (s : Stacks K) (x tmp buf x' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) src x' = frame tmpPort outPort src s x' tmp buf := by
  funext j
  by_cases h : j=src <;> simp [frame, h]

private theorem set_tmp (h : src ≠ tmpPort) (s : Stacks K) (x tmp buf tmp' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) tmpPort tmp' = frame tmpPort outPort src s x tmp' buf := by
  funext j
  by_cases h₁ : j=tmpPort <;> simp [frame, h₁, Ne.symm h]

private theorem set_buf (h : src ≠ outPort) (hd : tmpPort ≠ outPort) (s : Stacks K) (x tmp buf buf' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) outPort buf' = frame tmpPort outPort src s x tmp buf' := by
  funext j
  by_cases h₁ : j=outPort <;> simp [frame, h₁, Ne.symm h, Ne.symm hd]

private theorem saveBit_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) (b : Bool) :
    (saveBit tmpPort outPort f b).Runs 2 (frame tmpPort outPort src s x tmp buf) (frame tmpPort outPort src s x (b::tmp) (f b::buf)) := by
  have hb := runs_push outPort (f b) (frame tmpPort outPort src s x tmp buf)
  have ht := runs_push tmpPort b (frame tmpPort outPort src s x tmp (f b::buf))
  simp only [set_buf _ _ h₂ h₃, set_tmp _ _ h₁, frame, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    ↓reduceIte] at hb ht
  exact hb.followedBy ht

private theorem save_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) :
    (save tmpPort outPort f src).Runs (3*x.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s [] (x.reverse++tmp) ((x.map f).reverse++buf)) := by
  induction x generalizing tmp buf with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame]
  | cons b xs ih =>
    have head : frame tmpPort outPort src s (b::xs) tmp buf src = b::xs := by simp [frame]
    have hbody := saveBit_runs tmpPort outPort f h₁ h₂ h₃ s xs tmp buf b
    have tail := ih (b::tmp) (f b::buf)
    have H := Runs.popLoop_continue src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true) head rfl
      (by rw [set_src]; cases b <;> exact hbody) tail
    simpa [save, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

private theorem restore_runs (h₁ : src ≠ tmpPort) (s : Stacks K) (x tmp buf : List Bool) :
    (restore tmpPort src).Runs (2*tmp.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s (tmp.reverse++x) [] buf) := by
  induction tmp generalizing x with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame, Ne.symm h₁]
  | cons b tmp ih =>
    have head : frame tmpPort outPort src s x (b::tmp) buf tmpPort = b::tmp := by simp [frame, Ne.symm h₁]
    have hbody := runs_push src b (frame tmpPort outPort src s x tmp buf)
    rw [set_src] at hbody
    have H := Runs.popLoop_continue tmpPort (fun _ => true) (Routine.push src false)
      (Routine.push src true) head rfl (by
        rw [set_tmp _ _ h₁]
        cases b <;> simpa [frame] using hbody) (ih (b::x))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

/-- Five primitive instructions per source bit and the two empty-stack tests. -/
theorem mapWord_run (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort) (s : Stacks K)
    (ht : s tmpPort = []) :
    (mapWord tmpPort outPort f src).Runs (5*(s src).length+2) s
      (Function.update s outPort (((s src).map f).reverse ++ s outPort)) := by
  let x := s src
  let b := s outPort
  have ha := save_runs tmpPort outPort f h₁ h₂ h₃ s x [] b
  have hr := restore_runs tmpPort outPort h₁ s [] x.reverse ((x.map f).reverse ++ b)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at ha hr
  have H := ha.followedBy hr
  have hi := frame_eq tmpPort outPort src s
  rw [ht] at hi
  have ho := set_buf tmpPort outPort (src := src) h₂ h₃ s x [] b ((x.map f).reverse ++ b)
  rw [hi] at ho
  rw [hi, ← ho] at H
  rw [show 3*x.length+1+(2*x.length+1) = 5*x.length+2 by omega] at H
  exact H

/-- Prepare a zero word from the preserved width template, using one empty
scratch stack. Every input bit contributes one output zero. -/
theorem zero_template (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (hs : s tmpPort = []) (ho : s outPort = []) :
    (mapWord tmpPort outPort (fun _ => false) src).Runs (5*(s src).length+2) s
      (Function.update s outPort (List.replicate (s src).length false)) := by
  simpa [ho, List.map_const'] using mapWord_run tmpPort outPort (fun _ => false) h₁ h₂ h₃ s hs

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

theorem appendWord_run {src : Port} (h₁ : src ≠ .temp) (h₂ : src ≠ .reverseBuffer)
    (s : Stacks Port) (ht : s .temp = []) :
    (appendWord src).Runs (5*(s src).length+2) s
      (Function.update s .reverseBuffer ((s src).reverse ++ s .reverseBuffer)) := by
  simpa [appendWord] using WordCopy.mapWord_run .temp .reverseBuffer id h₁ h₂ (by decide) s ht

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

private theorem update_wordStacks (input width tmp out new : List Bool) (k : WordPort) :
    Function.update (wordStacks input width tmp out) k new = match k with
      | .input => wordStacks new width tmp out
      | .width => wordStacks input new tmp out
      | .tmp => wordStacks input width new out
      | .out => wordStacks input width tmp new := by
  funext j
  cases k <;> cases j <;> rfl

private theorem collect_runs (data suffix tmp out : List Bool) :
    StackRuns wordCode (3 * data.length + 1) .collect
      (wordStacks (data ++ suffix) (List.replicate data.length true) tmp out)
      .restore (wordStacks suffix [] (data.reverse ++ tmp) out) := by
  induction data generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    exact .nil ..
  | cons b data ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc, Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    exact ih (b :: tmp)

private theorem restore_runs_C071 (input width tmp out : List Bool) :
    StackRuns wordCode (3 * tmp.length + 1) .restore (wordStacks input width tmp out)
      .done (wordStacks input (List.replicate tmp.length true ++ width) [] (tmp.reverse ++ out)) := by
  induction tmp generalizing width out with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.replicate_succ', List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_wordStacks])
    exact ih (true :: width) (b :: out)

/-- Extract the given word in its original order, restoring its unary width. -/
theorem word_runs (s : Stacks WordPort) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) :
    StackRuns wordCode (6 * data.length + 2) .collect s .done
      (Function.update (Function.update s .input suffix) .out (data ++ s .out)) := by
  have hc := collect_runs data suffix [] (s .out)
  simp only [List.append_nil] at hc
  have hr := restore_runs_C071 suffix [] data.reverse (s .out)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hr
  have hs : wordStacks (data ++ suffix) (List.replicate data.length true) [] (s .out) = s := by
    funext k
    cases k <;> simp [wordStacks, hin, hw, ht]
  have hf : wordStacks suffix (List.replicate data.length true) [] (data ++ s .out) =
      Function.update (Function.update s .input suffix) .out (data ++ s .out) := by
    funext k
    cases k <;> simp [wordStacks, hw, ht]
  rw [hs] at hc
  rw [hf] at hr
  convert hc.trans hr using 1
  omega

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

/-- Decoding the word array preserves every bit, including for malformed successor messages. -/
theorem raw_eq_flatten_words {k w : ℕ} (b : Fin (k * w) → Bool) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      BurstRAM.wordBits ((RAMSerialization.arrayBits k w).symm b i)).flatten := by
  rw [raw_eq_flatten]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold BurstRAM.wordBits
  apply congrArg List.ofFn
  funext j
  simpa only [Equiv.apply_symm_apply] using
    RAMSerialization.arrayBits_at ((RAMSerialization.arrayBits k w).symm b) i j

open RAMLayout

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecords
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMSerialization

private theorem putFields_run (js : List (Fin 5)) (s : Stacks Port) (w : ℕ)
    (ht : s .temp = []) (hf : ∀ j ∈ js, (s (.field j)).length = w) :
    (putFields js).Runs (js.length*(5*w+2)+1) s
      (Function.update s .reverseBuffer ((words s js).reverse ++ s .reverseBuffer)) := by
  induction js generalizing s with
  | nil => simpa [putFields, FiniteRoutine.ret, words, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using Routine.runs_ret s
  | cons j js ih =>
    let mid := Function.update s .reverseBuffer ((s (.field j)).reverse ++ s .reverseBuffer)
    have h₁ : (appendWord (.field j)).Runs (5*w+2) s mid := by
      simpa only [mid, hf j (List.mem_cons_self ..)] using
        appendWord_run (src := .field j) (by simp) (by simp) s ht
    have h₂ := ih mid (by simpa [mid] using ht) (fun i hi => by
      simpa [mid] using hf i (List.mem_cons_of_mem _ hi))
    have he : words mid js = words s js := by simp [words, mid]
    have hh := h₁.followedBy h₂
    rw [he] at hh
    rw [show 5*w+2+(js.length*(5*w+2)+1) = (js.length+1)*(5*w+2)+1 by ring] at hh
    simpa only [putFields, mid, Function.update_self, Function.update_idem, words, List.flatMap_cons,
      List.reverse_append, List.append_assoc, List.length_cons] using hh

/-- Staging canonical record words in the five registers produces precisely
the bits of the paper's physical slot, with no fresh choices. -/
theorem appendRecord_run {w : ℕ} (hw : 2 ≤ w) (record : Option (WordRecord w))
    (s : Stacks Port) (left : List Bool) (hleft : s .remaining = true::left)
    (ht : s .temp = []) (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j)) :
    appendRecord.Runs (25*w+12) s
      (emitted s left (List.ofFn ((recordFormat hw).encode record))) := by
  let next := Function.update s Port.remaining left
  have hwords (j : Fin 5) : next (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j) := by
    simpa [next] using hf j
  have h := putFields_run (List.finRange 5) next w (by simpa [next] using ht)
    (fun j _ => by rw [hwords, length_wordBits])
  have he : words next (List.finRange 5) = List.ofFn ((recordFormat hw).encode record) := by
    rw [SuccessorFields.raw_eq_flatten_words, Format.encode, Equiv.symm_apply_apply]
    unfold words
    rw [List.flatMap_def, List.ofFn_eq_map]
    simp only [hwords]
  rw [he] at h
  have hr := Routine.runs_popCase_true Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body hleft h
  rw [List.length_finRange, show 5*(5*w+2)+1+1=25*w+12 by ring] at hr
  simpa only [appendRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, emitted, next,
    Function.update_of_ne (by decide : Port.reverseBuffer ≠ Port.remaining)] using hr

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

private theorem update_frame (x tmp dst bits : List Bool) (k : CopyPort) :
    Function.update (frame x tmp dst) k bits = match k with
      | .src => frame bits tmp dst
      | .tmp => frame x bits dst
      | .dst => frame x tmp bits := by
  cases k <;> funext j <;> cases j <;> rfl

private theorem read_runs (x tmp dst : List Bool) :
    StackRuns copyCode (2*x.length+1) .read (frame x tmp dst)
      .restore (frame [] (x.reverse ++ tmp) dst) := by
  induction x generalizing tmp with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: tmp)

private theorem restore_runs_C072 (x tmp dst : List Bool) :
    StackRuns copyCode (3*tmp.length+1) .restore (frame x tmp dst)
      .done (frame (tmp.reverse ++ x) [] (tmp.reverse ++ dst)) := by
  induction tmp generalizing x dst with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame]); exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [frame, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_frame])
    exact ih (b :: x) (b :: dst)

private theorem copy_runs (x dst : List Bool) :
    StackRuns copyCode (5*x.length+2) .read (frame x [] dst) .done (frame x [] (x ++ dst)) := by
  have h := read_runs x [] dst
  rw [List.append_nil] at h
  have h' := restore_runs_C072 [] x.reverse dst
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
  rw [show 5*x.length+2 = (2*x.length+1) + (3*x.length+1) by omega]
  exact h.trans h'

/-- Each bit costs two instructions to save it and three to restore and copy it.
The two empty pops finish the scans. Only the destination changes. -/
theorem prependCopy_runs {K : Type} [DecidableEq K] (src dst tmp : K)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    (prependCopy src dst tmp).Runs (5 * (s src).length + 2) s
      (Function.update s dst (s src ++ s dst)) := by
  have inj : Function.Injective (copyPorts src dst tmp) := by
    intro i j h
    cases i <;> cases j <;> simp_all [copyPorts]
  apply FiniteRoutine.runs_ofStackCode_framed inj (normal := normal) rfl rfl
    (fun q h => by cases q <;> first | rfl | contradiction) (copy_runs (s src) (s dst))
  · intro i
    cases i <;> first | rfl | exact ht
  · intro i
    cases i <;> simp [copyPorts, frame, hsd, hdt.symm, ht]
  · intro i h
    exact Function.update_of_ne (Ne.symm (h .dst)) ..

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.Unary

open TapeWord

private theorem set_raw (xs out tmp v : List Bool) (p : Port) :
    Function.update (raw xs out tmp) p v = match p with
      | .bits => raw v out tmp
      | .out => raw xs v tmp
      | .tmp => raw xs out v := by
  cases p <;> funext k <;> cases k <;> rfl

private theorem double_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (3*n+1) (.double b) (bank xs n k) (.restore b) (bank xs 0 (k+2*n)) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction n generalizing k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show k + (2*n+2) = (k+1+1)+2*n by omega]
      using ih (k+1+1)

private theorem restore_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (2*k+1) (.restore b) (bank xs n k) (if b then .extra else .read)
      (bank xs (n+k) 0) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw]); exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    simpa only [List.replicate_zero, List.replicate_succ, show n+(k+1) = (n+1)+k by omega] using ih (n+1)

private theorem scan (xs : List Bool) (n : ℕ) : ∃ t, t + 7*n ≤ 7*eval xs n + 4*xs.length+1 ∧
    StackRuns code t .read (bank xs n 0) .done (bank [] (eval xs n) 0) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨1, by simp [eval]; omega, ?_⟩
    change StackRuns code 1 _ (raw [] _ _) _ (raw [] _ _)
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
    exact .nil ..
  | cons b xs ih =>
    obtain ⟨t, ht, tail⟩ := ih (2*n+b.toNat)
    have hd := double_runs b xs n 0
    have hr := restore_runs b xs 0 (2*n)
    simp only [Nat.zero_add] at hd hr
    have start : StackRuns code 1 .read (bank (b :: xs) n 0) (.double b) (bank xs n 0) := by
      change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
      exact .nil ..
    have endStep : StackRuns code b.toNat (if b then .extra else .read)
        (bank xs (2*n) 0) .read (bank xs (2*n+b.toNat) 0) := by
      cases b with
      | false => exact .nil ..
      | true =>
        change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])
        exact .nil ..
    refine ⟨_, ?_, (((start.trans hd).trans hr).trans endStep).trans tail⟩
    simp only [eval, List.foldl_cons, List.length_cons] at ht ⊢
    cases b <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem eval_value (xs : List Bool) (n : ℕ) :
    eval xs n = value xs.reverse + 2^xs.length*n := by
  induction xs generalizing n with
  | nil => simp [eval, value]
  | cons b xs ih =>
    change eval xs (2*n+b.toNat) = _
    rw [ih, List.reverse_cons, value_append, List.length_reverse, List.length_cons, pow_succ]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    ring

/-- The accumulator doubles once per bit. Charging each old unary mark to a newly
created mark bounds the total number of stack steps linearly in the final offset. -/
theorem runs (xs : List Bool) : ∃ t ≤ 7*value xs + 4*xs.length+1,
    routine.Runs t (bank xs.reverse 0 0) (bank [] (value xs) 0) := by
  obtain ⟨t, ht, run⟩ := scan xs.reverse 0
  simp only [eval_value, List.reverse_reverse, Nat.mul_zero, Nat.add_zero, List.length_reverse] at ht run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.Unary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

variable {w k : ℕ}

theorem fields_length (f : Frame w k) (i : Fin (k + 2)) : (fields f i).length = w :=
  length_wordBits _

theorem fields_flatten (f : Frame w k) :
    (List.ofFn (fields f)).flatten = f.words.flatMap wordBits := by
  have h := List.ofFn_congr (words_length f) (fun i => wordBits (f.words.get i))
  unfold fields
  rw [← h, List.ofFn_comp', List.ofFn_get, List.flatMap_def]

private theorem wordPorts_injective (i : Fin (k + 2)) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private theorem readWord_runs (i : Fin (k + 2)) (s : Stacks (Port k)) (data tail : List Bool)
    (hin : s .wire = data ++ tail) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (readWord i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .wire tail) (.field i) (data ++ s (.field i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro j
    cases j <;> simp [wordPorts, small]
  · intro j hj
    have hi : j ≠ .wire := Ne.symm (hj .input)
    have ho : j ≠ .field i := Ne.symm (hj .out)
    simp [hi, ho]

private theorem readWords_runs (data : Fin (k + 2) → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin (k + 2))) (hd : is.Nodup) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = is.flatMap data ++ tail) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readWords is).Runs (is.length * (6 * w + 2) + 1) s (afterRead s data is tail) := by
  induction is generalizing s with
  | nil =>
    have he : afterRead s data [] tail = s := by
      funext p
      cases p <;> simp_all [afterRead]
    rw [he, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ tail
    let mid := Function.update (Function.update s .wire rest) (.field i) (data i ++ s (.field i))
    have first : (readWord i).Runs (6 * w + 2) s mid := by
      rw [← hdata i]
      exact readWord_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    obtain ⟨hni, hdis⟩ := List.nodup_cons.mp hd
    have last := ih hdis mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterRead mid data is tail = afterRead s data (i :: is) tail := by
      funext p
      cases p with
      | field j => by_cases hj : j = i <;> simp_all [afterRead, mid]
      | wire | tag | width | tmp => simp [afterRead, mid]
    rw [he] at last
    rw [List.length_cons, Nat.add_mul, Nat.one_mul,
      show is.length * (6 * w + 2) + (6 * w + 2) + 1 =
        (6 * w + 2) + (is.length * (6 * w + 2) + 1) by omega]
    exact first.followedBy last

private theorem readTag_runs (b : Bool) (s : Stacks (Port k)) (tail : List Bool)
    (hin : s .wire = b :: tail) :
    (readTag k).Runs 2 s (Function.update (Function.update s .wire tail) .tag (b :: s .tag)) := by
  have push := Routine.runs_push (.tag : Port k) b (Function.update s .wire tail)
  simp only [Function.update_of_ne (show (Port.tag : Port k) ≠ .wire by simp)] at push
  cases b with
  | false => exact Routine.runs_popCase_false _ _ _ _ hin push
  | true => exact Routine.runs_popCase_true _ _ _ _ hin push

private theorem field_order (f : Frame w k) :
    (List.finRange (k + 2)).flatMap (fields f) = f.words.flatMap wordBits := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, fields_flatten]

/-- Decode the actual checked link bits, including canonical zero PC and
registers for a halted predecessor. The width stack is restored even at width zero. -/
theorem decode_runs (f : Frame w k) (suffix : List Bool) :
    (decode k).Runs ((k + 2) * (6 * w + 2) + 3)
      (incoming k w (f.bits ++ suffix)) (bank f suffix) := by
  let raw := incoming k w (f.bits ++ suffix)
  let tail := f.words.flatMap wordBits ++ suffix
  let mid := Function.update (Function.update raw .wire tail) .tag [f.halted]
  have first : (readTag k).Runs 2 raw mid := readTag_runs f.halted raw tail rfl
  have last := readWords_runs (fields f) (fields_length f) (List.finRange (k + 2))
    (List.nodup_finRange _) mid suffix (by simp [mid, tail, field_order])
    (by simp [mid, raw, incoming]) (by simp [mid, raw, incoming])
  have he : afterRead mid (fields f) (List.finRange (k + 2)) suffix = bank f suffix := by
    funext p
    cases p <;> simp [afterRead, bank, mid, raw, incoming]
  rw [he, List.length_finRange] at last
  rw [show (k + 2) * (6 * w + 2) + 3 = 2 + ((k + 2) * (6 * w + 2) + 1) by omega]
  exact first.followedBy last

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeCoefficient
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine Turing BurstRAM

variable {k : ℕ} {Q : Type*} [Fintype Q]

private theorem empty_fields (n : ℕ) : fields (List.replicate n []) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem packed_input (input : Word) :
    packed (inputStacks (k := k) input) = input.map bit ++ List.replicate (k+1) 0 := by
  simp [packed, inputStacks, List.ofFn_succ, empty_fields, List.replicate_succ]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeNamed
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Relabel a finite-control machine with all instructions preserved,
including both targets of each binary choice. -/
theorem stopsWithin_lift {K L Q R : Type*} [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels)
    (n : ℕ) (q : Q) (s : Stacks K) :
    StopsWithin target n (labels q) (installStacks ports base s) ↔ StopsWithin src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [StopsWithin, hc, StopsWithin]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

theorem labeledPort_injective (inputPort : K) : Function.Injective (labeledPort inputPort) := by
  intro i j h
  by_cases hi : i = inputPort <;> by_cases hj : j = inputPort <;>
    simp_all [labeledPort, Fin.succ_inj]
  exact (Fin.succ_ne_zero _ h.symm).elim

theorem installedInput (inputPort : K) (raw : Word) :
    installStacks (labeledPort inputPort) (inputStacks raw) (labeledInput inputPort raw) = inputStacks raw := by
  apply installStacks_eq (labeledPort_injective inputPort)
  intro p
  by_cases h : p = inputPort <;> simp [h, labeledPort, labeledInput, inputStacks]

variable [Fintype Q]

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAOperand
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

private theorem eq_flag (c : Bool) (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (TapeWord.scan Op.eq.step c xs ys).2 = (c && decide (xs = ys)) := by
  induction xs generalizing c ys with
  | nil =>
    have hnil : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TapeWord.scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [TapeWord.scan, ih _ ys (Nat.succ.inj hlen)]
      cases x <;> cases y <;> simp [Op.step]

private theorem flag {w : ℕ} (op : Op) (a b : Word w) :
    (TapeWord.scan op.step op.initial (wordBits a) (wordBits b)).2 = op.eval a b := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  cases op with
  | eq =>
    have he : wordBits a = wordBits b ↔ a = b := by
      refine ⟨fun h => Fin.ext ?_, congrArg wordBits⟩
      simpa only [value_wordBits] using congrArg value h
    simp [eq_flag _ _ _ hlen, Op.initial, Op.eval, he]
  | lt =>
    apply Bool.eq_iff_iff.mpr
    change (subScan false (wordBits a) (wordBits b)).2 = true ↔ decide (a.val < b.val) = true
    simpa only [value_wordBits, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq] using
      subScan_borrow (c := false) hlen

private theorem install_id (base small : Stacks ScanPort) : installStacks id base small = small := by
  funext i
  exact installStacks_at Function.injective_id base small i

private theorem drain (op : Op) (f : Bool) (out : List Bool) :
    StackRuns (code op) (out.length + 1) (.scan (.done f)) (scanStacks [] [] [] out)
      (.done f) (scanStacks [] [] [] []) := by
  have updateOut (x y : List Bool) : Function.update (scanStacks [] [] [] x) .out y =
      scanStacks [] [] [] y := by funext p; cases p <;> simp [scanStacks]
  induction out with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_nil, List.tail_nil, Option.elim_none, updateOut]
    exact .nil ..
  | cons b out ih =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_cons, List.tail_cons, Option.elim_some, updateOut]
    exact ih

/-- From two operand copies, return the exact conditional-jump decision and
empty all four ports in a width-independent control. -/
theorem word_run {w : ℕ} (op : Op) (a b : Word w) :
    StackRuns (code op) (6 * w + 3) (.scan (.left op.initial))
      (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (op.eval a b)) (scanStacks [] [] [] []) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  let u := TapeWord.scan op.step op.initial (wordBits a) (wordBits b)
  have hs := scanRuns op.step op.initial (wordBits a) (wordBits b) [] hlen
  have rows (q : ScanState) (h : (scanCode op.step q).returns = false) :
      code op (.scan q) = (scanCode op.step q).rename id State.scan := by
    cases q <;> first | rfl | contradiction
  have run := hs.lift id Function.injective_id State.scan (fun _ => []) rows
  simp only [install_id, length_wordBits, List.append_nil, flag] at run
  have hw : u.1.length = w := (length_scan op.step op.initial _ _ hlen).trans (length_wordBits a)
  have clear := drain op (op.eval a b) u.1
  rw [hw] at clear
  convert run.trans clear using 1
  omega

end TapeWord.Comparison

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

private theorem comparisonPorts_injective : Function.Injective (comparisonPorts (r := r) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (of_decide_eq_false rfl (Port.work.inj h))

theorem compareRegs_run (op : Comparison.Op) (x y : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    (compareRegs op x y).Runs (20 * w + 10) (bank pub persistent reg log)
      (Function.update (bank pub persistent reg log) (.work 0) [op.eval (reg x) (reg y)]) := by
  let s := bank pub persistent reg log
  let s₁ := Function.update s (.work 0) (wordBits (reg x))
  let s₂ := Function.update s₁ (.work 1) (wordBits (reg y))
  have hx : (loadOperand (.reg x) (.work 0)).Runs (7*w+3) s s₁ := by
    simpa only [s, s₁, bank, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg x) (dst := .work 0) (by simp)
        (by simp [copySafe]) (by simp [copySafe]) s rfl rfl
  have hy : (loadOperand (.reg y) (.work 1)).Runs (7*w+3) s₁ s₂ := by
    have h := loadOperand_runs (src := .reg y) (dst := .work 1) (by simp)
      (by simp [copySafe]) (by simp [copySafe]) s₁ (by rfl) (by rfl)
    change (loadOperand _ _).Runs (0 + 7 * (wordBits (reg y)).length + 3) s₁ s₂ at h
    simpa only [length_wordBits, Nat.zero_add] using h
  let kernel := testRoutine (r := r) (k := k) op
  let flag := op.eval (reg x) (reg y)
  have rows (q : Comparison.State) (hq : (Comparison.code op q).returns = false) :
      kernel.body.standalone (some q) = (Comparison.code op q).rename comparisonPorts some := by
    cases q with
    | scan => rfl
    | done => contradiction
  have scan := (Comparison.word_run op (reg x) (reg y)).lift comparisonPorts
    comparisonPorts_injective some s rows
  have hin : installStacks comparisonPorts s (scanStacks (wordBits (reg x)) (wordBits (reg y)) [] []) =
      s₂ := by
    apply installStacks_frame comparisonPorts_injective
    · intro i
      cases i <;> rfl
    · intro j hj
      exact (Function.update_of_ne (Ne.symm (hj .right)) ..).trans
        (Function.update_of_ne (Ne.symm (hj .left)) ..)
  have hout : installStacks comparisonPorts s (scanStacks [] [] [] []) = s :=
    installStacks_eq comparisonPorts_injective s _ (fun i => by cases i <;> rfl)
  rw [hin, hout] at scan
  have push : StackRuns kernel.body.standalone 1 (some (.done flag)) s none
      (Function.update s (.work 0) [flag]) := .cons (.push rfl) (.nil ..)
  have test : kernel.Runs ((6*w+3)+1) s₂ (Function.update s (.work 0) [flag]) := scan.trans push
  rw [show 20 * w + 10 = (7*w+3 + (7*w+3)) + ((6*w+3)+1) by omega]
  exact FiniteRoutine.Runs.followedBy (FiniteRoutine.Runs.followedBy hx hy) test

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAClear
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSiteFuel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteFuel

open Tally

private theorem round_eval (n H w u : ℕ) : round.eval (powered n H w u) = powered n H w (u+1) := by
  funext i
  cases i <;> simp (config := { decide := true }) [round, powered, initial, pow_succ]

theorem power_eval (n H w u : ℕ) : (power u).eval (initial n H w) = powered n H w u := by
  induction u with
  | zero => funext i; cases i <;> simp (config := { decide := true }) [power, powered, initial]
  | succ u ih => change round.eval ((power u).eval _) = _; rw [ih, round_eval]

private theorem power_ready (n H w u : ℕ) : (power u).ready (initial n H w) := by
  induction u with
  | zero => trivial
  | succ u ih =>
    simp only [power, Tally.Program.seq_ready, ih, true_and, power_eval]
    simp (config := { decide := true }) [round, powered, initial]

private theorem round_work (n H w u : ℕ) :
    round.work (powered n H w u) = 12*n^u*n + 8*n^u + 6 := by
  simp (config := { decide := true }) [round, powered, initial]
  ring

theorem power_work_le (n H w u : ℕ) :
    (power u).work (initial n H w) ≤ (26*u+2)*(n+1)^u := by
  induction u with
  | zero => simp [power]
  | succ u ih =>
    rw [power, Tally.Program.seq_work, power_eval, round_work]
    have hpow : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
    have hstep : (n+1)^u ≤ (n+1)^(u+1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
    have hmul : n^u*n ≤ (n+1)^(u+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hpow (Nat.le_succ n)
    have h₁ : 1 ≤ (n+1)^(u+1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hprev := ih.trans (Nat.mul_le_mul_left _ hstep)
    have hfu := hpow.trans hstep
    rw [Nat.mul_succ, show 26*u+26+2 = (26*u+2)+26 by omega, Nat.add_mul]
    rw [Nat.mul_assoc 12]
    omega

theorem eval_program (n H w u : ℕ) : (program u).eval (initial n H w) = result n H w u := by
  change bounds.eval ((power u).eval (initial n H w)) = _
  rw [power_eval]
  funext i
  cases i <;> simp (config := { decide := true }) [result, bounds, powered, initial, decrement, two_mul]

theorem runs (n H w u : ℕ) : (program u).code.Runs ((program u).work (initial n H w))
    (encode (initial n H w)) (encode (result n H w u)) := by
  apply eval_program n H w u ▸ (program u).spec _
  simp only [program, Tally.Program.seq_ready, power_ready, true_and, power_eval]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]

theorem bounds_work (n H w u : ℕ) :
    (program u).work (initial n H w) = (power u).work (initial n H w) +
      (22*H + 7*n^u + 7*w + 10*H*(n^u+w) + 13) := by
  simp only [program, Tally.Program.seq_work, power_eval, Nat.add_left_cancel_iff]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]
  ring

/-- Under the live transcript bounds, constructing all three tallies takes
a fixed polynomial number of stack instructions. -/
theorem work_le (n H w u : ℕ) (hu : 1 ≤ u) (hH : H ≤ 2*n) (hw : w ≤ n) :
    (program u).work (initial n H w) ≤ (26*u+113)*(n+1)^(u+1) := by
  let B := (n+1)^(u+1)
  have one : 1 ≤ B := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : n+1 ≤ (n+1)^u := Nat.le_self_pow (by omega) _
  have hp : (n+1)^u ≤ B := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
  have hn : n ≤ (n+1)^u := (Nat.le_succ n).trans hbase
  have hf : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
  have hmul : H*(n^u+w) ≤ 4*B := by
    calc
      _ ≤ (2*(n+1)) * (2*(n+1)^u) := Nat.mul_le_mul (hH.trans (by omega)) (by omega)
      _ = _ := by dsimp [B]; rw [pow_succ]; ring
  have hpower := (power_work_le n H w u).trans (Nat.mul_le_mul_left _ hp)
  rw [bounds_work, show 26*u+113 = (26*u+2)+111 by omega, Nat.add_mul]
  change _ ≤ (26*u+2)*B + 111*B
  rw [Nat.mul_assoc 10 H]
  omega

end RAMTape.SiteFuel

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EvaluatorInputBank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

variable {K : Type} [DecidableEq K]

private theorem put_raw (raw raw' : List Bool) (bank : Stacks K) :
    Function.update (frame raw bank) none raw' = frame raw' bank := by
  funext k
  cases k <;> simp [frame]

private theorem put_port (raw bs : List Bool) (bank : Stacks K) (k : K) :
    Function.update (frame raw bank) (some k) bs = frame raw (Function.update bank k bs) := by
  funext j
  cases j with
  | none => simp [frame]
  | some i => by_cases h : i = k <;> simp [frame, h]

private theorem read_tagged (k : K) (bits tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bits.length+1) (frame (tagged bits ++ tail) bank)
      (frame tail (Function.update bank k (bits.reverse ++ bank k))) := by
  induction bits generalizing bank with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, tagged, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, put_raw]
    exact .nil ..
  | cons b bits ih =>
    rw [show 3*(b::bits).length+1 = ((3*bits.length+1)+1)+1+1 by simp; omega]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [tagged, List.cons_append, frame, List.head?_cons, List.tail_cons, put_raw]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, List.head?_cons, List.tail_cons, put_raw, Option.elim_some]
    apply StackRuns.cons (StackStep.push (code := (readField k).standalone) rfl)
    have h := ih (Function.update bank k (b::bank k))
    simp only [Function.update_self, Function.update_idem] at h
    simp only [frame, put_port, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h

/-- Reading one field consumes its terminator and leaves the next field at
the top of the input. It uses three instructions per bit and one for the tag. -/
theorem readField_runs (k : K) (bs tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bs.length+1) (frame (fieldBits bs ++ tail) bank)
      (frame tail (Function.update bank k (bs ++ bank k))) := by
  simpa [fieldBits] using read_tagged k bs.reverse tail bank

end Evaluator.InputBank

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorCap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorCap

open TapeWord BurstRAM

private theorem update_stacks (x y t u word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x y t u) k word = match k with
      | .left => scanStacks word y t u
      | .right => scanStacks x word t u
      | .tmp => scanStacks x y word u
      | .out => scanStacks x y t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

private theorem save_run (c : Bool) (x y t u : List Bool) (hlen : x.length = y.length) :
    StackRuns code (4 * x.length + 1) (.left c) (scanStacks x y t u)
      (.restore (subScan c x y).2) (scanStacks [] [] (x.reverse ++ t) (y.reverse ++ u)) := by
  induction x generalizing c y t u with
  | nil =>
    have hy := List.length_eq_zero_iff.mp hlen.symm
    subst y
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons x xs ih =>
    cases y with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append, subScan, scan]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ _ (Nat.succ.inj hlen)

private theorem restore_run (c : Bool) (x y t u : List Bool) (hlen : t.length = u.length) :
    StackRuns code (4 * t.length + 1) (.restore c) (scanStacks x y t u)
      (.done c) (scanStacks (t.reverse ++ x) (u.reverse ++ y) [] []) := by
  induction t generalizing x y u with
  | nil =>
    have hu := List.length_eq_zero_iff.mp hlen.symm
    subst u
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
    exact .nil ..
  | cons a t ih =>
    cases u with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_stacks])
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- Exactly eight stack instructions per bit and two empty pops. The final
state holds the unsigned comparison and all four stacks have their entry values. -/
theorem run (x y : List Bool) (hlen : x.length = y.length) :
    StackRuns code (8 * x.length + 2) (.left true) (scanStacks x y [] [])
      (.done (decide (value x ≤ value y))) (scanStacks x y [] []) := by
  have hb : (subScan true x y).2 = decide (value x ≤ value y) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.toNat_true, Nat.lt_succ_iff, decide_eq_true_eq] using
      subScan_borrow (c := true) hlen
  have hf := save_run true x y [] [] hlen
  have hr := restore_run (subScan true x y).2 [] [] x.reverse y.reverse (by simpa)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, hb] at hf hr
  convert hf.trans hr using 1
  omega

/-- A caller can use any four distinct ports. The entire caller stack bank
is restored, and the caller can use the terminal flag to select its continuation. -/
theorem run_lift {K Q : Type*} [DecidableEq K] {target : StackCode K Q}
    (ports : ScanPort → K) (hp : Function.Injective ports) (labels : State → Q)
    (rows : ∀ q, (code q).returns = false → target (labels q) = (code q).rename ports labels)
    (s : Stacks K) (hlen : (s (ports .left)).length = (s (ports .right)).length)
    (ht : s (ports .tmp) = []) (hu : s (ports .out) = []) :
    StackRuns target (8 * (s (ports .left)).length + 2) (labels (.left true)) s
      (labels (.done (decide (value (s (ports .left)) ≤ value (s (ports .right)))))) s := by
  have he := installStacks_eq hp s (scanStacks (s (ports .left)) (s (ports .right)) [] [])
    (by intro k; cases k <;> first | rfl | exact ht | exact hu)
  simpa only [he] using (run _ _ hlen).lift ports hp labels s rows

end RAMTape.SuccessorCap

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.AffinePinIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

end AffinePin.Index

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Scratch fields are empty on entry. The public length's tagged bits are consumed only
from the peek stack, leaving the original input untouched. -/
theorem readLength_runs (f : LengthField) (s : Stacks Port) (bs tail : List Bool)
    (hin : s (.peek .input) = Evaluator.InputBank.fieldBits bs ++ tail)
    (hb : s .bits = []) (hh : s .high = []) (hs : s .scratch = []) (hc : s (counter f) = []) :
    ∃ t ≤ 7*TapeWord.value bs + 9*bs.length+3, (readLength f).Runs t s
      (Function.update (Function.update s (.peek .input) tail) (counter f)
        (List.replicate (TapeWord.value bs) true)) := by
  let u := Function.update (Function.update s (.peek .input) tail) Port.bits bs
  let z := Function.update (Function.update s (.peek .input) tail) (counter f) (List.replicate (TapeWord.value bs) true)
  have raw := Evaluator.InputBank.readField_runs () bs tail (fun _ => [])
  have r : ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).Runs
      (3*bs.length+1) s u := by
    apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed
      (by decide : Function.Injective readPorts) raw
    · intro k; cases k <;> first | exact hin | exact hb
    · intro k; cases k <;> simp [readPorts, u, Evaluator.InputBank.frame]
    · intro k hk
      have h₁ : k ≠ .peek .input := fun e => hk none e.symm
      have h₂ : k ≠ .bits := fun e => hk (some ()) e.symm
      simp [u, h₁, h₂]
  obtain ⟨t, ht, dec⟩ := AffinePin.Index.decode_runs bs
  have hd : (AffinePin.Index.decode.onPorts (decodePorts f)).Runs t u z := by
    apply AffinePin.Index.decode.runs_onPorts_framed
      (by cases f <;> decide : Function.Injective (decodePorts f)) dec
    · intro k; cases k <;> cases f <;> simp_all [u, decodePorts, counter, AffinePin.Index.bank]
    · intro k; cases k <;> cases f <;> simp_all [z, decodePorts, counter, AffinePin.Index.bank]
    · intro k hk
      have h₁ : k ≠ .bits := fun e => hk .bits e.symm
      have h₂ : k ≠ counter f := fun e => hk .index e.symm
      simp [z, u, h₁, h₂]
  exact ⟨_, by omega, r.followedBy hd⟩

/-- The finite table starts on the unmodified whole input. Its running time is linear in
the input length, the tagged binary lengths, and the two decoded numerical values. -/
theorem header_runs (table mem inc rest : List Bool) :
    let pref := UniversalMachine.unary table.length ++ table
    let raw := pref ++ parameters mem inc ++ rest
    ∃ t ≤ 5*raw.length + 10*table.length + 7*(TapeWord.value mem + TapeWord.value inc) +
      9*(mem.length+inc.length) + 14, header.Runs t (initial raw)
      (prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc)) := by
  intro pref raw
  let s := Function.update (initial raw) (.peek .input) raw
  let u := Function.update (Function.update s (.peek .input) (parameters mem inc ++ rest)) (.peek .prefix) pref
  let z := Function.update (Function.update u (.peek .input) (Evaluator.InputBank.fieldBits inc ++ rest))
    (counter .memory) (List.replicate (TapeWord.value mem) true)
  have c : copyInput.Runs (5*raw.length+2) (initial raw) s := by
    have h := prependCopy_runs (Port.cut .input) (.peek .input) .scratch
      (by decide) (by decide) (by decide) (initial raw) rfl
    simpa [copyInput, initial, s] using h
  have p : readPrefix.Runs (10*table.length+6) s u := by
    have src := InputReader.prefixRoutine_runs (s ∘ Port.peek) table (parameters mem inc ++ rest)
      (by simp [s, raw, pref, List.append_assoc]) rfl rfl rfl
    apply (FiniteRoutine.ofRoutine InputReader.prefixRoutine).runs_onPorts_framed
      (by decide : Function.Injective Port.peek) src
    · exact fun _ => rfl
    · intro k; cases k <;> rfl
    · intro k hk
      simp [u, Function.update_of_ne (fun e => hk .input e.symm), Function.update_of_ne (fun e => hk .prefix e.symm)]
  obtain ⟨t₁, ht₁, a⟩ := readLength_runs .memory u mem (Evaluator.InputBank.fieldBits inc ++ rest)
    (by simp [u, parameters, List.append_assoc]) rfl rfl rfl rfl
  obtain ⟨t₂, ht₂, b⟩ := readLength_runs .routing z inc rest rfl rfl rfl rfl rfl
  have out : Function.update (Function.update z (.peek .input) rest) (counter .routing)
        (List.replicate (TapeWord.value inc) true) =
      prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc) := by
    funext k; rcases k with k | k | _ | _ | _ <;> first | cases k <;> rfl | rfl
  rw [out] at b
  refine ⟨_, by omega, (c.followedBy p).followedBy (a.followedBy b)⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordBuffer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

/-- Constructing a single probe or initialization record does not change
the caller's five word registers. It extends the physical array once. -/
theorem Holds.emit {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) (hfree : records.length < 4*H) (r : WordRecord w)
    (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words (some r) j)) :
    let left := List.replicate (4*H-(records.length+1)) true
    let t := emitted s left (List.ofFn ((recordFormat hw).encode (some r)))
    appendRecord.Runs (25*w+12) s t ∧ Holds hw H (records++[r]) t := by
  dsimp only
  have hlen : 4*H-records.length = 4*H-(records.length+1)+1 := by omega
  refine ⟨appendRecord_run hw (some r) s _ (by rw [h.remaining, hlen, List.replicate_succ]) h.scratch hf,
    ⟨by simp; omega, by simpa [emitted] using h.scratch, by simpa [emitted] using h.zeros, ?_, ?_,
      by simpa [emitted] using h.output⟩⟩
  · simp [emitted]
  · simp [emitted, h.buffer, serialized, List.reverse_append]

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

private theorem ports_inj (m : Move) : Function.Injective (ports m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> simp_all [ports, Move.src, Move.dst]

private theorem scan_runs {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A)
    (a final : A) (s : Stacks Port) (z : List Bool) {t : ℕ}
    (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = [])
    (h : StackRuns (Operand.code step) t (.clear a) (scanStacks (s m.src) [] [] (s m.dst))
      (.done final) (scanStacks (s m.src) [] [] z)) :
    (scan m step a).Runs t s (Function.update s m.dst z) := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports_inj m) (normal := normal) rfl
    (exit := .done final) rfl (fun q hn => by cases q <;> first | rfl | contradiction) h
  · intro i; cases i <;> first | rfl | exact ht | exact ho
  · intro i
    cases m <;> cases i <;> simp [ports, Move.dst, Move.src, scanStacks, ht, ho]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk .out)) ..

private theorem delay_spec (p : Bool) (xs : List Bool) :
    (Operand.emitted delay p xs).1.length = xs.length ∧
    value (Operand.emitted delay p xs).1 + 2^xs.length * (Operand.emitted delay p xs).2.toNat =
      p.toNat + 2*value xs := by
  induction xs generalizing p with
  | nil => simp [Operand.emitted, value]
  | cons b xs ih =>
    obtain ⟨hl, hv⟩ := ih b
    simp only [Operand.emitted, delay, List.length_cons, hl, value, pow_succ]
    constructor
    · trivial
    · rw [show 2^xs.length*2*(Operand.emitted delay b xs).2.toNat =
          2*(2^xs.length*(Operand.emitted delay b xs).2.toNat) by ring]
      omega

private theorem inc_emitted (p : Bool) (xs : List Bool) :
    Operand.emitted inc p xs = UnaryWord.incScan p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => simp [Operand.emitted, UnaryWord.incScan, inc, ih]

/-- The word scanner performs one pass in each direction and clears the old destination. -/
theorem load_runs {w : ℕ} (m : Move) (op : Op) (s : Stacks Port) (a : Word w)
    (hs : s m.src = wordBits a) (ht : s (.buffer .temp) = []) (ho : s (.buffer .output) = []) :
    (load m op).Runs ((s m.dst).length + 7*w+3) s
      (Function.update s m.dst (wordBits (Fin.ofNat (2^w) (op.eval a.val)))) := by
  let xs := wordBits a
  have len : xs.length = w := length_wordBits _
  cases op with
  | copy =>
    have ha : Fin.ofNat (2^w) a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [Op.eval, ha]
    apply scan_runs m _ _ () _ _ ht ho
    simpa only [hs, length_wordBits] using Operand.copy_run (wordBits a) (s m.dst)
  | literal n =>
    obtain ⟨z, hr⟩ := Operand.literal_run n a (s m.dst)
    apply scan_runs m _ _ z _ _ ht ho
    simpa only [hs, Op.eval] using hr
  | double p =>
    obtain ⟨hl, hv⟩ := delay_spec p xs
    let z := Operand.emitted delay p xs
    have hlo := value_lt z.1
    rw [show z.1.length = w from hl.trans len] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (2*a.val+p.toNat)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl.trans len)
      rw [value_wordBits, Fin.val_ofNat, Nat.add_comm]
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) hv
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, xs, length_wordBits, Op.eval, ← he] using Operand.run delay p xs (s m.dst)
  | increment =>
    let z := UnaryWord.incScan true xs
    have hl : z.1.length = w := (UnaryWord.incScan_length ..).trans len
    have hlo := value_lt z.1
    rw [hl] at hlo
    have he : z.1 = wordBits (Fin.ofNat (2^w) (a.val+1)) := by
      apply eq_of_length_value (by simp only [length_wordBits]; exact hl)
      rw [← Nat.mod_eq_of_lt hlo]
      have hmod := congrArg (· % (2^w)) (UnaryWord.incScan_value true xs)
      simpa only [len, Nat.add_mul_mod_self_left, xs, value_wordBits,
        Bool.toNat_true, Fin.val_ofNat] using hmod
    apply scan_runs m _ _ z.2 _ _ ht ho
    simpa only [hs, inc_emitted, xs, length_wordBits, Op.eval, ← he] using Operand.run inc true xs (s m.dst)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitRecord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

private theorem field_value {w a : ℕ} (hw : 2 ≤ w) (ha : a < 2^w) (phase b : Bool) (j : Fin 5) :
    word w ((fieldOp phase b j).eval (word w a).val) =
      (recordFormat hw).words (some (half w a b phase)) j := by
  have small : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  fin_cases j <;> cases phase <;> apply Fin.ext <;>
    first | rfl | (change (_ % (2^w)) = _; simp [fieldOp, Op.eval, word, half,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show 2 < 2^w by omega),
      Nat.mod_eq_of_lt (show 3 < 2^w by omega), recordFormat] <;> rfl)

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem updateField (ready : Ready hw H a bs rs s) (j : Fin 5) (z : Word w) :
    Ready hw H a bs rs (Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)) := by
  refine ⟨by simpa using ready.bits, by simpa using ready.cursor, ?_, ?_⟩
  · rcases ready.buffer with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6⟩
  · intro i
    by_cases hij : i = j
    · subst i; simp
    · simpa [hij] using ready.fields i

private theorem stage_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w) (phase b : Bool)
    (js : List (Fin 5)) :
    ∃ t out, t ≤ js.length*(8*w+3)+1 ∧ (stage phase b js).Runs t s out ∧
      Ready hw H a bs rs out ∧
      ∀ j, out (.buffer (.field j)) =
        if j ∈ js then BurstRAM.wordBits ((recordFormat hw).words (some (half w a b phase)) j)
        else s (.buffer (.field j)) := by
  induction js generalizing s with
  | nil => exact ⟨1,s,by simp,Routine.runs_ret s,ready,by simp⟩
  | cons j js ih =>
    let z := (recordFormat hw).words (some (half w a b phase)) j
    let mid := Function.update s (.buffer (.field j)) (BurstRAM.wordBits z)
    have run := load_runs (.stage j) (fieldOp phase b j) s (word w a) ready.cursor
      ready.buffer.scratch ready.buffer.output
    simp only [Move.dst, field_value hw ha] at run
    obtain ⟨t,out,ht,hr,hs,hf⟩ := ih (s := mid) (updateField ready j z)
    refine ⟨_, out, ?_, run.followedBy hr, hs, ?_⟩
    · rw [List.length_cons, Nat.succ_mul js.length (8*w+3)]; have := ready.fields j; omega
    · intro i
      rw [hf]
      by_cases hi : i ∈ js <;> by_cases hj : i = j <;> simp_all [mid,z]

/-- Emission restores the address and consumes exactly one free slot. Field one keeps the
address available to the subsequent increment even after the final write. -/
theorem emitHalf_runs (ready : Ready hw H a bs rs s) (ha : a < 2^w)
    (free : rs.length < 4*H) (phase b : Bool) :
    ∃ t out, t ≤ 65*w+28 ∧ (emitHalf phase b).Runs t s out ∧
      Ready hw H a bs (rs ++ [half w a b phase]) out ∧
      out (.buffer (.field 1)) = BurstRAM.wordBits (word w a) := by
  obtain ⟨t,mid,ht,hr,hm,hfields⟩ := stage_runs ready ha phase b (List.finRange 5)
  let r := half w a b phase
  have hf (j : Fin 5) : mid (.buffer (.field j)) = BurstRAM.wordBits ((recordFormat hw).words (some r) j) :=
    by simpa only [List.mem_finRange, ite_true] using hfields j
  obtain ⟨em, holds⟩ := hm.buffer.emit free r hf
  let small := RecordBuffer.emitted (mid ∘ Port.buffer) (List.replicate (4*H-(rs.length+1)) true)
    (List.ofFn ((recordFormat hw).encode (some r)))
  let out := installStacks Port.buffer mid small
  have hu (k : RecordBuffer.Port) : out (.buffer k) = small k := installStacks_at (fun _ _ he => Port.buffer.inj he) ..
  have ho {k : Port} (hk : ∀ p, Port.buffer p ≠ k) : out k = mid k := installStacks_outside _ _ hk
  have he : (RecordBuffer.appendRecord.onPorts Port.buffer).Runs (25*w+12) mid out := by
    exact RecordBuffer.appendRecord.runs_onPorts_framed (fun _ _ he => Port.buffer.inj he) em (fun _ => rfl) hu
      (fun _ hk => ho hk)
  refine ⟨_,out,?_,hr.followedBy he,?_,?_⟩
  · rw [List.length_finRange] at ht; omega
  · refine ⟨(ho (by simp)).trans hm.bits, (ho (by simp)).trans hm.cursor, ?_, ?_⟩
    · have eq : out ∘ Port.buffer = small := funext hu
      rw [eq]
      exact holds
    · intro j
      rw [hu]
      simpa [small, RecordBuffer.emitted] using hm.fields j
  · rw [hu]
    simpa [small, RecordBuffer.emitted, r, recordFormat, half] using hf 1

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

private theorem consume (s : Stacks K) (t : ℕ) :
    Function.update (bank s (t+1)) (.inr ()) ((bank s (t+1) (.inr ())).tail) = bank s t := by
  funext i
  cases i with
  | inl => simp [bank]
  | inr u => cases u; simp [bank, List.replicate_succ]

private theorem modify (s : Stacks K) (t : ℕ) (k : K) (v : List Bool) :
    Function.update (bank s t) (.inl k) v = bank (Function.update s k v) t := by
  funext i
  cases i with
  | inl j => by_cases h : j = k <;> simp [bank, h]
  | inr u => simp [bank]

/-- On every initial bank, malformed or otherwise, the guarded validator stops and returns
precisely the signed path sum of its source at the fuel limit. -/
theorem executes (src : StackCode K Q) (neg : Q → Bool) (q : Q) (s : Stacks K) (fuel : ℕ) :
    StopsWithin (code src) (2*fuel+2) (.check q) (bank s fuel) ∧
    TeamStack.paths (code src) (negative neg) (2*fuel+2) (.check q) (bank s fuel) =
      TeamStack.paths src neg fuel q s := by
  induction fuel generalizing q s with
  | zero => simp [StopsWithin, TeamStack.paths, code, bank, TeamTape.haltWeight]
  | succ t ih =>
    rw [show 2*(t+1)+2 = ((2*t+2)+1)+1 by omega]
    generalize he : 2*t+2 = left at ih ⊢
    have hp : (bank s (t+1) (.inr ())).head?.isSome = true := by simp [bank, List.replicate_succ]
    simp only [StopsWithin, code, hp, ↓reduceIte, consume, TeamStack.paths]
    cases h : src q with
    | push k b r => simpa only [StackOp.rename, bank_inl, modify] using ih r (Function.update s k (b :: s k))
    | pop k f => simpa only [StackOp.rename, Function.comp_apply, bank_inl, modify] using ih (f (s k).head?) (Function.update s k (s k).tail)
    | goto r => exact ih r s
    | choose l r => exact ⟨⟨(ih l s).1, (ih r s).1⟩, congrArg₂ (· + ·) (ih l s).2 (ih r s).2⟩
    | halt b => simp [negative]

end TeamGuard

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamClockedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K]

omit [DecidableEq K] in
private theorem reader_inj (input : K) : Function.Injective (readerPort input) := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [readerPort]

omit [DecidableEq K] in
private theorem guard_inj : Function.Injective (guardPort (K := K)) := by
  rintro (p | ⟨⟩) (r | ⟨⟩) <;> simp [guardPort]

private theorem startup_runs (input : K) (u : ℕ) (raw : Word) :
    (startup input u).Runs (prepSteps u raw.length) (labeledInput (Port.user input) raw) (prepared input u raw) := by
  let s := labeledInput (Port.user input) raw
  let mid := Function.update s (.tally .length) (List.replicate raw.length true)
  let small := labeledInput InputPort.input raw
  have pre := InputReader.lengthRoutine_runs small (by simp [small, labeledInput])
  have hpre : ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).Runs
      (5*raw.length+2) s mid := by
    apply FiniteRoutine.runs_onPorts_framed _ (reader_inj input) (h := pre)
    · intro k; cases k <;> simp [readerPort, s, small, labeledInput]
    · intro k; cases k <;> simp [readerPort, mid, s, small, labeledInput]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .size)) ..
  have pow := SiteFuel.runs raw.length 0 0 u
  have hpow : ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally).Runs
      ((SiteFuel.program u).work (SiteFuel.initial raw.length 0 0)) mid (prepared input u raw) := by
    apply FiniteRoutine.runs_onPorts_framed _ (fun _ _ => Port.tally.inj) (h := pow)
    · intro k; cases k <;> simp [mid, s, labeledInput, Tally.encode, SiteFuel.initial]
    · intro k; cases k <;> simp [prepared, labeledInput, Tally.encode, SiteFuel.initial, SiteFuel.result, SiteFuel.powered]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .fuel)) ..
  exact hpre.followedBy hpow

private theorem startup_linked (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) (raw : Word) :
    StackRuns (code input u src start) (prepSteps u raw.length) (.inl (startup input u).body.entry)
      (labeledInput (Port.user input) raw) (.inr (.check start)) (prepared input u raw) := by
  let label (z : Option (startup input u).State) : (startup input u).State ⊕ TeamGuard.Phase Q := z.elim (.inr (.check start)) Sum.inl
  have row (q) (hc : ((startup input u).body.standalone q).returns = false) :
      code input u src start (label q) = ((startup input u).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  let base := labeledInput (Port.user input) raw
  have eqs (s : Stacks (Port K)) : installStacks id base s = s := by
    funext i; exact installStacks_at Function.injective_id base s i
  simpa only [eqs, label, Option.elim_some, Option.elim_none] using (startup_runs input u raw).lift id Function.injective_id label base row

/-- The fixed input-measuring machine halts on every string. Its path value is the original
validator's signed count at exactly `raw.length^u` steps, even when the latter times out. -/
theorem stack_run (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) (raw : Word) :
    let T := 2 * raw.length^u + 2 + prepSteps u raw.length
    let P := code input u src start
    let q := Sum.inl (startup input u).body.entry
    let s := labeledInput (Port.user input) raw
    StopsWithin P T q s ∧ TeamStack.paths P (negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (labeledInput input raw) := by
  intro T P q s
  let sz := raw.length^u
  let data := labeledInput input raw
  let base := prepared input u raw
  have hbase : installStacks guardPort base (TeamGuard.bank data sz) = base := by
    apply installStacks_eq guard_inj
    rintro (p | ⟨⟩) <;> simp [base, data, sz, prepared, guardPort, TeamGuard.bank, labeledInput]
  have ⟨hs, hv⟩ := TeamGuard.executes src neg start data sz
  have hst := (stopsWithin_lift (target := P) guardPort guard_inj Sum.inr base (fun _ => rfl)
    (2*sz+2) (.check start) (TeamGuard.bank data sz)).mpr hs
  have hval := TeamGuard.paths_lift (target := P) (neg := TeamGuard.negative neg) (neg' := negative input u neg)
    guardPort guard_inj Sum.inr base (fun _ => rfl) (fun _ => rfl) (2*sz+2) (.check start) (TeamGuard.bank data sz)
  rw [hbase] at hst hval
  have prep := startup_linked input u src start raw
  exact ⟨(prep.stopsWithin_iff (2*sz+2)).mpr hst,
    (TeamGuard.runs_paths prep (negative input u neg) (2*sz+2)).trans (hval.trans hv)⟩

/-- The complete startup, timeout checks, and quadratic two-tape compilation fit the
actual `n^100` coefficient clock. The length threshold may depend on the fixed stack bank. -/
theorem eventually_tape_clock (ports u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100) :
    ∀ᶠ n : ℕ in atTop, let T := 2*n^u + 2 + prepSteps u n
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  let c := (26*u+113)*2^(u+1)
  filter_upwards [eventually_ge_atTop (max 28 (max ports (c+11)))] with n hn
  have hn28 := (le_max_left ..).trans hn
  have hports := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hc := (le_max_right ..).trans ((le_max_right ..).trans hn)
  have hn1 : 1 ≤ n := by omega
  let B := n^(u+1)
  have hBn : n ≤ B := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hBu : n^u ≤ B := Nat.pow_le_pow_right hn1 (Nat.le_succ u)
  have hp := SiteFuel.work_le n 0 0 u hu (Nat.zero_le _) (Nat.zero_le _)
  have hm : (n+1)^(u+1) ≤ (2*n)^(u+1) := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hm
  have hh := hp.trans (Nat.mul_le_mul_left (26*u+113) hm)
  rw [← Nat.mul_assoc] at hh
  change _ ≤ c*B at hh
  let T := 2*n^u+2+prepSteps u n
  have hT : T ≤ n^(u+2) := calc
    _ ≤ (c+11)*B := by dsimp only [T, prepSteps]; rw [Nat.add_mul]; omega
    _ ≤ n*B := Nat.mul_le_mul_right _ hc
    _ = _ := (Nat.pow_succ' ..).symm
  have hBig : n ≤ n^(u+2) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  change T * (6*(n+ports+T)+4) ≤ _
  calc
    _ ≤ n^(u+2)*(28*n^(u+2)) := Nat.mul_le_mul hT (by omega)
    _ = 28*n^(2*(u+2)) := by rw [Nat.mul_comm 2 (u+2), pow_mul]; ring
    _ ≤ n*n^(2*(u+2)) := Nat.mul_le_mul_right _ hn28
    _ = n^(2*(u+2)+1) := (Nat.pow_succ' ..).symm
    _ ≤ n^100 := Nat.pow_le_pow_right hn1 hexp

variable [Fintype K] [Fintype Q]

end TeamClocked

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputStack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

private theorem sign_difference (c : StackCode K Q) (test : Q → Bool) (t : ℕ)
    (q : Q) (s : Stacks K) :
    TeamStack.paths c (fun _ => false) t q s - TeamStack.paths c test t q s =
      2 * (count c test t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [TeamStack.paths, count, hc] using ih _ _
    | choose l r =>
      simp only [TeamStack.paths, count, hc, Nat.cast_add]
      linarith only [ih l s, ih r s]
    | halt b => cases b <;> cases h : test q <;> simp [TeamStack.paths, count, hc, h, TeamTape.haltWeight]

private theorem paths_eq_count_sum [Fintype F] [DecidableEq F] (c : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths c w t q s = ∑ v : F, (count c (fun r => decide (w r = v)) t q s : F) * v := by
  induction t generalizing q s with
  | zero => simp [paths, count]
  | succ t ih =>
    cases hc : c q with
    | push | pop | goto => simpa only [paths, count, hc] using ih _ _
    | choose l r =>
      simp only [paths, count, hc, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    | halt b =>
      cases b <;> simp [paths, count, hc, Bool.toNat, Bool.cond_decide, ite_mul]

/-- Relabeling a stack bank and its finite control preserves the field value with
arbitrary accepting weights. -/
theorem paths_lift {L R : Type*} [DecidableEq L] {src : StackCode K Q} {target : StackCode L R}
    {w : Q → F} {w' : R → F} (ports : K → L) (hp : Function.Injective ports)
    (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hv : ∀ q, w' (labels q) = w q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    paths target w' t (labels q) (installStacks ports base s) = paths src w t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [paths, hc, paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hv]

variable {Port State : Type} [DecidableEq Port]

/-- The named clock wrapper produces the genuine field-valued sum at the chosen
source fuel limit, even for malformed physical inputs. -/
theorem clock_value [Fintype F] (input : Port) (u : ℕ) (src : StackCode Port State)
    (w : State → F) (start : State) (raw : Word) :
    let T := 2 * raw.length^u + 2 + TeamClocked.prepSteps u raw.length
    let P := TeamClocked.code input u src start
    let q := Sum.inl (TeamClocked.startup input u).body.entry
    let s := StackCompiler.labeledInput (TeamClocked.Port.user input) raw
    paths P (clockWeight input u w) T q s =
      paths src w (raw.length^u) start (StackCompiler.labeledInput input raw) := by
  classical
  intro T P q s
  have test (neg : State → Bool) : TeamStack.paths P (TeamClocked.negative input u neg) T q s =
      TeamStack.paths src neg (raw.length^u) start (StackCompiler.labeledInput input raw) :=
    (TeamClocked.stack_run input u src neg start raw).2
  have hzero : TeamClocked.negative input u (fun _ : State => false) = fun _ => false := by
    funext z
    rcases z with _ | (_ | _ | _) <;> rfl
  rw [paths_eq_count_sum, paths_eq_count_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  have hv' : 0 ≠ v := Ne.symm hv
  let neg := fun z => decide (w z = v)
  have hneg : TeamClocked.negative input u neg = fun z => decide (clockWeight input u w z = v) := by
    funext z
    rcases z with _ | (_ | _ | _) <;> simp [TeamClocked.negative, TeamGuard.negative, clockWeight, neg, hv']
    exact decide_eq_decide.mpr Iff.rfl
  have htotal := test (fun _ => false)
  rw [hzero] at htotal
  have htest := test neg
  rw [hneg] at htest
  have h₁ := sign_difference P (fun z => decide (clockWeight input u w z = v)) T q s
  have h₂ := sign_difference src neg (raw.length^u) start (StackCompiler.labeledInput input raw)
  have hcount : count P (fun z => decide (clockWeight input u w z = v)) T q s =
      count src neg (raw.length^u) start (StackCompiler.labeledInput input raw) := by omega
  rw [hcount]

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateRepresentation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateFragment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISA
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

theorem Kernel.accepts_iff {op : BinaryOp} (k : Kernel op) (q : k.Q) :
    k.accepts q = true ↔ k.code q = .halt true := by
  cases h : k.code q with
  | halt b => cases b <;> simp [Kernel.accepts, h]
  | push | pop | goto | choose => simp [Kernel.accepts, h]

theorem wordKernel_entry (op : BinaryOp) :
    (wordKernel op).accepts (wordKernel op).entry = false := by cases op <;> rfl

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAStage
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

private theorem kernelPort_inj (routine : Kernel op) :
    Function.Injective (kernelPort (r := r) (k := k) routine) := by
  intro i j h
  apply routine.index_injective
  exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (Port.work.inj h))

private theorem kernel_safe (routine : Kernel op) (i : routine.K) :
    copySafe (kernelPort (r := r) (k := k) routine i) := by
  have h := (routine.index i).isLt
  constructor <;> intro he <;> apply Port.work.inj at he <;>
    apply congrArg Fin.val at he <;> change (routine.index i).val = _ at he <;> omega

private theorem reg_safe (i : Fin r) : copySafe (Port.reg i : Port r k) := by simp [copySafe]

private theorem install_operands (routine : Kernel op) (s : Stacks (Port r k)) (x y : List Bool)
    (h : ∀ i, s (.work i) = []) :
    installStacks (kernelPort routine) s (operandStacks routine.lhs routine.rhs x y) =
      Function.update (Function.update s (kernelPort routine routine.lhs) x)
        (kernelPort routine routine.rhs) y := by
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  change installStacks p s _ = Function.update (Function.update s (p routine.lhs) x) (p routine.rhs) y
  funext j
  by_cases hm : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hm
    rw [installStacks_at hi]
    have hpi : s (p i) = [] := h _
    by_cases he : i = routine.lhs
    · subst i
      simp [operandStacks, Function.update_of_ne (hi.ne routine.lhs_ne_rhs)]
    · by_cases hf : i = routine.rhs
      · subst i
        simp [operandStacks, he]
      · simp [operandStacks, he, hf, Function.update_of_ne (hi.ne he), Function.update_of_ne (hi.ne hf), hpi]
  · have hl : j ≠ p routine.lhs := fun he => hm ⟨_, he.symm⟩
    have hr : j ≠ p routine.rhs := fun he => hm ⟨_, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hm), Function.update_of_ne hr, Function.update_of_ne hl]

private theorem clear_result (routine : Kernel op) (final : Stacks routine.K)
    (s : Stacks (Port r k)) (hwork : ∀ i, s (.work i) = []) (dst : Fin r) (value : List Bool) :
    cleared (workPorts r k) (Function.update (installStacks (kernelPort routine) s final) (.reg dst) value) =
      Function.update s (.reg dst) value := by
  funext j
  by_cases hm : j ∈ workPorts r k
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [cleared, hm, hwork]
  · simp only [cleared, hm, ↓reduceIte]
    by_cases he : j = .reg dst
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact installStacks_outside _ _ fun i eq => hm (List.mem_ofFn.mpr ⟨_, eq⟩)

/-- Every binary opcode restores the architectural bank with exactly its
destination register updated. The bound covers staging, arithmetic, writeback
and cleanup of all sixteen work stacks, even for division by zero. -/
theorem binary_runs (op : BinaryOp) (dst lhs rhs : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 100 * (w + 1)^2, (binary op dst lhs rhs).Runs t (bank pub persistent reg log)
      (bank pub persistent (Function.update reg dst (op.eval (reg lhs) (reg rhs))) log) := by
  let routine := wordKernel op
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  have safe : ∀ i, copySafe (p i) := kernel_safe routine
  let s := bank pub persistent reg log
  let a := reg lhs
  let b := reg rhs
  let s₁ := Function.update s (p routine.lhs) (wordBits a)
  let s₂ := Function.update s₁ (p routine.rhs) (wordBits b)
  have h1 : (loadOperand (.reg lhs) (p routine.lhs)).Runs (7*w+3) s s₁ := by
    simpa [s, s₁, p, kernelPort, bank, a] using loadOperand_runs (src := .reg lhs) (dst := p routine.lhs)
      (by simp [p, kernelPort]) (reg_safe _) (safe _) s rfl rfl
  have h₁ : p routine.rhs ≠ p routine.lhs := hi.ne routine.lhs_ne_rhs.symm
  have s14 : s₁ (.work 14) = [] := Function.update_of_ne (safe _).1.symm ..
  have s15 : s₁ (.work 15) = [] := Function.update_of_ne (safe _).2.symm ..
  have h2 : (loadOperand (.reg rhs) (p routine.rhs)).Runs (7*w+3) s₁ s₂ := by
    have hs : s₁ (.reg rhs) = wordBits b := Function.update_of_ne (by simp [p, kernelPort]) ..
    have hd : s₁ (p routine.rhs) = [] := Function.update_of_ne h₁ ..
    simpa only [hs, hd, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg rhs) (dst := p routine.rhs) (by simp [p, kernelPort])
        (reg_safe _) (safe _) s₁ s14 s15
  obtain ⟨n, q, final, hn, run, hexit, hout, hbound⟩ := routine.run a b
  let s₃ := installStacks p s final
  have h3 : (arithmeticKernel op).Runs n s₂ s₃ := by
    have hr := FiniteRoutine.runs_ofStackCode hi (normal := routine.accepts) (wordKernel_entry op)
      ((routine.accepts_iff _).mpr hexit) (fun u hu => by rw [(routine.accepts_iff _).mp hu]; rfl) s run
    rw [install_operands routine s _ _ (fun _ => rfl)] at hr
    exact hr
  have hread : s₃ (p routine.out) = wordBits (op.eval a b) :=
    (installStacks_at hi s final _).trans hout
  have hdst : s₃ (.reg dst) = wordBits (reg dst) :=
    installStacks_outside _ _ (by simp [p, kernelPort])
  have h14 : s₃ (.work 14) = [] := installStacks_outside _ _ (fun i => (safe i).1)
  have h15 : s₃ (.work 15) = [] := installStacks_outside _ _ (fun i => (safe i).2)
  let s₄ := Function.update s₃ (.reg dst) (wordBits (op.eval a b))
  have h4 : (loadOperand (p routine.out) (.reg dst)).Runs (8*w+3) s₃ s₄ := by
    have hr := loadOperand_runs (src := p routine.out) (dst := .reg dst) (by simp [p, kernelPort])
      (safe _) (reg_safe _) s₃ h14 h15
    rw [hread, hdst, length_wordBits, length_wordBits] at hr
    convert hr using 1
    omega
  have hspace (j : Port r k) (hj : j ∈ workPorts r k) : (s₄ j).length ≤ w := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    change ((Function.update s₃ (.reg dst) _) (.work i)).length ≤ w
    rw [Function.update_of_ne (by simp)]
    by_cases hm : ∃ u, p u = .work i
    · obtain ⟨u, he⟩ := hm
      rw [← he, show s₃ (p u) = final u from installStacks_at hi ..]
      exact hbound u
    · rw [show s₃ (.work i) = s (.work i) from installStacks_outside _ _ (not_exists.mp hm)]
      exact Nat.zero_le _
  obtain ⟨m, hm, h5⟩ := clearList_runs (workPorts r k) s₄ w hspace
  have htarget : cleared (workPorts r k) s₄ =
      bank pub persistent (Function.update reg dst (op.eval a b)) log :=
    (clear_result routine final s (fun _ => rfl) dst _).trans (bank_updateReg ..)
  rw [htarget] at h5
  have result := (((h1.followedBy h2).followedBy h3).followedBy h4).followedBy h5
  refine ⟨_, ?_, result⟩
  simp only [workPorts, List.length_ofFn] at hm
  ring_nf at hn ⊢
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

variable {r k w : ℕ}

theorem subtract_runs (dst a b : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (subtract dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w ((rs a).val-(rs b).val))) log) := by
  let s := ISA.bank pub persist rs log
  have cmp := ISA.compareRegs_run .lt a b pub persist rs log
  let branch := Routine.popCase (ISA.Port.work 0) (Routine.halt false)
    (ISA.binary (k := k) .sub dst a b).body (ISA.loadLiteral 0 dst).body
  have back (bit : Bool) : Function.update (Function.update s (.work 0) [bit]) (.work 0) [] = s := by
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  by_cases h : (rs a).val < (rs b).val
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = true := decide_eq_true h
    rw [hb] at cmp
    have val : (rs a).val - (rs b).val = 0 := Nat.sub_eq_zero_of_le h.le
    rw [val]
    have put := ISA.loadLiteral_run 0 dst pub persist rs log
    have select : branch.Runs ((8*w+3)+1) (Function.update s (.work 0) [true]) _ :=
      Routine.runs_popCase_true _ _ _ _ (Function.update_self ..) (by rw [back]; exact put)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith only [Nat.zero_le w, Nat.zero_le (w*w)]
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = false := decide_eq_false h
    rw [hb] at cmp
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .sub dst a b pub persist rs log
    have he : BinaryOp.sub.eval (rs a) (rs b) = packed w ((rs a).val-(rs b).val) := by
      apply Fin.ext
      change ((2^w - (rs b).val + (rs a).val) % 2^w) = _
      have hlt := (rs b).isLt
      have hadd : 2^w - (rs b).val + (rs a).val = ((rs a).val-(rs b).val)+2^w := by omega
      rw [hadd, Nat.add_mod_right]
      rfl
    rw [he] at hr
    have select : branch.Runs (u+1) (Function.update s (.work 0) [false]) _ :=
      Routine.runs_popCase_false _ _ _ _ (Function.update_self ..) (by rw [back]; exact hr)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith only [hu, Nat.zero_le w, Nat.zero_le (w*w)]

theorem Arithmetic.runs (op : Arithmetic) (dst a b : Fin r) (pub : Fin k → Word w)
    (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w (op.eval (rs a).val (rs b).val))) log) := by
  cases op with
  | add =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .add dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩
  | sub => exact subtract_runs ..
  | mul =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .mul dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStageModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem budget_le (h d w : ℕ) : budget h d w ≤ 16384*(2^h+1)^2*(h+d+w+1) := by
  let n := 2^h
  let m := h+d+w+1
  have hnm : n*(w+1) ≤ (n+1)^2*m := by
    gcongr
    · calc
        n ≤ (n+1)*1 := by simp
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = _ := (pow_two _).symm
    · dsimp [m]; omega
  have hbase : m ≤ (n+1)^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hn : n ≤ n*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hw : n*w ≤ n*(w+1) := Nat.mul_le_mul_left _ (by omega)
  change 6*h+8 + (n*(40*w+17)+4) + 8192*(n+1)^2*m + 3*(n*(5*w)) + 2 ≤ 16384*(n+1)^2*m
  rw [Nat.mul_add, show n*(40*w) = 40*(n*w) by ring, show n*(5*w) = 5*(n*w) by ring,
    Nat.mul_assoc 8192, Nat.mul_assoc 16384, Nat.mul_comm n 17]
  dsimp only [m] at hbase ⊢
  dsimp only [m] at hnm
  omega

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM Filter

/-- The sorting part of the physical stack computation fits a fixed power
when the address and word lengths fit in `n` and the block has at most
eight records per input bit. -/
theorem ticks_le {n h d w : ℕ} (hn : 4000010 ≤ n) (hb : 2^h ≤ 8*n)
    (ha : h+d ≤ n) (hw : w ≤ n) : ticks h d w ≤ n^6 := by
  have h₁ : (2^h+1)^2 ≤ (9*n)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : h+d+w+1 ≤ 3*n := by omega
  have hl := (SortOneStage.budget_le h d w).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 h₁) h₂)
  have hp : SortOneStage.budget h d w + 6 ≤ 4000000*n^3 := by
    rw [show 16384*(9*n)^2*(3*n)=3981312*n^3 by ring] at hl
    have hpos : 0 < n^3 := pow_pos (by omega) _
    omega
  calc
    ticks h d w ≤ n*((4000000*n^3)*n+5)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul hp ha) _)) _
    _ = 4000000*n^5 + 5*n + 1 := by ring
    _ ≤ 4000010*n^5 := by
      have hsmall : n ≤ n^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1 ≤ 5)
      omega
    _ ≤ n^6 := by rw [show n^6=n*n^5 by ring]; exact Nat.mul_le_mul_right _ hn

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Both remaining budgets suffice on the execution branch. -/
theorem decision_execute_iff (remaining global burst : ℕ) :
    decision remaining global burst = .execute ↔ 1+burst ≤ remaining ∧ 1+burst ≤ global := by
  unfold decision
  split_ifs <;> simp_all <;> omega

open RAMTape.PublicExprMachine

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord RAMTape.PublicExprMachine

private theorem startupPorts_injective : Function.Injective startupPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

/-- An over-budget predecessor is rejected with all its register words intact. Otherwise
the genuine word subtractor replaces the cap with `limit-elapsed`, preserving the incoming
clock and the new full local block. -/
theorem startup_run {w : ℕ} (H limit elapsed q persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 8*w+2 + 150*(w+1)^2, StackRuns startupCode T (.scan (.left true))
      (ISA.bank Fin.elim0 persist (startupRegisters H limit elapsed q) log)
      (.done (decide (elapsed ≤ limit)))
      (ISA.bank Fin.elim0 persist (if elapsed ≤ limit
        then chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q
        else startupRegisters H limit elapsed q) log) := by
  let reg := startupRegisters H limit elapsed q
  let s := ISA.bank Fin.elim0 persist reg log
  have scan := SuccessorCap.run_lift startupPorts startupPorts_injective startupDispatch
    (target := startupCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    s (by change (wordBits elapsed).length = (wordBits limit).length; simp) rfl rfl
  change StackRuns startupCode (8 * (wordBits elapsed).length + 2) (.scan (.left true)) s
    (startupDispatch (.done (decide (value (wordBits elapsed) ≤ value (wordBits limit))))) s at scan
  simp only [length_wordBits, value_wordBits] at scan
  by_cases hv : elapsed ≤ limit
  · obtain ⟨t, ht, r⟩ := Arithmetic.runs Arithmetic.sub (1 : Fin 6) 1 2 Fin.elim0 persist reg log
    let label (u : Option subtractElapsed.State) : StartupState := u.elim (.done true) StartupState.subtract
    have hc := r.lift id Function.injective_id label s (target := startupCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    have he : Function.update reg 1 (packed w (Arithmetic.sub.eval (reg 1).val (reg 2).val)) =
        chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q := by
      funext i; fin_cases i <;> rfl
    have hv' : elapsed.val ≤ limit.val := hv
    simp only [hv', decide_true, startupDispatch, ↓reduceIte] at scan
    exact ⟨8*w+2+t, Nat.add_le_add_left ht _, by
      simpa only [he, hv, decide_true, ↓reduceIte, label, Option.elim_none, Option.elim_some,
        s, reg] using scan.trans hc⟩
  · have hv' : ¬elapsed.val ≤ limit.val := hv
    exact ⟨8*w+2, Nat.le_add_right .., by simpa [startupDispatch, hv, hv', s, reg] using scan⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoff
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP BurstRAM Filter

variable {w k : ℕ}

/-- The rounded binary logarithm of `2nr` suffices for the actual cumulative tick bound. -/
theorem ticks_fit_word {ξ : ℝ} (hξ : 0 ≤ ξ) {n r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) :
    TeamScales.ticks ξ r n < 2 ^ TeamScales.logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have htime : (n : ℝ) ^ (1 - ξ / 2) ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
      _ = _ := Real.rpow_one _
  have hcap : TeamScales.ticks ξ r n ≤ r*n := by
    have h := (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (r : ℝ))
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)))).trans
      (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ (r : ℝ)))
    exact_mod_cast h
  have hw : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]; push_cast; rfl
  rw [hw]
  apply hcap.trans_lt (lt_of_lt_of_le _ (Nat.le_pow_clog (by decide) (2*n*r)))
  have hnpos : 0 < n*r := Nat.mul_pos (by omega) hr
  rw [Nat.mul_comm r n, Nat.mul_assoc]
  omega

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader

private theorem cut_runs (pref rest data routing : List Bool) (z : ℕ) :
    let raw := data ++ routing ++ List.replicate z false
    cutData.Runs (5*data.length+5*routing.length+2*z+5)
      (prepared raw pref rest data.length routing.length) (loaded pref rest data routing) := by
  intro raw
  let s := prepared raw pref rest data.length routing.length
  let a := fieldResult (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
  let b := fieldResult a .incident routing (List.replicate z false)
  have first := readField_runs (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
    (by simp [s, prepared, raw, List.append_assoc]) rfl rfl
  have second := readField_runs a .incident routing (List.replicate z false) rfl rfl rfl
  have last := padding_runs b z rfl
  let src := ((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy (FiniteRoutine.ofRoutine InputReader.padding)
  have run : src.Runs ((5*data.length+2)+(5*routing.length+2)+(2*z+1))
      (s ∘ Port.cut) (Function.update b .input []) :=
    (FiniteRoutine.Runs.followedBy (a := FiniteRoutine.ofRoutine (InputReader.readField .header))
      (b := FiniteRoutine.ofRoutine (InputReader.readField .incident)) first second).followedBy last
  change (src.onPorts Port.cut).Runs _ _ _
  rw [show 5*data.length+5*routing.length+2*z+5 = (5*data.length+2)+(5*routing.length+2)+(2*z+1) by omega]
  apply src.runs_onPorts_framed (by decide : Function.Injective Port.cut) run
  · exact fun _ => rfl
  · intro k
    cases k <;> simp [b, a, s, fieldResult, Field.output, Field.counter, prepared, loaded]
  · intro k hk
    rcases k with p | p | _ | _ | _
    · exact (hk p rfl).elim
    · cases p <;> rfl
    all_goals rfl

/-- On every data and routing assignment with pinned field lengths, the fixed machine
extracts exactly the four-field layout, checks the canonical trailing zeros, and returns
in time linear in the whole input and in the public width parameters. -/
theorem runs (table mem inc literalRest pins routing : List Bool)
    (exterior : List (List Bool)) (z : ℕ) :
    let pref := UniversalMachine.unary table.length ++ table
    let literal := pref ++ parameters mem inc ++ literalRest
    let data := inputData literal exterior pins
    let raw := data ++ routing ++ List.replicate z false
    let rest := literalRest ++ exterior.flatten ++ pins ++ routing ++ List.replicate z false
    TapeWord.value mem = data.length → TapeWord.value inc = routing.length →
      ∃ t ≤ 5*raw.length + 10*table.length + 12*(data.length+routing.length) +
        9*(mem.length+inc.length) + 2*z + 19,
      program.Runs t (initial raw) (loaded pref rest data routing) := by
  intro pref literal data raw rest hm hi
  obtain ⟨t, ht, run⟩ := header_runs table mem inc rest
  change t ≤ 5*(pref ++ parameters mem inc ++ rest).length + 10*table.length +
    7*(TapeWord.value mem + TapeWord.value inc) + 9*(mem.length+inc.length) + 14 at ht
  have hr : pref ++ parameters mem inc ++ rest = raw := by
    simp [raw, data, inputData, literal, rest, List.append_assoc]
  rw [hr, hm, hi] at ht run
  have cut := cut_runs pref rest data routing z
  exact ⟨_, by omega, run.followedBy cut⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

private theorem popReady {b : Bool} (ready : Ready hw H a (b :: bs) rs s) :
    Ready hw H a bs rs (Function.update s .bits bs) := by
  exact ⟨Function.update_self .., by simpa using ready.cursor, ready.buffer, ready.fields⟩

private theorem step_runs (ready : Ready hw H a bs rs s) (b : Bool)
    (ha : a < 2^w) (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 138*w+59 ∧ (step b).Runs t s out ∧
      Ready hw H (a+1) bs (rs ++ [half w a b false,half w a b true]) out := by
  obtain ⟨t₁,mid,h₁,r₁,m,_⟩ := emitHalf_runs ready ha (by omega) false b
  obtain ⟨t₂,next,h₂,r₂,n,hn⟩ := emitHalf_runs m ha (by simp; omega) true b
  have r₃ := load_runs .advance .increment next (word w a) hn n.buffer.scratch n.buffer.output
  rw [Move.dst, n.cursor, length_wordBits, Op.eval, show (word w a).val = a from Nat.mod_eq_of_lt ha] at r₃
  let out := Function.update next .cursor (BurstRAM.wordBits (word w (a+1)))
  have same : (rs ++ [half w a b false]) ++ [half w a b true] =
      rs ++ [half w a b false,half w a b true] := by simp
  rw [same] at n
  exact ⟨_,out,by omega,(r₁.followedBy r₂).followedBy r₃,
    ⟨by simpa [out] using n.bits, Function.update_self .., n.buffer, n.fields⟩⟩

/-- Starting with an arbitrary admitted prefix, the single table appends the two canonical
initialization halves for each input bit and returns its exact stopping cost. -/
theorem runs (ready : Ready hw H a bs rs s)
    (fits : 2*(a+bs.length) ≤ 2^w) (free : rs.length+2*bs.length ≤ 4*H) :
    ∃ t out, t ≤ budget w bs.length ∧ program.Runs t s out ∧
      Ready hw H (a+bs.length) [] (rs ++ records w a bs) out := by
  induction bs generalizing a rs s with
  | nil =>
    exact ⟨1,s,by simp [budget],Routine.Runs.popLoop_empty Port.bits (fun _ => true)
      (step false).body (step true).body ready.bits, by simpa [records] using ready⟩
  | cons b bs ih =>
    simp only [List.length_cons] at fits free
    obtain ⟨n,mid,hn,hr,hm⟩ := step_runs (popReady ready) b (by omega) (by omega)
    obtain ⟨m,out,ht,htail,hout⟩ := ih hm (by omega) (by simp; omega)
    refine ⟨1+n+m,out,?_,?_,?_⟩
    · unfold budget at ht ⊢
      rw [List.length_cons, Nat.succ_mul bs.length (138*w+60)]; omega
    · exact Routine.Runs.popLoop_continue Port.bits (fun _ => true) (step false).body (step true).body
        ready.bits rfl (by cases b <;> exact hr) htail
    · simpa only [records, List.length_cons, List.append_assoc, List.cons_append, List.nil_append,
        show a+1+bs.length = a+(bs.length+1) by omega] using hout

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

/-- The complete length-`n` tape, with a literal of length `t₀`, free residual literal
bits, exterior and pin data, routing input and canonical trailing zeros. -/
theorem run_layout (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    raw.length = n ∧ literal.length = t₀ ∧ ∃ t ≤ 46*n+19,
      program.Runs t (initial raw)
        (loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ padding) data routing) := by
  intro m publicBits literal data pad raw
  have hl : literal.length = t₀ := by simpa [literal, publicBits, length_parameters, Nat.add_assoc] using hf
  have hd : data.length = m := by simp [data, inputData, hl, m, Nat.add_assoc]
  have hr : raw.length = n := by simp only [raw, List.length_append, hd, pad, List.length_replicate]; omega
  have hm : TapeWord.value (digits n m) = data.length := (digits_value (by dsimp [m]; omega)).trans hd.symm
  have hi := digits_value (show routing.length ≤ n by omega)
  obtain ⟨t, ht, htape⟩ := runs (UniversalMachine.tableBits p) (digits n m) (digits n routing.length)
    free pins routing exterior (n-(m+routing.length)) hm hi
  have htab : (UniversalMachine.tableBits p).length ≤ n := by
    have hh : (UniversalMachine.tableBits p).length ≤ (UniversalMachine.programPrefix p).length := by
      simp [UniversalMachine.programPrefix]
    omega
  have hbits : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  change t ≤ 5*raw.length + 10*(UniversalMachine.tableBits p).length + 12*(data.length+routing.length) +
    9*((digits n m).length+(digits n routing.length).length) + 2*(n-(m+routing.length)) + 19 at ht
  simp only [digits, length_wordBits, hr, hd] at ht
  exact ⟨hr, hl, t, by dsimp [m] at *; omega, htape⟩

private theorem emitPort_inj : Function.Injective emitPort := by
  intro i j h
  cases i <;> cases j <;> simp_all [emitPort]

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

private theorem slotCopies_runs (k H : ℕ) (s : Stacks Port) (hs : s scratch = [])
    (hH : (s .bucket).length = H) :
    (slotCopies k).Runs (k*(5*H+2)+1) s
      (Function.update s remaining (List.replicate (k*H) true ++ s remaining)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let mid := Function.update s remaining (List.replicate H true ++ s remaining)
    have h₁ : addSlots.Runs (5*H+2) s mid := by
      simpa [addSlots, mid, List.map_const', hH] using
        WordCopy.mapWord_run scratch remaining (fun _ => true) (by decide : Port.bucket ≠ scratch)
          (by decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs) (by simpa [mid] using hH)
    have run := h₁.followedBy h₂
    rw [show (k+1)*(5*H+2)+1 = (5*H+2)+(k*(5*H+2)+1) by ring, Nat.succ_mul k H, List.replicate_add]
    simpa only [slotCopies, mid, Function.update_self, Function.update_idem, List.append_assoc] using run

/-- Exact deterministic execution from the parsed layout and header. The table derives the
word width from the address and the free-slot marks from the bucket tally. -/
theorem setup_runs (w H a : ℕ) (bs : List Bool) :
    setup.Runs (10*w+20*H+13) (input w H a bs) (prepared w H a bs) := by
  let s := input w H a bs
  let x := Function.update s (.emit .cursor) (wordBits (word w a))
  let y := Function.update x zeros (List.replicate w false)
  have hx : copyCursor.Runs (5*w+2) s x := by
    simpa [copyCursor, s, x, input] using SuccessorFields.prependCopy_runs Port.start (.emit .cursor)
      scratch (by decide) (by decide) (by decide) s rfl
  have hy : zeroWord.Runs (5*w+2) x y := by
    simpa [zeroWord, x, y, s, input] using WordCopy.zero_template scratch zeros
      (by decide : Port.start ≠ scratch) (by decide) (by decide) x rfl rfl
  have hz := slotCopies_runs 4 H y rfl (by simp [y,x,s,input])
  have hout : Function.update y remaining (List.replicate (4*H) true ++ y remaining) =
      prepared w H a bs := by
    funext p; cases p with
    | start => rfl
    | bucket => rfl
    | emit q =>
      cases q with
      | bits => rfl
      | cursor => rfl
      | buffer r => cases r <;> simp [prepared,y,x,s,input]
  rw [hout] at hz
  simpa only [setup, show 5*w+2+(5*w+2)+(4*(5*H+2)+1) = 10*w+20*H+13 by omega] using
    (hx.followedBy hy).followedBy hz

/-- The prepared bank meets every entry condition of the physical initialization emitter. -/
theorem ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool) :
    Ready hw H a bs [] (prepared w H a bs ∘ Port.emit) :=
  ⟨rfl, rfl, ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Nat.zero_le _⟩

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

private theorem setup_injective : Function.Injective setupPort := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | cases i <;> cases j <;> simp_all [setupPort] | cases i <;> simp_all [setupPort] |
      cases j <;> simp_all [setupPort] | simp_all [setupPort]

private theorem tagged_runs (dst : Port) (hd : dst ≠ peekPort) (s : Stacks Port) (bs tail : List Bool)
    (hin : s peekPort = Evaluator.InputBank.fieldBits bs ++ tail) (hs : s dst = []) :
    (tagged dst).Runs (3*bs.length+1) s (Function.update (Function.update s peekPort tail) dst bs) := by
  have inj : Function.Injective (taggedPorts dst) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed inj
    (Evaluator.InputBank.readField_runs () bs tail (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame, hd.symm]
  · intro p hp
    have h₁ : p ≠ peekPort := fun e => hp none e.symm
    have h₂ : p ≠ dst := fun e => hp (some ()) e.symm
    simp [h₁, h₂]

private theorem readSetup_runs (w n a H : ℕ) (hH : H ≤ n)
    (tail : List Bool) (s : Stacks Port) (hin : s peekPort = setupBits w n a H ++ tail)
    (hs : s (.inr .start) = []) (hb : s (.inl .bits) = []) (hh : s (.inl .high) = [])
    (ht : s (.inl .scratch) = []) (hc : s (.inr .bucket) = []) :
    let u := Function.update (Function.update (Function.update s peekPort tail)
      (.inr .start) (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
    ∃ t ≤ 3*w + 9*Nat.clog 2 (n+1) + 7*H+4, readSetup.Runs t s u := by
  intro u
  let addr := BurstRAM.wordBits (TeamTapeInputEmit.word w a)
  let bs := TeamTapeInput.digits n H
  let m := Function.update (Function.update s peekPort (Evaluator.InputBank.fieldBits bs ++ tail)) (.inr .start) addr
  let z := Function.update (Function.update m peekPort tail) (.inl .bits) bs
  have first := tagged_runs (.inr .start) (by decide) s addr (Evaluator.InputBank.fieldBits bs ++ tail)
    (by simpa [setupBits, addr, bs, List.append_assoc] using hin) hs
  have second := tagged_runs (.inl .bits) (by decide) m bs tail rfl (by simpa [m] using hb)
  obtain ⟨t, htime, dec⟩ := AffinePin.Index.decode_runs bs
  have hv : TapeWord.value bs = H := TeamTapeInput.digits_value hH
  rw [hv] at dec htime
  have run : (AffinePin.Index.decode.onPorts decodePorts).Runs t z u := by
    apply AffinePin.Index.decode.runs_onPorts_framed (by decide : Function.Injective decodePorts) dec
    · intro i; cases i <;> simp [z, m, decodePorts, AffinePin.Index.bank, hh, hc, ht]
    · intro i; cases i <;> simp [u, decodePorts, AffinePin.Index.bank, hb, hh, ht]
    · intro k hk
      have kb : k ≠ .inl .bits := fun e => hk .bits e.symm
      have kc : k ≠ .inr .bucket := fun e => hk .index e.symm
      by_cases kp : k = peekPort <;> by_cases ka : k = .inr .start <;>
        simp_all [z, m, u, addr]
  refine ⟨_, ?_, (first.followedBy second).followedBy run⟩
  simp only [addr, bs, TeamTapeInput.digits, length_wordBits] at htime ⊢
  omega

/-- Exact physical startup from the raw tape, with no preloaded cursor, buffer or width.
The caller can now append its ordinary/burst probe records and subsequently close and sort
the same buffer. The retained routing bits are independently available to that caller. -/
theorem runs {w : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ a H : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool)) (hH : H ≤ n)
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2 +
      (setupBits w n a H ++ free).length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let pub := TeamTapeInput.parameters (TeamTapeInput.digits n m) (TeamTapeInput.digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ pub ++ (setupBits w n a H ++ free)
    let data := TeamTapeInput.inputData literal exterior pins
    let pad := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ pad
    2*(a+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
    ∃ t out, t ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
        (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
      program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready hw H (a+data.length) [] (TeamTapeInputEmit.records w a data)
        (out ∘ setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out incidentPort = routing ∧
      out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) ∧
      out peekPort = free ++ exterior.flatten ++ pins ++ routing ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate H true := by
  intro m pub lit data pad raw fits cap
  let tail := free ++ exterior.flatten ++ pins ++ routing ++ pad
  let parsed := TeamTapeInput.loaded (UniversalMachine.programPrefix p) (setupBits w n a H ++ tail) data routing
  let s : Stacks Port := Sum.elim parsed (fun _ => [])
  obtain ⟨_, _, t, htime, run⟩ := TeamTapeInput.run_layout p n t₀ (setupBits w n a H ++ free)
    pins routing exterior hf hsize
  have parse : (TeamTapeInput.program.onPorts Sum.inl).Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s := by
    apply TeamTapeInput.program.runs_onPorts_framed Sum.inl_injective run
    · exact fun _ => rfl
    · intro k; cases k <;> first | rfl | (rename_i p'; cases p' <;> simp [s, parsed, TeamTapeInput.loaded, tail, data, lit, pub, m, pad, List.append_assoc])
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  obtain ⟨t', ht', read⟩ := readSetup_runs w n a H hH tail s rfl rfl rfl rfl rfl rfl
  let u := Function.update (Function.update (Function.update s peekPort tail) (.inr .start)
    (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
  have su : u ∘ setupPort = TeamTapeInputEmit.Setup.input w H a data := by
    funext i
    rcases i with _ | _ | k <;> first | rfl | (cases k <;> rfl)
  let v := installStacks setupPort u (TeamTapeInputEmit.Setup.prepared w H a data)
  have setup := TeamTapeInputEmit.Setup.setup.runs_onPorts setup_injective u (TeamTapeInputEmit.Setup.setup_runs w H a data)
  rw [← su, installStacks_eq setup_injective u (u ∘ setupPort) (fun _ => rfl)] at setup
  let small := setupPort ∘ TeamTapeInputEmit.Setup.Port.emit
  have sv : v ∘ small = TeamTapeInputEmit.Setup.prepared w H a data ∘ TeamTapeInputEmit.Setup.Port.emit :=
    funext fun i => installStacks_at setup_injective u _ _
  have ready : TeamTapeInputEmit.Ready hw H a data [] (v ∘ small) := sv.symm ▸ TeamTapeInputEmit.Setup.ready hw H a data
  obtain ⟨k, smallOut, hk, hr, hfinal⟩ := TeamTapeInputEmit.runs ready fits (by simpa using cap)
  let out := installStacks small v smallOut
  have inj : Function.Injective small := setup_injective.comp (fun _ _ => TeamTapeInputEmit.Setup.Port.emit.inj)
  have emit := TeamTapeInputEmit.program.runs_onPorts inj v hr
  rw [installStacks_eq inj v (v ∘ small) (fun _ => rfl)] at emit
  have he : out ∘ small = smallOut := funext fun i => installStacks_at inj v smallOut i
  have outside : ∀ i, setupPort i ≠ incidentPort := by
    rintro (_ | _ | k)
    · simp [setupPort]
    · simp [setupPort]
    · cases k <;> simp [setupPort, incidentPort, dataPort]
  have hx : out incidentPort = routing := (installStacks_outside v smallOut (fun i => outside (.emit i))).trans
    (installStacks_outside u _ outside)
  have preserved (i : TeamTapeInput.Port) (hi : i ≠ .cut .header) : out (.inl i) = u (.inl i) := by
    have h : ∀ j, setupPort j ≠ .inl i := by
      rintro (_ | _ | j)
      · simp [setupPort]
      · simp [setupPort]
      · cases j <;> simp [setupPort, dataPort, hi.symm]
    exact (installStacks_outside v smallOut (fun j => h (.emit j))).trans (installStacks_outside u _ h)
  have hs : out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .start)
  have hb : out (.inr .bucket) = List.replicate H true :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .bucket)
  exact ⟨_, out, Nat.add_le_add (Nat.add_le_add htime ht') (Nat.add_le_add_left hk _),
    (parse.followedBy read).followedBy (setup.followedBy emit), by change TeamTapeInputEmit.Ready _ _ _ _ _ (out ∘ small); rw [he]; simpa only [List.nil_append] using hfinal, hx, hs,
    preserved (.peek .input) (by decide), preserved .bits (by decide),
    preserved .high (by decide), preserved .scratch (by decide), hb⟩

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

variable (G : Wiring R r t d link inner n Edge)

/-- Reading the actual physical slots only uses the selected team's interior assignment.
Both endpoints of an exterior bit read the same global exterior variable. -/
theorem Wiring.read_bits (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (fun i => (G.slot (u,j) i).read pin (assignments ext int)) =
      G.input pin ext (int u) u j := by
  have hp (i : Fin (G.program.length+t)) : (pinSlot (Edge := Edge) (link := link) d u j i).read pin
      (assignments ext int) = pinBit pin u j i := by
    by_cases hu : u = 0
    · simp only [pinSlot,pinBit,hu,ite_true]; split <;> rfl
    · simp only [pinSlot,pinBit,hu,ite_false]; rfl
  have hi (i : Fin inner) : ((G.interior j i).elim (.literal false) (fun e => .link (.inl (u,e))) :
      InputSlot (Fin d) (Wire R r link Edge)).read pin (assignments ext int) =
      (G.interior j i).elim false (int u) := by cases G.interior j i <;> rfl
  have he (i : Fin (R*link)) : (exteriorSlot (Edge := Edge) (d := d) u j i).read pin (assignments ext int) =
      exteriorBit ext u j i := rfl
  have hl (b : Bool) : (InputSlot.literal b).read pin (assignments ext int) = b := rfl
  change List.ofFn (InputSlot.read pin (assignments ext int) ∘ G.slot (u,j)) = _
  rw [← List.map_ofFn, Wiring.slot, ofFn_slots, Layout.tail]
  simp only [List.map_append, List.map_ofFn, List.map_replicate, List.map_map,
    Function.comp_def, he, hp, hi, hl, Wiring.input, List.append_assoc]
  rw [show (fun b : Bool => b) = id from rfl, List.map_id]

variable [Fintype Edge]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

/-- The sum of the accepting dictionary entries is the native stack field value. -/
theorem paths_eq_sum [Field F] (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q) (s : Stacks K) :
    FieldStack.paths C w t q s = ∑ p ∈ leaves C w t q s, p.2 := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths, leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h => simp only [FieldStack.paths, leaves, op, ih, Finset.sum_disjUnion, Finset.sum_map]; rfl
    | halt b => cases b <;> simp [FieldStack.paths, leaves, op]
    | _ => simp [FieldStack.paths, leaves, op, ih]

end FieldReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockPC
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClockPC

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {w p k : ℕ}

private theorem extend_clip (p n : ℕ) (b : Bool) :
    extend b (clip p n) = clip p (2 * n + b.toNat) := by
  by_cases h : n < p
  · simp [clip, h, extend]
  · have h' : ¬ 2 * n + b.toNat < p := by omega
    simp [clip, h, h', extend]

theorem lookup_reject_iff (p n : ℕ) : lookup p n = .reject ↔ p ≤ n := by
  by_cases h : n < p
  · simp [lookup, clip, outcome, h, Nat.not_le.mpr h]
  · simp [lookup, clip, outcome, h, Nat.not_lt.mp h]

private theorem update_stacks (tag pc tmp bits : List Bool) (port : Port) :
    Function.update (pcBank tag pc tmp) port bits = match port with
      | .tag => pcBank bits pc tmp
      | .pc => pcBank tag bits tmp
      | .tmp => pcBank tag pc bits := by
  funext j
  cases port <;> cases j <;> rfl

private theorem reverse_run (p : ℕ) (tag pc tmp : List Bool) :
    StackRuns (code p) (2 * pc.length + 1) .reverse (pcBank tag pc tmp)
      (.read (clip p 0)) (pcBank tag [] (pc.reverse ++ tmp)) := by
  induction pc generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact ih (b :: tmp)

private theorem fold_digits (xs : List Bool) :
    xs.reverse.foldl digit 0 = TapeWord.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [List.reverse_cons, List.foldl_append, ih, digit, TapeWord.value, Nat.add_comm]

private theorem restore_run (p : ℕ) (tag pc tmp : List Bool) (acc : ℕ) :
    StackRuns (code p) (2 * tmp.length + 1) (.read (clip p acc)) (pcBank tag pc tmp)
      (.done (lookup p (tmp.foldl digit acc))) (pcBank tag (tmp.reverse ++ pc) []) := by
  induction tmp generalizing pc acc with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.foldl_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
    rw [extend_clip]
    exact ih (b :: pc) (digit acc b)

private theorem status_run (p : ℕ) (b : Bool) (tag pc tmp : List Bool) :
    StackRuns (code p) 2 .status (pcBank (b :: tag) pc tmp)
      (if b then .done .accepted else .reverse) (pcBank (b :: tag) pc tmp) := by
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [pcBank, List.head?_nil, List.head?_cons, List.tail_cons, List.tail_nil, update_stacks, Option.elim_none, Option.elim_some])
  exact .nil ..

private theorem stack_eta (s : Stacks Port) : pcBank (s .tag) (s .pc) (s .tmp) = s := by
  funext i
  cases i <;> rfl

/-- On a live tag, decode any PC bit list and restore all three stacks exactly.
The same running time covers out-of-range PC values and an empty program. -/
theorem live_run (p : ℕ) (s : Stacks Port) (tail : List Bool)
    (tag : s .tag = false :: tail) (scratch : s .tmp = []) :
    StackRuns (code p) (4 * (s .pc).length + 4) .status s
      (.done (lookup p (TapeWord.value (s .pc)))) s := by
  have start := status_run p false tail (s .pc) []
  have scan := reverse_run p (false :: tail) (s .pc) []
  have restore := restore_run p (false :: tail) [] (s .pc).reverse 0
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, fold_digits] at restore
  rw [List.append_nil] at scan
  have he : pcBank (false :: tail) (s .pc) [] = s := by rw [← tag, ← scratch, stack_eta]
  rw [he] at start scan restore
  rw [show 4 * (s .pc).length + 4 =
    (2 + (2 * (s .pc).length + 1)) + (2 * (s .pc).length + 1) by omega]
  exact (start.trans scan).trans restore

/-- Halt propagation preserves the decoded frame without looking up an instruction. -/
theorem halted_run (p : ℕ) (s : Stacks Port) (tail : List Bool) (tag : s .tag = true :: tail) :
    StackRuns (code p) 2 .status s (.done .accepted) s := by
  simpa only [← tag, stack_eta, ite_true] using status_run p true tail (s .pc) (s .tmp)

theorem framePorts_injective : Function.Injective (@framePorts k) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

end TeamLocalClockPC

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q F : Type*} [Fintype Q] [Field F] [Fintype F]

private theorem physical_step (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    {t B ticks : ℕ} {q s r s'} (step : StackStep code q s r s') (size : (packed s).length+t+1 ≤ B)
    (clock : (t+1)*(6*B+4)+Fintype.card F ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4)+Fintype.card F ≤ left →
      physical code w start left r s' = paths code w t r s') :
    physical code w start ticks q s = paths code w t r s' := by
  obtain ⟨d, hd, run⟩ := step_run code step
  have grow := step_size code step
  have bound : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at clock
  have he : ticks - d + d = ticks := by omega
  have hr := FieldTape.runs_value run (.ready start) (phaseWeight w) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- Under the physical clock including the field-code trailer, every accepting stack
path has its prescribed field weight in the literal program. -/
theorem physical_eq (code : StackCode (Fin k) Q) (w : Q → F) (start : Q)
    (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (size : (packed s).length+t ≤ B)
    (clock : t*(6*B+4)+Fintype.card F ≤ ticks) :
    FieldTape.value (.ready start) (rows code) (phaseWeight w) ticks (.ready q)
      (tapeList (packed s)) (tapeList []) = paths code w t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.push h) (by omega) clock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.pop h) (by omega) clock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [paths, h]
      exact physical_step code w start (.goto h) (by omega) clock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, update_stay, paths]
      exact congrArg₂ (· + ·) (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at clock
      obtain ⟨ticks,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      rw [FieldTape.value_step _ _ _ _ _ _ _ (by omega)]
      simp only [rows, h, FieldTape.after, phaseWeight, paths]

/-- The one-hot output is evaluated on a machine that includes its own transition table
in the word it reads. -/
theorem prefix_value (code : StackCode (Fin (k+1)) Q) (w : Q → F) (start : Q)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine code w start) ++ payload
    StopsWithin code T start (inputStacks raw) →
    T * (6*(raw.length+(k+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (inputStacks raw) := by
  intro raw stops clock
  rw [FieldTape.initial_value]
  have ht : tapeList (packed (inputStacks (k := k) raw)) = Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1) := by
    rw [packed_input]
    exact congrArg (fun r => Turing.Tape.mk' (Turing.ListBlank.mk []) r)
      (show Turing.ListBlank.mk (raw.map bit ++ List.replicate (k+1) 0) = Turing.ListBlank.mk (raw.map bit) from
        Quotient.sound (Or.inr ⟨k+1,rfl⟩))
  change FieldTape.value (.ready start) (rows code) (phaseWeight w) (raw.length^100) (.ready start)
    (Turing.Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (tapeList []) = _
  rw [← ht]
  exact physical_eq code w start T start (inputStacks raw) (raw.length+(k+1)+T)
    (raw.length^100) stops (by simp [packed_input]) clock

variable {K S : Type} [Fintype K] [DecidableEq K] [Fintype S]

/-- The named-port validator embeds into the elementary tape interpreter with the same
input word, path weights and accepting multiplicities. -/
theorem prefix_named (input : K) (code : StackCode K S) (w : S → F) (start : S)
    (payload : Word) (T : ℕ) :
    let raw := programPrefix (machine (labeledCode input code) w start) ++ payload
    StopsWithin code T start (labeledInput input raw) →
    T*(6*(raw.length+(Fintype.card K+1)+T)+4)+Fintype.card F ≤ raw.length^100 →
      FPath.U F raw.get = paths code w T start (labeledInput input raw) := by
  intro raw stops clock
  have h := (stopsWithin_lift (target := labeledCode input code) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) T start _).2 stops
  have hp := paths_lift (target := labeledCode input code) (w := w) (w' := w) (labeledPort input)
    (labeledPort_injective input) id (inputStacks raw) (fun _ => rfl) (fun _ => rfl) T start (labeledInput input raw)
  rw [installedInput] at h hp
  exact (prefix_value (labeledCode input code) w start payload T h clock).trans hp

/-- All sufficiently long physical inputs carrying this one prefix return the field-valued
source path sum with exactly the advertised source clock. The threshold is independent of
the number of processors, links and all payload values. -/
theorem eventually_prefix_value (input : K) (u : ℕ) (hu : 1 ≤ u) (hexp : 2*(u+2)+1 ≤ 100)
    (src : StackCode K S) (w : S → F) (start : S) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word,
      let raw := programPrefix (clockedMachine input u src w start) ++ payload
      raw.length = n → FPath.U F raw.get = paths src w (n^u) start (labeledInput input raw) := by
  let ports := Fintype.card (TeamClocked.Port K)+1
  filter_upwards [TeamClocked.eventually_tape_clock (ports+Fintype.card F) u hu hexp] with n hclock
  intro payload raw hlen
  let T := 2*raw.length^u+2+TeamClocked.prepSteps u raw.length
  have ⟨hs,_⟩ := TeamClocked.stack_run input u src (fun _ => false) start raw
  have hv := clock_value input u src w start raw
  have h := prefix_named (TeamClocked.Port.user input) (TeamClocked.code input u src start)
    (clockWeight input u w) (.inl (TeamClocked.startup input u).body.entry) payload T hs
  change T*(6*(raw.length+ports+T)+4)+Fintype.card F ≤ raw.length^100 → _ at h
  rw [← hlen] at hclock ⊢
  change T*(6*(raw.length+(ports+Fintype.card F)+T)+4) ≤ raw.length^100 at hclock
  have ht : 1 ≤ T := by dsimp [T]; omega
  have hcard := Nat.mul_le_mul_right (Fintype.card F) ht
  rw [one_mul] at hcard
  exact (h (le_trans (by nlinarith only [hcard]) hclock)).trans hv

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStartup
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

theorem cost_le (d N : ℕ) : cost d N ≤ 43*N+5*d+39 := by
  have hc := CeilLog.cost_le 1 N
  have hw : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
  unfold cost
  omega

set_option synthInstance.maxSize 1024

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Replace only the meter bank after a word-kernel operation. -/
theorem install_meter (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w)
    (max : Word w) (stamp : List Bool) :
    installStacks Port.meter (banks pub s reg max stamp) (ISA.bank Fin.elim0 0 reg' []) =
      banks pub s reg' max stamp := by
  funext u
  cases u with
  | meter v => exact installStacks_at (fun _ _ h => Port.meter.inj h) _ _ _
  | isa | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Install a meter operation without disturbing any saved probe or architectural operand. -/
theorem meter_runs {a : FiniteRoutine (ISA.Port 6 0)} {t : ℕ} (pub : Fin k → Word w)
    (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w) (max : Word w) (stamp : List Bool)
    (h : a.Runs t (ISA.bank Fin.elim0 0 reg []) (ISA.bank Fin.elim0 0 reg' [])) :
    (a.onPorts Port.meter).Runs t (banks pub s reg max stamp) (banks pub s reg' max stamp) := by
  simpa only [install_meter] using a.runs_onPorts (fun _ _ h => Port.meter.inj h) (banks pub s reg max stamp) h

end TeamLocalClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartupLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {p r k w : ℕ}

theorem codecPorts_injective : Function.Injective (@codecPorts r k) := by
  apply Function.LeftInverse.injective (g := sourcePort)
  intro a
  cases a with
  | field i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp only [codecPorts, fieldPort, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
          sourcePort]
  | _ => rfl

private theorem words_eq (f : Frame w r) :
    f.words = List.ofFn (Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ']
  cases f <;> simp [Frame.words, Frame.elapsed, registers, pcWord, List.concat_eq_append,
    List.ofFn_const]

private theorem field_word (f : Frame w r) (i : Fin (r + 2)) :
    Codec.fields f i =
      wordBits ((Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed) :
        Fin (r + 2) → Word w) i) := by
  unfold Codec.fields
  congr 1
  simp only [List.get_eq_getElem, Fin.val_cast, words_eq f, List.getElem_ofFn]

theorem decoded_codec (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Codec.Port r) :
    decoded pub f H g max suffix (codecPorts u) = Codec.bank f suffix u := by
  cases u with
  | field i =>
    change decoded pub f H g max suffix (fieldPort i) = Codec.fields f i
    rw [field_word]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp [fieldPort, decoded, ISA.bank, chargeRegisters]
  | _ => rfl

private theorem decoded_outside (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Port r k) (outside : ∀ v, codecPorts v ≠ u) :
    decoded pub f H g max suffix u = decoded pub (.accepted 0) H g max [] u := by
  cases u with
  | wire => exact (outside .wire rfl).elim
  | width => exact (outside .width rfl).elim
  | tmp => exact (outside .tmp rfl).elim
  | tag => exact (outside .tag rfl).elim
  | pc => exact (outside (.field 0) rfl).elim
  | clock u =>
    cases u with
    | isa u =>
      cases u with
      | reg i =>
        apply False.elim (outside (.field i.castSucc.succ) ?_)
        simp [codecPorts, fieldPort]
      | _ => rfl
    | meter u =>
      cases u with
      | reg i =>
        have h : i ≠ 2 := by
          rintro rfl
          apply outside (.field (Fin.last r).succ)
          simp [codecPorts, fieldPort]
        fin_cases i <;> first | rfl | contradiction
      | _ => rfl
    | _ => rfl

/-- Frame decoding installs real register and clock words into their final physical ports. -/
theorem decoded_install (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) :
    installStacks codecPorts (input pub H g max (f.bits ++ suffix)) (Codec.bank f suffix) =
      decoded pub f H g max suffix := by
  apply installStacks_frame codecPorts_injective (decoded_codec pub f H g max suffix)
  intro u hu
  exact (decoded_outside pub f H g max suffix u hu).trans (installStacks_outside _ _ hu).symm

/-- A live frame gives exactly the bank expected by the local clock dispatcher. -/
theorem decoded_clock (pub : Fin k → Word w) (pc : Fin p) (z elapsed : Word w)
    (regs : Fin r → Word w) (H g max : Word w) (suffix : List Bool) (u : TeamLocalClock.Port r k) :
    decoded pub (.live z regs elapsed) H g max suffix (.clock u) =
      TeamLocalClock.bank pub ⟨pc, regs⟩ H g elapsed max u := by
  cases u <;> rfl

/-- Updating the clock bank leaves the instruction fields and unread link suffix in place. -/
theorem meter_install (pub : Fin k → Word w) (f : Frame w r) (H g g' max : Word w)
    (suffix : List Bool) :
    installStacks (Port.clock ∘ TeamLocalClock.Port.meter) (decoded pub f H g max suffix)
      (ISA.bank Fin.elim0 0 (chargeRegisters H g' f.elapsed 0) []) =
      decoded pub f H g' max suffix := by
  apply installStacks_frame (fun _ _ h => TeamLocalClock.Port.meter.inj (Port.clock.inj h))
  · intro u; rfl
  · intro u hu
    cases u with
    | clock u =>
      cases u with
      | meter v => exact (hu v rfl).elim
      | _ => rfl
    | _ => rfl

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

/-- A fixed finite-field validator evaluated on each literal processor word. The
common threshold is independent of the team count, shared wires, and all bit values. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (weight : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C weight start) →
      ∀ pin ext int team j, FPath.U F (G.word pin ext int team j) =
        FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [FieldStack.eventually_prefix_value input u hu clock C weight start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have hl : List.ofFn word = raw := G.read_bits pin ext (fun _ => int) team j
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw := hl.trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg,← hraw] at hc
  change FPath.U F word = FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input raw)
  rw [← hl]
  simpa only [FPath.U_eq_paths,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using hc

variable {w : ℕ} {S : Type*}

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamReplayValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Expanding each processor by its exact accepting executions introduces one
independent choice tape per processor and one interior assignment per team. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin ext team, fieldValue G F pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
            ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C w start] with n hsite
  intro R r t d link inner Edge _ G hG pin ext team
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C w start u pin ext int team j)) =>
    z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [hsite _ _ _ _ _ _ _ G hG, FieldReplay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) Prod.snd).symm

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPublicWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {k w : ℕ}

private theorem inj (i : Fin k) : Function.Injective (onePort i) := by
  intro a b eq; cases a <;> cases b <;> first | rfl | cases eq

private theorem one_runs (i : Fin k) (s : Stacks (Port k)) (xs rest : List Bool)
    (hi : s .input = xs ++ rest) (hw : s .width = List.replicate xs.length true) (ht : s .tmp = []) :
    (one i).Runs (6*xs.length+2) s (Function.update (Function.update s .input rest) (.pub i) (xs ++ s (.pub i))) := by
  let small := s ∘ onePort i
  unfold one
  apply FiniteRoutine.runs_ofStackCode_framed (src := SuccessorFields.wordCode) (s := s) (inj i) (normal := fun q : SuccessorFields.Phase => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl (fun q h => by have := of_decide_eq_true h; subst q; rfl)
    (SuccessorFields.word_runs small xs rest hi hw ht) (fun _ => rfl)
  · intro j; cases j <;> simp [small, onePort]
  · intro j hj
    have h1 := Ne.symm (hj .out)
    have h2 := Ne.symm (hj .input)
    change j ≠ Port.pub i at h1
    change j ≠ Port.input at h2
    simp [h1, h2]

private theorem read_runs (s : Stacks (Port k)) (is : List (Fin k)) (hd : is.Nodup) (pub : Fin k → Word w)
    (tail : List Bool) (hin : s .input = is.flatMap (wordBits ∘ pub) ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (read is).Runs (is.length*(6*w+2)+1) s (loaded s is pub tail) := by
  induction is generalizing s with
  | nil =>
    have hl : loaded s [] pub tail = s := by funext p; cases p <;> simp_all [loaded]
    rw [hl, List.length_nil, Nat.zero_mul, Nat.zero_add]; exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap (wordBits ∘ pub) ++ tail
    let mid := Function.update (Function.update s .input rest) (.pub i) (wordBits (pub i) ++ s (.pub i))
    have step : (one i).Runs (6*w+2) s mid := by
      simpa only [length_wordBits] using one_runs i s (wordBits (pub i)) rest
        (by simpa only [List.flatMap_cons, List.append_assoc, Function.comp_apply, rest] using hin)
        (by simpa using hw) ht
    have next := ih mid hd.of_cons (by simp [mid, rest]) (by simpa [mid] using hw) (by simpa [mid] using ht)
    have hl : loaded mid is pub tail = loaded s (i :: is) pub tail := by
      funext p
      cases p with
      | pub j => by_cases e : j = i <;> simp [loaded, mid, e, hd.notMem]
      | input | width | tmp => simp [loaded, mid]
    rw [hl] at next
    simpa only [read, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using step.followedBy next

/-- The decoder fills all initially empty public registers with the literal word values. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hin : s .input = bytes pub ++ tail) (hw : s .width = List.replicate w true) (ht : s .tmp = [])
    (empty : ∀ i, s (.pub i) = []) :
    let out : Stacks (Port k) := fun | .input => tail | .pub i => wordBits (pub i) | p => s p
    (program k).Runs (k*(6*w+2)+1) s out := by
  have h := read_runs s (List.finRange k) (List.nodup_finRange k) pub tail hin hw ht
  have eq : loaded s (List.finRange k) pub tail = _ := show _ =
    (fun | .input => tail | .pub i => wordBits (pub i) | p => s p) from by
      funext p; cases p <;> simp [loaded, empty]
  simpa only [program, List.length_finRange, eq] using h

end TeamPublicWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPublicStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

private theorem read_injective : Function.Injective (readPort (k := k)) := by
  intro a b h; cases a <;> cases b <;> simp_all [readPort]

/-- The loader reads its actual logical word width from the already decoded physical start
word. It consumes exactly the contiguous public fields and preserves the record buffer,
routing stream and all unrelated workspace. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hs : (s start).length = w+1) (hi : s peek = TeamPublicWords.bytes pub ++ tail)
    (hw : s width = []) (ht : s tmp = []) (hp : ∀ i, s (.inr (.pub i)) = []) :
    (program k).Runs ((5*(w+1)+2+2) + (k*(6*w+2)+1)) s (loaded s pub tail) := by
  let marked := Function.update s width (List.replicate (w+1) true)
  let ready := Function.update s width (List.replicate w true)
  have measure : (WordCopy.mapWord tmp width (fun _ => true) start).Runs (5*(w+1)+2) s marked := by
    simpa only [hs, hw, marked, List.map_const', List.reverse_replicate, List.append_nil] using
      WordCopy.mapWord_run tmp width (fun _ => true) (show (start : Port k) ≠ tmp from by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e) s ht
  have marker : marked width = true :: List.replicate w true := by simp [marked, List.replicate_succ]
  have one : (removeMarker (k := k)).Runs 2 marked ready := by
    change (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret).Runs 2 marked ready
    simpa only [marked, ready, Function.update_idem] using
      Routine.runs_popCase_true width (Routine.halt false) (Routine.halt false) Routine.ret marker
        (Routine.runs_ret (Function.update marked width (List.replicate w true)))
  let small := ready ∘ readPort
  have smallRun := TeamPublicWords.runs small pub tail (by simpa [small, ready, readPort] using hi)
    (by simp [small, ready, readPort]) (by simpa [small, ready, readPort] using ht)
    (fun i => by simpa [small, ready, readPort] using hp i)
  have read : ((TeamPublicWords.program k).onPorts readPort).Runs (k*(6*w+2)+1) ready (loaded s pub tail) := by
    apply (TeamPublicWords.program k).runs_onPorts_framed read_injective smallRun (fun _ => rfl)
    · intro p; cases p <;> simp [small, loaded, readPort, ready]
    · intro p h
      have hn := Ne.symm (h .input)
      have hwidth := Ne.symm (h .width)
      have hpub (i) := Ne.symm (h (.pub i))
      rcases p with p | p
      · rcases p with p | p
        · rcases p with p | p | _ | _ | _ <;> first | cases p <;> simp_all [readPort, loaded, ready, peek, width] | simp [loaded, ready]
        · rfl
      · cases p <;> simp_all [readPort, loaded, ready, peek, width]
  exact (measure.followedBy one).followedBy read

end TeamPublicStartup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

/-- All bounded private tape paths, including rejecting halts, arise with their exact
finite choice prefix from an arbitrary supplied stream. -/
theorem private_prefix {P : Table Q d} {f q t} (halt : Stops P f q t) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < f ∧ ∃ out u, Run P n q t (takeBits s a) out u := by
  induction f generalizing q t s with
  | zero => exact False.elim halt
  | succ f ih =>
    cases h : P q (heads t) with
    | halt accept neg =>
      exact ⟨0, 0, le_rfl, Nat.zero_lt_succ _, _, _, .stop h⟩
    | one c =>
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih (q := c.next) (t := c.apply t) (by simpa [Stops, h] using halt) s
      exact ⟨a, n+1, by omega, by omega, out, u, .one h run⟩
    | two l r =>
      let b := s 0
      let c := if b then r else l
      have both : Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t) := by simpa [Stops, h] using halt
      have hs : Stops P f c.next (c.apply t) := by cases hb : b <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte]; exacts [both.1, both.2]
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih hs (drop s 1)
      exact ⟨a+1, n+1, by omega, by omega, out, u, prefix_succ s a ▸ Run.two b h run⟩

/-- Reading the full original prefix from its extension returns exactly that witness. -/
theorem prefix_extend (bs : List Bool) : takeBits (extend bs) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [takeBits, extend]

end TeamSiteChoices

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSitePrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- All possible private prefixes come from the native program even when its
fresh branch supply is chosen after all RAM probe guesses. -/
theorem Macro.prefix_run (M : Macro Q Γ m g) {fuel : ℕ} (vs : List (Word w))
    (bound : M.bounded fuel vs) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < fuel ∧ ∃ out u, Run (trackTable M.alphabet M.table) n M.start
      (M.initial vs) (takeBits s a) out u ∧ M.eval fuel vs (takeBits s a) = some (TeamPrivateCall.sign out) := by
  obtain ⟨a,n,ha,hn,out,u,run⟩ := private_prefix (P := trackTable M.alphabet M.table)
    ((TeamPrivateValue.track_stops_iff _ _ _ _ _).2 bound) s
  exact ⟨a,n,ha,hn,out,u,run,(M.eval_iff ..).2 ⟨n,hn,out,u,run,rfl⟩⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

/-- For an admissibly clocked private machine, a call produces an event on every
supply exactly when both its size and its address interval pass the physical checks. -/
theorem call_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (j : Fin a) (addr len : Fin r) (pc : Fin p) (s : Supply)
    (bound : (bank.reg len).val ≤ cap → (bank.reg addr).val + (bank.reg len).val ≤ 2^w →
      (lib j).bounded fuel (readWords w (bank.reg len).val s)) :
    (generate lib fuel cap bank (.call j addr len pc) s).isSome ↔
      (bank.reg len).val ≤ cap ∧ (bank.reg addr).val + (bank.reg len).val ≤ 2^w := by
  let q := (bank.reg len).val
  let x := (bank.reg addr).val
  let vs := readWords w q s
  let rest := drop s (q*w)
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,_,hc,_⟩ := (generate_iff ..).mp hz
    change (if x+q ≤ 2^w then some (.burst x q) else none) = some z.event.action at ha
    split at ha
    · rename_i valid
      rw [← Option.some.inj ha] at hc
      exact ⟨hc,valid⟩
    · contradiction
  · rintro ⟨hq,hx⟩
    obtain ⟨b,n,_,_,out,u,_,he⟩ := (lib j).prefix_run vs (bound hq hx) rest
    let bs := takeBits rest b
    let sg := TeamPrivateCall.sign out
    let event : TeamRAM.Event w := ⟨.burst x q,vs,bs,sg⟩
    refine ⟨⟨event, ⟨pc, bank.reg⟩⟩,(generate_iff ..).mpr ⟨?_,?_,hq,?_⟩⟩
    · change (if x+q ≤ 2^w then some (TeamTranscript.Action.burst (Word := Word w) x q) else none) = some (.burst x q)
      exact ite_eq_left hx
    · change (if vs.length = q then ((lib j).eval fuel vs bs).map _ else none) = _
      simp only [show vs.length = q from readWords_length .., ↓reduceIte]
      rw [show (lib j).eval fuel vs bs = some sg from he]; rfl
    · apply (prefix_append ..).mpr
      refine ⟨readWords_prefix ..,?_⟩
      change Prefix (drop s (TeamBurstProbe.choices vs).length) bs
      simp only [Prefix, bs, prefix_length, choices_length, vs, readWords_length, rest]

/-- An ordinary instruction produces an event precisely when it admits an external action;
invalid and terminal callbacks consume no event choices. -/
theorem native_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (cb : ISA.Callback p r) (s : Supply) :
    (generate lib fuel cap bank (.native cb) s).isSome ↔
      ((TeamOpcode.Exit.native cb).action (macros lib fuel) bank).action.isSome := by
  cases cb <;> simp [generate, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
    TeamRAM.Instr.action, TeamRAM.Instr.advance, TeamTranscript.Action.extra, probes, readWords, branches]

/-- Any reachable clocked macro gets an event whenever the fetched action exists and
its extra charge fits the cap. The test applies equally to every supplied choice stream. -/
theorem generate_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply)
    (bound : ∀ j vs, vs.length ≤ cap → (lib j).bounded fuel (vs : List (Word w))) :
    (generate lib fuel cap bank out s).isSome ↔
      ∃ act, (out.action (macros lib fuel) bank).action = some act ∧ act.extra ≤ cap := by
  cases out with
  | call j addr len pc =>
    rw [call_isSome_iff lib fuel cap bank j addr len pc s (fun h _ => bound _ _ (by simpa using h))]
    by_cases h : (bank.reg addr).val + (bank.reg len).val ≤ 2^w <;>
      simp [TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamTranscript.Action.extra,h]
  | sign =>
    simp [generate, TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamRAM.Instr.advance,
      TeamTranscript.Action.extra, probes, readWords, branches]
  | native cb =>
    rw [native_isSome_iff]
    cases cb <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
      TeamRAM.Instr.action, TeamTranscript.Action.extra]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Finish

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k : ℕ}

private theorem install_clock (core core' : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) :
    installStacks Port.clock (bank core payload raw) core' = bank core' payload raw := by
  funext p
  cases p with
  | clock i => exact installStacks_at (fun _ _ he => Port.clock.inj he) _ _ _
  | payload | candidate | tmp => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

private theorem copy_fields_run (fields : List (TeamLocalClock.Port r k))
    (core : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) (width : ℕ)
    (hw : ∀ i ∈ fields, (core i).length = width) :
    (copyFields fields).Runs (fields.length*(5*width+2)+1) (bank core payload raw)
      (bank core (fields.flatMap core ++ payload) raw) := by
  induction fields with
  | nil => simp only [copyFields, List.length_nil, zero_mul, zero_add, List.flatMap_nil, List.nil_append]; exact Routine.runs_ret _
  | cons x xs ih =>
    have tail := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    let mid := bank core (xs.flatMap core ++ payload) raw
    have hp := SuccessorFields.prependCopy_runs (Port.clock x) Port.payload Port.tmp
      (by simp) (by simp) (by simp) mid rfl
    have he : Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload)) =
        bank core ((x::xs).flatMap core ++ payload) raw := by
      funext i; cases i <;> simp [bank, mid, List.append_assoc]
    change (SuccessorFields.prependCopy (Port.clock x) Port.payload Port.tmp).Runs (5*(core x).length+2)
      mid (Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload))) at hp
    rw [he, hw x (List.mem_cons_self ..)] at hp
    rw [show (x::xs).length*(5*width+2)+1 = (xs.length*(5*width+2)+1)+(5*width+2) by simp only [List.length_cons, Nat.succ_mul]; omega]
    exact tail.followedBy hp

private theorem literal_run (n : ℕ) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (regs : Fin 6 → Word w) (max : Word w) (stamp payload raw : List Bool) :
    (literal n).Runs (8*w+3) (bank (banks pub s regs max stamp) payload raw)
      (bank (banks pub s (Function.update regs 5 (packed w n)) max stamp) payload raw) := by
  have hm := meter_runs pub s regs _ max stamp (ISA.loadLiteral_run n (5 : Fin 6) Fin.elim0 (0 : Word w) regs [])
  simpa only [literal, packed, install_clock] using ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).runs_onPorts
    (fun _ _ he => Port.clock.inj he) (bank (banks pub s regs max stamp) payload raw) hm

private theorem source_data (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp : List Bool) :
    let reg := Function.update (chargeRegisters l g elapsed 0) 5 (packed w mode.pcValue)
    let core := banks pub s reg max stamp
    (sources (r := r) (k := k) mode).flatMap core = (frame mode s.reg elapsed).words.flatMap wordBits ∧
      ∀ i ∈ sources mode, (core i).length = w := by
  intro reg core
  cases mode with
  | live pc =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters]
      rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;>
        simp [core, banks, reg, ISA.bank, ISA.configBank, chargeRegisters]
  | accepted =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters, List.ofFn_const]
      rw [List.flatMap_def, List.flatMap_def, List.map_replicate, List.map_replicate]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;> simp [core, banks, reg, ISA.bank, chargeRegisters]

/-- Finish serialization yields precisely the typed frame and restores the original clock
and architectural bank. Its cost is linear in the physical word width. -/
theorem serialize_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (serialize (r := r) (k := k) mode).Runs (2*(8*w+3)+(r+2)*(5*w+2)+2) (bank core [] raw)
      (bank core (frame mode s.reg elapsed).bits raw) := by
  intro core
  let regs := chargeRegisters l g elapsed 0
  let mid := Function.update regs 5 (packed w mode.pcValue)
  let arch := banks pub s mid max stamp
  let f := frame mode s.reg elapsed
  have load := literal_run mode.pcValue pub s regs max stamp [] raw
  obtain ⟨hbits, hwidth⟩ := source_data mode pub s l g elapsed max stamp
  have copy := copy_fields_run (sources mode) arch [] raw w hwidth
  have hcount : (sources (r := r) (k := k) mode).length = r+2 := by simp [sources]
  change (sources mode).flatMap arch = f.words.flatMap wordBits at hbits
  rw [hbits, List.append_nil, hcount] at copy
  have htag : (FiniteRoutine.ofRoutine (Routine.push (Port.payload : Port r k) mode.halted)).Runs 1
      (bank arch (f.words.flatMap wordBits) raw) (bank arch f.bits raw) := by
    have hp := Routine.runs_push (Port.payload : Port r k) mode.halted (bank arch (f.words.flatMap wordBits) raw)
    have eq : Function.update (bank arch (f.words.flatMap wordBits) raw) .payload
        (mode.halted :: (f.words.flatMap wordBits)) = bank arch f.bits raw := by
      funext z; cases z <;> cases mode <;> simp [f, frame, Frame.bits, Frame.halted, Mode.halted, bank]
    rw [← eq]; exact hp
  have clear := literal_run 0 pub s mid max stamp f.bits raw
  have he : Function.update mid 5 (packed w 0) = regs := by
    funext j; fin_cases j <;> rfl
  rw [he] at clear
  have total := ((load.followedBy copy).followedBy htag).followedBy clear
  rw [show 2*(8*w+3)+(r+2)*(5*w+2)+2 = (((8*w+3)+((r+2)*(5*w+2)+1))+1)+(8*w+3) by ring]
  exact total

/-- With no successor, a processor must have accepted. No guessed link or path choice
is introduced. -/
theorem last_run (mode : Mode p) (s : Stacks (Port r k)) :
    StackRuns rows 1 (.enter mode true) s (.done mode.halted) s :=
  .cons (.goto (by simp [rows])) (.nil ..)

/-- On a nonfinal processor exactly the computed frame passes the successor comparison.
The architecture, elapsed time, local probe stamp, and read cap are unaffected. -/
theorem successor_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    let f := frame mode s.reg elapsed
    ∃ out : Stacks (Port r k), StackRuns rows
      ((2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1)
      (.enter mode false) (bank core [] raw) (.done (decide (f.bits=raw))) out ∧
      ∀ j, out (.clock j) = core j := by
  intro core f
  let label (u : Option (serialize (r := r) (k := k) mode).State) : Label p r k :=
    u.elim (.compare (.left true)) (.write mode)
  have r₁ := (serialize_run mode pub s l g elapsed max stamp raw).lift id Function.injective_id label
    (bank core [] raw) (target := rows) (by
      rintro (_ | q) h
      · contradiction
      · rfl)
  have hi (u : Stacks (Port r k)) : installStacks id (bank core [] raw) u = u :=
    funext fun j => installStacks_at Function.injective_id _ _ j
  rw [hi, hi] at r₁
  obtain ⟨t, rt⟩ := outgoing_checked f raw
  have hinj : Function.Injective (cmpPorts (r := r) (k := k)) := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction
  let b := bank core f.bits raw
  have r₂ := rt.lift cmpPorts hinj (cmpLabel (p := p)) b (target := rows (p := p)) (by
    intro q h; cases q <;> rfl)
  have hb : installStacks cmpPorts b (streams f.bits raw) = b :=
    installStacks_eq hinj _ _ (by intro j; cases j <;> rfl)
  rw [hb] at r₂
  refine ⟨_, .cons (.goto (by simp [rows, label])) (r₁.trans r₂), ?_⟩
  intro j
  rw [installStacks_outside (hl := fun a => by cases a <;> simp [cmpPorts])]
  rfl

end TeamLocalClock.Finish

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

private theorem haltPorts_injective : Function.Injective (@haltPorts r k) := by
  intro x y h
  cases x <;> cases y <;> simp_all [haltPorts, meterPorts]

private theorem decode_run (pub : Fin k → Word w) (f : Frame w r) (H limit max : Word w)
    (suffix : List Bool) :
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.lookup .status)
      (decoded pub f H limit max suffix) := by
  let start := input (r := r) pub H limit max (f.bits ++ suffix)
  have h := (Codec.decode_runs f suffix).lift (target := code p r k) codecPorts
    codecPorts_injective afterDecode start (fun q hh => by cases q <;> first | rfl | contradiction)
  have eq := installStacks_eq codecPorts_injective start (Codec.incoming r w (f.bits ++ suffix))
    (fun u => installStacks_at codecPorts_injective _ _ u)
  rw [eq, decoded_install] at h
  exact h

private theorem pcRows (q : TeamLocalClockPC.State p)
    (hq : (TeamLocalClockPC.code p q).returns = false) :
    code p r k (afterLookup q) = (TeamLocalClockPC.code p q).rename pcPorts afterLookup := by
  cases q with
  | done o => cases o <;> contradiction
  | _ => rfl

private theorem lookup_run (pub : Fin k → Word w) (pcWord elapsed : Word w)
    (regs : Fin r → Word w) (H limit max : Word w) (suffix : List Bool) :
    let f := Frame.live pcWord regs elapsed
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) (4 * w + 4) (.lookup .status) s
      (afterLookup (.done (TeamLocalClockPC.lookup p pcWord.val))) s := by
  intro f s
  let ports : TeamLocalClockPC.Port → Port r k := pcPorts
  have inj : Function.Injective ports :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have ht (i) : s (ports i) = Codec.bank f suffix (TeamLocalClockPC.framePorts i) :=
    decoded_codec pub f H limit max suffix _
  have hs := TeamLocalClockPC.live_run p (s ∘ ports) [] (ht .tag) (ht .tmp)
  have lifted := hs.lift ports inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lifted
  have hp : (s ∘ ports) .pc = wordBits pcWord := (ht .pc).trans rfl
  rw [hp, length_wordBits, TapeWord.value_wordBits] at lifted
  exact lifted

private theorem clock_run (pub : Fin k → Word w) (f : Frame w r) (pc : Fin p)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ 8 * w + 2 + 150 * (w + 1) ^ 2,
      StackRuns (code p r k) t (.clock pc (.scan (.left true))) (decoded pub f H limit max suffix)
        (.done (if f.elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if f.elapsed ≤ limit then packed w (limit.val - f.elapsed.val)
          else limit) max suffix) := by
  obtain ⟨t, ht, hr⟩ := startup_run H limit f.elapsed 0 (0 : Word w) []
  let s := decoded pub f H limit max suffix
  have inj : Function.Injective (@meterPorts r k) :=
    fun _ _ he => TeamLocalClock.Port.meter.inj (Port.clock.inj he)
  have lifted := hr.lift (target := code p r k) meterPorts inj (afterClock pc) s
    (fun q h => by cases q <;> first | rfl | contradiction)
  have he := installStacks_eq inj s
    (ISA.bank Fin.elim0 0 (startupRegisters H limit f.elapsed 0) []) (fun _ => rfl)
  rw [he] at lifted
  refine ⟨t, ht, ?_⟩
  by_cases h : f.elapsed ≤ limit <;>
    simpa only [s, h, decide_true, decide_false, afterClock, startupRegisters, Bool.false_eq_true,
      ite_false, ite_true, meter_install] using lifted

/-- The actual checked predecessor's words initialize both register banks. A valid program label
is recovered exactly, and clock overruns reject before the first opcode. -/
theorem live_run (pub : Fin k → Word w) (pc : Fin p) (fits : p ≤ 2 ^ w)
    (regs : Fin r → Word w) (H limit elapsed max : Word w) (suffix : List Bool) :
    let f := Frame.live (packed w pc.val) regs elapsed
    ∃ t ≤ (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2),
      StackRuns (code p r k) t (entry p r) (input pub H limit max (f.bits ++ suffix))
        (.done (if elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if elapsed ≤ limit then packed w (limit.val - elapsed.val)
          else limit) max suffix) := by
  intro f
  have first := decode_run (p := p) pub f H limit max suffix
  have second := lookup_run (p := p) pub (packed w pc.val) elapsed regs H limit max suffix
  dsimp only at second
  rw [TeamLocalClockPC.lookup_packed pc fits] at second
  obtain ⟨t, ht, last⟩ := clock_run pub f pc H limit max suffix
  exact ⟨_, by omega, (first.trans second).trans last⟩

/-- A live wire PC outside the finite instruction table rejects without changing the incoming
fields, even if the word encoding itself is otherwise well formed. -/
theorem invalidPC_run (pub : Fin k → Word w) (pcWord elapsed : Word w) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) (invalid : p ≤ pcWord.val) :
    let f := Frame.live pcWord regs elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + (4 * w + 4)) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.done .reject)
      (decoded pub f H limit max suffix) := by
  intro f
  have second := lookup_run (p := p) pub pcWord elapsed regs H limit max suffix
  dsimp only at second
  rw [(TeamLocalClockPC.lookup_reject_iff ..).mpr invalid] at second
  exact (decode_run pub f H limit max suffix).trans second

/-- A canonical accepted frame propagates exactly when its elapsed tick fits the
public cap. This comparison restores all operands and leaves the suffix intact. -/
theorem halted_run (p : ℕ) (pub : Fin k → Word w) (H limit elapsed max : Word w)
    (suffix : List Bool) :
    let f : Frame w r := .accepted elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + 2 + (8 * w + 2)) (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (if elapsed ≤ limit then .accepted else .reject))
      (decoded pub f H limit max suffix) := by
  intro f
  let s := decoded pub f H limit max suffix
  have h := TeamLocalClockPC.halted_run p (s ∘ pcPorts) []
    (decoded_codec pub f H limit max suffix .tag)
  have inj : Function.Injective (@pcPorts r k) :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have last := h.lift pcPorts inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ pcPorts) (fun _ => rfl)] at last
  have guard := SuccessorCap.run_lift haltPorts haltPorts_injective
    (target := code p r k) afterHaltClock
    (by intro q hq; cases q <;> first | rfl | contradiction) s
    (show (wordBits elapsed).length = (wordBits limit).length by simp) rfl rfl
  change StackRuns _ (8 * (wordBits elapsed).length + 2) _ _
    (afterHaltClock (.done (decide (TapeWord.value (wordBits elapsed) ≤
      TapeWord.value (wordBits limit))))) _ at guard
  simp only [length_wordBits, TapeWord.value_wordBits, afterHaltClock, decide_eq_true_eq] at guard
  exact ((decode_run pub f H limit max suffix).trans last).trans guard

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLocalClockStartupExact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

private theorem budget_bound (r w : ℕ) :
    (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2) ≤
      budget r w := by
  unfold budget
  nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * w ^ 2), Nat.zero_le (w ^ 2)]

/-- Every canonical candidate has a concrete terminal run at the asserted bank.
The shared bound covers all live and propagated-halt cases. -/
theorem run (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) := by
  have cap := budget_bound r w
  cases f with
  | accepted t =>
    exact ⟨_, by omega, halted_run p pub H limit t max suffix⟩
  | live z regs t =>
    by_cases valid : z.val < p
    · let pc : Fin p := ⟨z.val, valid⟩
      have hz : packed w pc.val = z := Fin.ext (packed_val z.isLt)
      have lookup := TeamLocalClockPC.lookup_packed pc fits
      rw [hz] at lookup
      obtain ⟨time, htime, hr⟩ := live_run pub pc fits regs H limit t max suffix
      rw [hz] at hr
      refine ⟨time, htime.trans cap, ?_⟩
      simpa only [result, remaining, Frame.elapsed, valid, true_and, lookup] using hr
    · have bad := Nat.not_lt.mp valid
      have hr := invalidPC_run pub z t regs H limit max suffix bad
      refine ⟨(r + 2) * (6 * w + 2) + 3 + (4 * w + 4), by omega, ?_⟩
      simpa only [result, remaining, valid, false_and, ite_false, Frame.elapsed,
        (TeamLocalClockPC.lookup_reject_iff ..).mpr bad, ite_self] using hr

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The prepared bank cannot expose a write log or a private persistent word. -/
theorem prepared_clean (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :
    (TeamOpcode.prepare P pub s).2.persistent = 0 ∧ (TeamOpcode.prepare P pub s).2.writes = [] := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamOpcode.prepare, tag, TeamOpcode.State.logged]
  | native =>
    simp only [TeamOpcode.prepare, tag]
    split
    · rename_i ok
      cases hi : P.base.code s.pc <;> simp [ISA.post, TeamOpcode.State.logged]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted] at ok
    · exact ⟨rfl,rfl⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- Replacing only clock and architecture stacks preserves the entire work invariant. -/
theorem Bank.installClock (h : Bank hw H rs input s) (c : Stacks (TeamLocalClock.Port r k)) :
    Bank hw H rs input (installStacks Port.clock s c) := by
  have burst (j) : installStacks Port.clock s c (.burst j) = s (.burst j) :=
    installStacks_outside _ _ (by simp)
  have pr : installStacks Port.clock s c ∘ probe = s ∘ probe := funext fun j => burst _
  have aux (i : Aux) : installStacks Port.clock s c i.port = s i.port := by
    cases i <;> apply installStacks_outside <;> simp [Aux.port]
  refine ⟨fun i => (burst _ ▸ h.short i), (burst _).trans h.scratch,
    fun i => (burst _ ▸ h.lifted i), ?_, fun j => (burst _ ▸ h.fields j),
    fun i => (aux i ▸ h.aux i), (burst _).trans h.raw, ?_, ?_⟩
  · change RecordBuffer.Holds hw H rs ((installStacks Port.clock s c ∘ probe) ∘ _)
    rw [pr]; exact h.buffer
  · exact (installStacks_outside _ _ (by simp)).trans h.temp
  · exact fun j => (installStacks_outside _ _ (by simp)).trans (h.tracks j)

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Whenever dispatch selects an actual private callback, the pre-instruction
guard charged exactly the length in that callback's live register bank. -/
theorem preparedBurst (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) {j : Fin a} {addr len : Fin r} {next : Fin p}
    (out : (TeamOpcode.prepare P pub s).1 = .call j addr len next) :
    (TeamOpcode.prepare P pub s).2.reg len = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign => simp [TeamOpcode.prepare,tag] at out
  | native =>
    by_cases ok : TeamOpcode.enabled (P.base.code s.pc) s = true <;> simp [TeamOpcode.prepare,tag,ok] at out
  | call i ad le pc =>
    simp only [TeamOpcode.prepare,tag,TeamOpcode.Exit.call.injEq] at out
    rcases out with ⟨rfl,rfl,rfl,rfl⟩
    simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]
  | callReg idReg ad le pc =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit] at out
    | some i =>
      simp only [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,Option.elim_some,
        TeamOpcode.Exit.call.injEq] at out
      rcases out with ⟨rfl,rfl,rfl,rfl⟩
      simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]

/-- The pre-instruction guard and the prepared opcode read the same burst length. -/
theorem kind_burst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) :
    (match TeamLocalClock.Loop.kind P s.pc with
      | .burst len => s.reg len
      | _ => 0) = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | native => cases h : P.base.code s.pc <;> simp [TeamLocalClock.Loop.kind,tag,h,opcodeBurst]

private theorem guarded_callback (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (out : TeamOpcode.Exit p r a) :
    (TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap).1 = .callback out ↔
      out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits q.val := by
  rw [show c.Fits q.val ↔ decision c.block.val c.global.val q.val = .execute from (decision_execute_iff ..).symm]
  cases h : decision c.block.val c.global.val q.val <;> simp [TeamLocalClock.Loop.afterGuard,h,eq_comm]

/-- A callback can only appear after executing its entire local and global charge.
Its prepared exit and read limit match the live table and its source registers. -/
theorem callback_info (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (h : exit P pub s c = .callback out) :
    out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits (opcodeBurst P s).val ∧ (opcodeBurst P s).val ≤ c.cap.val := by
  have eq := kind_burst P s
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit, TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    simp only [hk] at eq
    rw [← eq]
    have hd := (guarded_callback P pub s c 0 out).mp (by simpa only [exit, TeamLocalClock.Loop.result,hk] using h)
    exact ⟨hd.1,hd.2,Nat.zero_le _⟩
  | burst len =>
    simp only [hk] at eq
    by_cases hc : s.reg len ≤ c.cap
    · have hd := (guarded_callback P pub s c (s.reg len) out).mp (by
        simpa only [exit, TeamLocalClock.Loop.result,hk,hc,↓reduceIte] using h)
      rw [← eq]
      exact ⟨hd.1,hd.2,hc⟩
    · simp [exit, TeamLocalClock.Loop.result,hk,hc] at h

/-- Handoff occurs before any instruction update and keeps the actual fetched PC. -/
theorem handoff_pc (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (pc : Fin p) (h : exit P pub s c = .handoff pc) : pc = s.pc := by
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit,TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    cases hd : decision c.block.val c.global.val 0 <;>
      simp [exit,TeamLocalClock.Loop.result,hk,TeamLocalClock.Loop.afterGuard,hd] at h
    exact h.symm
  | burst len =>
    by_cases hc : s.reg len ≤ c.cap
    · cases hd : decision c.block.val c.global.val (s.reg len).val <;>
        simp [exit,TeamLocalClock.Loop.result,hk,hc,TeamLocalClock.Loop.afterGuard,hd] at h
      exact h.symm
    · simp [exit,TeamLocalClock.Loop.result,hk,hc] at h

/-- A missing event at a real admitted callback has a concrete local rejection cause.
Private timeout is ruled out by the native path clock for every legal input burst. -/
theorem invalid_of_none (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) (admitted : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
    (hg : decode P pub lib fuel s c supply = none)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1 := by
  let b := (TeamOpcode.prepare P pub s).2
  have cap := (callback_info P pub s c _ admitted).2.2
  have no : ¬ ∃ act, ((TeamOpcode.prepare P pub s).1.action (macros lib fuel) b).action = some act ∧
      act.extra ≤ c.cap.val := by
    intro ok
    have yes := (generate_isSome_iff lib fuel c.cap.val b _ supply bounded).mpr ok
    change (decode P pub lib fuel s c supply).isSome at yes
    simp [hg] at yes
  cases h : (TeamOpcode.prepare P pub s).1 with
  | sign => simp [h,TeamOpcode.Exit.action,TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
  | native cb =>
    cases cb with
    | next | choose | read | write => simp [h, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
        TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
    | reject => exact .nativeReject
    | returnState src => exact .nativeReturn src
    | accept =>
      have terminal : P.fetch pub (macros lib fuel) s = .accept := by
        rw [← TeamOpcode.prepare_action,h]; rfl
      have hk := (accept_iff ..).mp terminal
      simp [exit,TeamLocalClock.Loop.result,hk] at admitted
  | call j addr len pc =>
    have lim : (b.reg len).val ≤ c.cap.val := by
      rw [show b.reg len = opcodeBurst P s from preparedBurst P pub s h]; exact cap
    apply Invalid.badAddress
    by_contra! ok
    apply no
    rw [h]
    refine ⟨.burst (b.reg addr).val (b.reg len).val, ?_,lim⟩
    change (if (b.reg addr).val + (b.reg len).val ≤ 2^w then some _ else none) = some _
    exact ite_eq_left ok

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

theorem startup_injective : Function.Injective (@startup r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [startup]

theorem finish_injective : Function.Injective (@finish r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [finish]

/-- Startup uses no choice bits and passes the complete suffix to the signed loop,
the propagated halt, or the rejecting exit. -/
theorem startup_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q s result out} (hr : StackRuns (Startup.code p r k) t q s (.done result) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ startup = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.startup last q,bits) base
      (afterStartup last result,bits) (installStacks startup base out) := by
  have h := hr.lift startup startup_injective (Label.startup last) base (target := code P lib) (by
    intro q h; cases q with
    | done res => cases res <;> contradiction
    | _ => rfl)
  rw [installStacks_eq startup_injective base s (congrFun ready)] at h
  have lastStep : StackRuns (code P lib) 1 (.startup last (.done result)) (installStacks startup base out)
      (afterStartup last result) (installStacks startup base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans lastStep) bits

/-- Install any finite signed-loop replay segment onto the shared physical site ports.
Every branch bit consumed by the installed segment is one consumed by the inner loop. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s q' rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (q',rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) t (.loop last q,bits) base (.loop last q',rest)
      (installStacks Port.site base out) := by
  have h := TeamLink.replay_lift hr (code P lib) Port.site (fun _ _ he => Port.site.inj he)
    (Label.loop last) base (by intro q h; cases q <;> first | rfl | simp [TeamSite.Loop.code] at h)
  rw [installStacks_eq (fun _ _ he => Port.site.inj he) base s (congrFun ready)] at h
  exact h

/-- A rejecting instruction loop stops with weight zero before validating a successor frame. -/
theorem loop_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (last : Bool)
    (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.loop last .reject,bits) s (.invalid,bits) s :=
  replay_segment (C := code P lib) (.cons (.goto rfl) (.nil ..)) bits

/-- Finality or physical outgoing-frame comparison returns the accumulated local sign exactly
on success, with no consumption of choice bits. -/
theorem finish_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) {t q s ok out} (hr : StackRuns (Finish.rows (p := p)) t q s (.done ok) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ finish = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.finish sg q,bits) base
      (finishLabel sg ok,bits) (installStacks finish base out) := by
  have h := hr.lift finish finish_injective (Label.finish sg) base (target := code P lib) (by
    intro q h; cases q <;> first | rfl | contradiction)
  rw [installStacks_eq finish_injective base s (congrFun ready)] at h
  have go : StackRuns (code P lib) 1 (.finish sg (.done ok)) (installStacks finish base out)
      (finishLabel sg ok) (installStacks finish base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans go) bits

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamLocalClock TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

private theorem finish_ready (base : Stacks (Port r k d)) (core : Stacks (TeamLocalClock.Port r k))
    (hclock : ∀ i, base (.site (.clock i)) = core i) (payload : base .payload = [])
    (tmp : base .tmp = []) :
    base ∘ finish = Finish.bank core [] (base .outgoing) := by
  funext u
  cases u <;> first | rfl | exact hclock _ | exact payload | exact tmp

private theorem finish_site (base : Stacks (Port r k d)) (next : Stacks (Finish.Port r k))
    (clock : ∀ i, next (.clock i) = base (.site (.clock i))) (u : TeamSite.Port r k d) :
    installStacks finish base next (.site u) = base (.site u) := by
  cases u with
  | clock i => exact (installStacks_at finish_injective base next (.clock i)).trans (clock i)
  | _ => apply installStacks_outside; intro x; cases x <;> simp [finish]

/-- At any inner-loop exit the physical sender compares its computed frame or checks finality.
It preserves *all* of the instruction loop's stacks for record closure and sorting. Its runtime
is bounded independently of the length and contents of a malformed successor guess. -/
theorem close_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool)
    (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (block left elapsed max : Word w)
    (stamp bits : List Bool) (base : Stacks (Port r k (m*g)))
    (hclock : ∀ i, base (.site (.clock i)) = banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp i)
    (payload : base .payload = []) (tmp : base .tmp = []) :
    ∃ t ≤ (7*r+40)*(w+1), ∃ out, StackRuns (replay (code P lib)) t
      (.loop last (.close sg live),bits) base
      (finishLabel sg (valid (closeMode live) last s.reg elapsed (base .outgoing)),bits) out ∧
      ∀ i, out (.site i) = base (.site i) := by
  let mode := closeMode live
  let core := banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp
  have enter : StackRuns (code P lib) 1 (.loop last (.close sg live)) base (.finish sg (.enter mode last)) base :=
    .cons (.goto rfl) (.nil ..)
  have ready := finish_ready base core hclock payload tmp
  cases last with
  | true =>
    have hf := finish_run P lib sg (Finish.last_run mode (Finish.bank core [] (base .outgoing))) base ready bits
    rw [installStacks_eq finish_injective base _ (congrFun ready)] at hf
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun _ => rfl⟩
    nlinarith [Nat.zero_le r, Nat.zero_le w]
  | false =>
    obtain ⟨st, hr, preserves⟩ := Finish.successor_run mode pub s block left elapsed max stamp (base .outgoing)
    have hf := finish_run P lib sg hr base ready bits
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun i =>
      finish_site base st (fun u => (preserves u).trans (hclock u).symm) i⟩
    have hm := min_le_left (1+(r+2)*w) (base .outgoing).length
    nlinarith [Nat.zero_le r, Nat.zero_le w]

/-- Installed startup for any verified incoming frame gives its precise physical bank, exit and
time bound. Incoming frame decoding and dispatch do not consume any signed choice. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (f : TeamTapeHandoff.Frame w r)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup = Startup.input pub H limit max (f.bits ++ suffix)) :
    ∃ t ≤ Startup.budget r w + 1, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),bits) base (afterStartup last (Startup.result p f limit),bits)
      (installStacks startup base (Startup.decoded pub f H (Startup.remaining p f limit) max suffix)) := by
  obtain ⟨t, ht, hr⟩ := Startup.run p fits pub f H limit max suffix
  exact ⟨_, by omega, startup_run P lib last hr base ready bits⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Installing a decoded live frame changes just the clock and architectural registers
inside the signed-loop bank. In particular the initialized record buffer is preserved. -/
theorem startup_site (base : Stacks (Port r k d)) (pub : Fin k → Word w)
    (pc : Fin p) (word : Word w) (regs : Fin r → Word w) (H left elapsed max : Word w) (suffix : List Bool) :
    let decoded := Startup.decoded pub (.live word regs elapsed) H left max suffix
    (installStacks startup base decoded) ∘ Port.site =
      installStacks TeamSite.Port.clock (base ∘ Port.site) (TeamLocalClock.bank pub ⟨pc,regs⟩ H left elapsed max) := by
  intro decoded
  funext i
  cases i with
  | clock j =>
    exact ((installStacks_at startup_injective base decoded (.clock j)).trans
      (Startup.decoded_clock pub pc word elapsed regs H left max suffix j)).trans
      (installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ j).symm
  | _ =>
    change installStacks startup base decoded _ = _
    rw [installStacks_outside (hl := fun u => by cases u <;> simp [startup])]
    rw [installStacks_outside (hl := fun _ => by simp)]
    rfl

/-- An actual signed-loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc), script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      (.close sg live, rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r),script) base
        (finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  let endBank := installStacks Port.site mid final
  have aux (i : Port r k (m*g)) (h : ∀ u, Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans endRun, fun i => (preserve i).trans (site i)⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointHalt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamTapeHandoff TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

private theorem decoded_site (pub : Fin k → Word w) (pc : Fin p) (H limit elapsed max : Word w)
    (suffix : List Bool) (base : Stacks (Port r k d)) (u : TeamSite.Port r k d) :
    let core := TeamLocalClock.bank pub ⟨pc, fun _ => 0⟩ H limit elapsed max
    let mid := installStacks startup base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix)
    mid (.site u) = match u with
      | .clock j => core j
      | _ => base (.site u) := by
  intro core mid
  cases u with
  | clock j =>
    have h := installStacks_at startup_injective base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix) (.clock j)
    cases j <;> exact h
  | _ =>
    apply installStacks_outside
    intro j
    cases j <;> simp [startup]

/-- Complete installed path for an already accepted predecessor on an arbitrary processor.
An excessive elapsed time rejects immediately. Otherwise the final processor returns +1,
and an interior processor returns +1 exactly for the identical successor frame. The incident
suffix, all record-buffer stacks and all other non-clock site ports retain their contents. -/
theorem halted_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (entryPC : Fin p) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (H limit elapsed max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m * g)))
    (ready : base ∘ startup = Startup.input pub H limit max
      ((Frame.accepted elapsed : Frame w r).bits ++ suffix)) (payload : base .payload = []) :
    ∃ t ≤ Startup.budget r w + (7 * r + 45) * (w + 1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
        (finishLabel (some false) (haltValid last r elapsed limit (base .outgoing)), bits) out ∧
      out .incoming = suffix ∧ ∀ u, out (.site u) = match u with
        | .clock j => TeamLocalClock.bank pub ⟨entryPC, fun _ => 0⟩ H limit elapsed max j
        | _ => base (.site u) := by
  let f : Frame w r := .accepted elapsed
  let decoded := Startup.decoded pub f H limit max suffix
  let mid := installStacks startup base decoded
  let st : TeamOpcode.State w p r := ⟨entryPC, fun _ => 0⟩
  let core := TeamLocalClock.bank pub st H limit elapsed max
  obtain ⟨t, ht, pre⟩ := predecessor_run P lib last fits pub f H limit max suffix bits base ready
  change StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
    (afterStartup last (if elapsed ≤ limit then .accepted else .reject), bits) mid at pre
  have inc : mid .incoming = suffix := installStacks_at startup_injective base decoded .wire
  have sites := decoded_site pub entryPC H limit elapsed max suffix base
  by_cases safe : elapsed ≤ limit
  · rw [ite_eq_left safe] at pre
    have raw : mid .outgoing = base .outgoing :=
      installStacks_outside base decoded (fun u => by cases u <;> simp [startup])
    have readyFinish : mid ∘ finish = Finish.bank core [] (base .outgoing) := by
      funext u
      cases u with
      | clock j => exact sites (.clock j)
      | candidate => exact raw
      | tmp => exact installStacks_at startup_injective base decoded .tmp
      | payload =>
        exact (installStacks_outside (l := Port.payload) base decoded
          (fun u => by cases u <;> simp [startup])).trans payload
    cases last with
    | true =>
      have fin := finish_run P lib (some false) (Finish.last_run (.accepted : Finish.Mode p)
        (Finish.bank core [] (base .outgoing))) mid readyFinish bits
      rw [installStacks_eq finish_injective mid _ (congrFun readyFinish)] at fin
      refine ⟨t + 2, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
      · nlinarith [Nat.zero_le (r * w)]
      · simpa only [haltValid, safe, true_or, and_self, decide_true, Finish.Mode.halted]
          using pre.trans fin
    | false =>
      obtain ⟨next, finishRun, preserved⟩ :=
        Finish.successor_run .accepted pub st.logged H limit elapsed max [] (base .outgoing)
      have fin := finish_run P lib (some false) finishRun mid readyFinish bits
      let out := installStacks finish mid next
      let cost := 2 * (8 * w + 3) + (r + 2) * (5 * w + 2) + 2 +
        (2 * min (1 + (r + 2) * w) (base .outgoing).length + 2) + 1 + 1
      refine ⟨t + cost, ?_, out, ?_, ?_, ?_⟩
      · have hmin := min_le_left (1 + (r + 2) * w) (base .outgoing).length
        dsimp only [cost]
        nlinarith [Nat.zero_le (r * w)]
      · by_cases he : (Frame.accepted elapsed : Frame w r).bits = base .outgoing <;>
          simpa only [haltValid, safe, Bool.false_eq_true, false_or, true_and, Finish.frame,
            he, decide_true, decide_false, ite_false, ite_true] using pre.trans fin
      · exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans inc
      · intro u
        cases u with
        | clock j =>
          exact (installStacks_at finish_injective mid next (.clock j)).trans (preserved j)
        | _ =>
          exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans
            (sites _)
  · rw [ite_eq_right safe] at pre
    refine ⟨t, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
    · nlinarith [Nat.zero_le (r * w)]
    · simpa only [haltValid, safe, false_and, decide_false, finishLabel, Bool.false_eq_true,
        ite_false, afterStartup] using pre

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSitePostClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

theorem budget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : (2+e)+d ≤ n) (hw : w ≤ n) : budget d e w 0 ≤ n^7 := by
  let B := 2^(2+e)
  have hB : B = 4*2^e := by dsimp [B]; rw [pow_add]; rfl
  have hb : B ≤ 8*n := by rw [hB]; omega
  have hd' : d ≤ n := by omega
  have sort := SortStages.ticks_le hn hb hd hw
  have prep := SortStartup.cost_le d (4*2^e)
  have hprep : SortStartup.cost d (4*2^e) ≤ 388*n := by omega
  have hc : (((2+e)+d+1).choose 2) ≤ (2*n)^2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hc' := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc
  have hflag : 2*B*(((2+e)+d+1).choose 2) ≤ 64*n^3 := by
    convert hc' using 1; ring
  have hbound := Nat.mul_le_mul (Nat.mul_le_mul_left 96 (show B+1 ≤ 9*n by omega))
    (show w+1 ≤ 2*n by omega)
  have hterm : 96*(B+1)*(w+1) ≤ 1728*n^2 := by convert hbound using 1; ring
  have hsmall (i : ℕ) (hi : i ≤ 6) : n^i ≤ n^6 := Nat.pow_le_pow_right (by omega) hi
  have h₁ : n ≤ n^6 := by simpa using hsmall 1 (by decide)
  have h₂ := hsmall 2 (by decide)
  have h₃ := hsmall 3 (by decide)
  have h₄ : 2189*n^6 ≤ n^7 := by
    rw [show n^7 = n*n^6 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  change SortStartup.cost d (4*2^e) + SortStages.ticks (2+e) d w +
    (0+2*B*(((2+e)+d+1).choose 2)+4*d+96*(B+1)*(w+1)+7) ≤ n^7
  omega

end RAMTape.SitePost

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteWitness

open VPVNP.RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (terminal_unique)

variable {K Q : Type} [DecidableEq K]

/-- Extending a choice list changes neither the instruction sequence nor any stack,
and the added bits all survive into the returned suffix. -/
theorem append_choices {C : StackCode K Q} {n q choices s t rest out}
    (h : StackRuns (replay C) n (q,choices) s (t,rest) out) (xs : List Bool) :
    StackRuns (replay C) n (q,choices++xs) s (t,rest++xs) out := by
  let labels (z : Q × List Bool) := (z.1, z.2++xs)
  have lifted := h.lift id Function.injective_id labels s (target := replay C) (by
    rintro ⟨q,bs⟩ hc
    rw [replay, replay]
    cases row : C q with
    | choose l r =>
      cases bs with
      | nil => simp [replay,row] at hc
      | cons b tail => simp only [labels,List.cons_append,StackOp.rename]
    | _ => simp [labels,StackOp.rename,Function.comp_def])
  have eq (v : Stacks K) : installStacks id s v = v := funext fun u => installStacks_at Function.injective_id ..
  simpa only [labels,eq] using lifted

private theorem extension (u : Supply) (xs : List Bool) (hp : Prefix u xs) {n : ℕ} (hn : xs.length ≤ n) :
    xs ++ takeBits (drop u xs.length) (n-xs.length) = takeBits u n := by
  rw [← show takeBits u xs.length = xs from hp, prefix_length, ← prefix_add]
  congr 1; omega

/-- Successful or rejecting genuine halts reached on one infinite choice supply consume
the same finite prefix. The outputs, actual elapsed time and entire banks agree. -/
theorem prefix_unique {C : StackCode K Q} (supply : Supply) {x y : List Bool}
    (hx : Prefix supply x) (hy : Prefix supply y) {q s q₁ s₁ q₂ s₂ m n a b}
    (rx : StackRuns (replay C) m (q,x) s (q₁,[]) s₁)
    (ry : StackRuns (replay C) n (q,y) s (q₂,[]) s₂) (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) :
    x = y ∧ m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  let N := max x.length y.length
  let xx := takeBits (drop supply x.length) (N-x.length)
  let yy := takeBits (drop supply y.length) (N-y.length)
  have one := append_choices rx xx
  have two := append_choices ry yy
  rw [show x++xx = takeBits supply N from extension supply x hx (le_max_left ..)] at one
  rw [show y++yy = takeBits supply N from extension supply y hy (le_max_right ..)] at two
  have halt₁ : replay C (q₁, []++xx) = .halt a := by simp [replay, h₁, StackOp.rename]
  have halt₂ : replay C (q₂, []++yy) = .halt b := by simp [replay, h₂, StackOp.rename]
  obtain ⟨time, labels, bank⟩ := terminal_unique one two halt₁ halt₂
  obtain ⟨controls,suffix⟩ := Prod.mk.inj labels
  have hl := congrArg List.length suffix
  simp only [List.nil_append,xx,yy,prefix_length] at hl
  have len : x.length = y.length := by have h := le_max_left x.length y.length; have h' := le_max_right x.length y.length; dsimp [N] at hl; omega
  exact ⟨hx.symm.trans (len ▸ hy), time, controls, bank⟩

end TeamSiteWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Concatenating the exterior strings gives exactly the exterior part of
the evaluated symbolic input tape, in its original order. -/
theorem flatten_exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (pins : Fin d → Bool) :
    (exteriorRows u j links).flatten =
      (List.ofFn fun off : Fin (R * link) => (exteriorSlot u j off).read pins links) := by
  rw [RAMTape.SuccessorFields.raw_eq_flatten]
  simp only [exteriorRows, exteriorSlot, Equiv.symm_apply_apply, InputSlot.read]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSorting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary

attribute [local instance] portDecidableEq

variable {d e w : ℕ}

/-- The local stack clock, including the two canonicality checks, is eventually at most
`n^8` on every input. The first parameter is the padded block capacity and the second is
the total index width for the XOR comparators. -/
theorem siteBudget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : 2+e+d ≤ n) (hw : w ≤ n) : siteBudget d e w ≤ n^8 := by
  have hp := SitePost.budget_le hn hH hd hw
  have add : SitePost.budget d e w 2 = SitePost.budget d e w 0 + 2 := by
    unfold SitePost.budget; omega
  have hn7 : n ≤ n^7 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 7 by decide))
  have scale : 254*n^7 ≤ n^8 := by
    rw [show n^8 = n*n^7 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold siteBudget
  rw [add]
  omega

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- The generated prepared event agrees with the original RAM fetch and its advance.
The next processor instruction gets the suffix following the complete event spelling. -/
theorem decode_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (z : Next w p r) :
    decode P pub lib fuel s c supply = some z ↔
      (P.fetch pub (macros lib fuel) s).action = some z.event.action ∧
      (P.fetch pub (macros lib fuel) s).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ c.cap.val ∧ Prefix supply z.bits := by
  rw [decode, generate_iff, TeamOpcode.prepare_action]

/-- Every supplied stream has a finite local execution. The native private clock
is required only on word lists admitted by the processor's burst cap. -/
theorem exists_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (safe : c.Safe)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    ∃ es last fin verdict, Run P pub lib fuel s c supply es last fin verdict := by
  cases hg : exit P pub s c with
  | accepted => exact ⟨_,_,_,_,.accept hg⟩
  | reject => exact ⟨_,_,_,_,.rejectGuard hg⟩
  | handoff pc => obtain rfl := handoff_pc P pub s c pc hg; exact ⟨_,_,_,_,.handoff hg⟩
  | callback out =>
    obtain ⟨rfl, fits, _⟩ := callback_info P pub s c out hg
    cases hd : decode P pub lib fuel s c supply with
    | none => exact ⟨_,_,_,_,.rejectCallback hg hd (invalid_of_none P pub lib fuel s c supply hg hd bounded)⟩
    | some z =>
      obtain ⟨ha,_,_,_⟩ := (decode_iff ..).mp hd
      rw [opcodeBurst_eq P pub (macros lib fuel) s z.event.action ha] at fits
      have charged := c.charged_values z.event.action.extra safe fits
      obtain ⟨es,last,fin,v,tail⟩ := exists_run P pub lib fuel z.state (c.charge z.event.action.extra)
        (drop supply z.bits.length) charged.2.2.2 bounded
      exact ⟨_,last,fin,v,.cons hg hd fits tail⟩
termination_by c.block.val
decreasing_by
  rw [charged.1]
  have := fits.1
  omega

variable {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g}
  {fuel : ℕ} {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- The events before the terminal verdict form a genuine guarded signed RAM chunk. -/
theorem Run.chunk (run : Run P pub lib fuel s c supply es last fin verdict) :
    Chunk (P.fetch pub (macros lib fuel)) s c es last fin := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => exact .nil ..
  | cons _ decoded fits _ ih =>
    obtain ⟨ha,hn,hcap,_⟩ := (decode_iff ..).mp decoded
    exact .cons ha hn fits hcap ih

/-- The successful instruction history consumes exactly one finite initial segment.
The terminating refusal or failure consumes no additional choices. -/
theorem Run.prefix (run : Run P pub lib fuel s c supply es last fin verdict) :
    Prefix supply (chunkBits es) := by
  induction run with
  | accept | handoff | rejectGuard | rejectCallback => rfl
  | cons _ decoded _ _ ih =>
    exact (prefix_append ..).mpr ⟨((decode_iff ..).mp decoded).2.2.2,ih⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP BurstRAM RAMTape TeamTapeHandoff

variable {w p r k a : ℕ}

private theorem guarded (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (burst : q = opcodeBurst P s) :
    let result := TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap
    result.2 = expected P pub s c result.1 := by
  intro result
  cases h : decision c.block.val c.global.val q.val with
  | handoff | reject => simp [result,TeamLocalClock.Loop.afterGuard,h,expected,Window.bank]
  | execute =>
    simp only [result,TeamLocalClock.Loop.afterGuard,h,expected]
    funext u
    obtain ⟨persist,writes⟩ := prepared_clean P pub s
    cases u with
    | isa j => simp [TeamLocalClock.banks, Window.callbackBank, ISA.configBank,persist,writes]
    | meter j => simp [TeamLocalClock.banks, Window.callbackBank,Window.charge,burst]
    | stamp | copyScratch | maxBurst => rfl

private theorem bank_exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :
    outputBank P pub s c = expected P pub s c (exit P pub s c) := by
  have burst := kind_burst P s
  cases h : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [outputBank,exit,TeamLocalClock.Loop.result,h,expected,Window.bank]
  | ordinary =>
    exact (show (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).2 = _ by
      simpa only [outputBank,exit,TeamLocalClock.Loop.result,h] using guarded P pub s c 0 (by simpa only [h] using burst))
  | burst len =>
    by_cases cap : s.reg len ≤ c.cap
    · simpa only [outputBank,exit,TeamLocalClock.Loop.result,h,cap,↓reduceIte] using
        guarded P pub s c (s.reg len) (by simpa only [h] using burst)
    · simp [outputBank,exit,TeamLocalClock.Loop.result,h,cap,expected,Window.bank]

/-- Terminal acceptance, a refused handoff, and pre-instruction rejection each preserve
the complete architectural registers and both countdowns. -/
theorem noncallback_bank (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w)
    (terminal : ∀ out, exit P pub s c ≠ .callback out) :
    outputBank P pub s c = c.bank pub s := by
  rw [bank_exit]
  cases h : exit P pub s c with
  | accepted | reject | handoff => rfl
  | callback out => exact (terminal out h).elim

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyDeterminism
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel cap : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- A failed callback is independent of the infinite choices beyond the stopped trace. -/
theorem Invalid.generate_none {bank : PrivateRAM.LogConfig w p r} {out : TeamOpcode.Exit p r a}
    (reason : Invalid bank out) (sup : Supply) : generate lib fuel cap bank out sup = none := by
  cases reason with
  | nativeReject | nativeReturn => rfl
  | badAddress j addr len pc bad =>
    simp [generate,TeamOpcode.Exit.action, TeamRAM.Instr.action,Nat.not_le.mpr bad]

/-- Any other branch supply with the consumed spelling has the identical stopped execution. -/
theorem Run.on_prefix (h : Run P pub lib fuel s c supply es last fin verdict) (other : Supply)
    (hp : Prefix other (chunkBits es)) : Run P pub lib fuel s c other es last fin verdict := by
  induction h generalizing other with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t _ reason => exact .rejectCallback t (reason.generate_none other) reason
  | cons admitted decoded fits _ ih =>
    obtain ⟨this, rest⟩ := (prefix_append ..).mp hp
    obtain ⟨act,advance,cap,_⟩ := (decode_iff ..).mp decoded
    exact .cons admitted ((decode_iff ..).mpr ⟨act,advance,cap,this⟩) fits (ih _ rest)

/-- A supplied stream determines one event history, architectural endpoint, clock and verdict. -/
theorem Run.determined (first : Run P pub lib fuel s c supply es last fin verdict)
    {es' last' fin' verdict'} (other : Run P pub lib fuel s c supply es' last' fin' verdict') :
    es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' := by
  induction first generalizing es' last' fin' verdict' with
  | accept t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | handoff t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectGuard t =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | rejectCallback t f inv =>
    cases other <;> first | exact ⟨rfl,rfl,rfl,rfl⟩ | grind only
  | cons t hd fits run ih =>
    cases other with
    | accept | handoff | rejectGuard | rejectCallback => grind only
    | cons t' hd' fits' tail =>
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Equal complete physical choice spellings give equal native stopped traces even
when they are witnessed with different infinite extensions. -/
theorem Run.of_same_bits (first : Run P pub lib fuel s c supply es last fin verdict)
    {otherSupply es' last' fin' verdict'} (other : Run P pub lib fuel s c otherSupply es' last' fin' verdict')
    (bits : chunkBits es = chunkBits es') : es = es' ∧ last = last' ∧ fin = fin' ∧ verdict = verdict' :=
  (first.on_prefix otherSupply (bits ▸ other.prefix)).determined other

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteSupplyChunk
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ} {P : TeamOpcode.Program p r k a}
  {pub : Fin k → Word w} {lib : Fin a → Macro Q Γ m g} {fuel : ℕ}
  {s last : TeamOpcode.State w p r} {c fin : Window w} {supply : Supply}
  {es : List (TeamRAM.Event w)} {verdict : Verdict}

/-- Source action and countdown admission imply exactly the physical callback exit. -/
theorem admits_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (M : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w) (act : TeamTranscript.Action (Word w))
    (action : (P.fetch pub M s).action = some act) (cap : act.extra ≤ c.cap.val) (fits : c.Fits act.extra) :
    exit P pub s c = .callback (TeamOpcode.prepare P pub s).1 := by
  have charged : decision c.block.val c.global.val (opcodeBurst P s).val = .execute := by
    rw [opcodeBurst_eq P pub M s act action]
    exact (decision_execute_iff ..).mpr fits
  rw [exit, result_action P pub M s c act action cap, TeamLocalClock.Loop.afterGuard,charged]

/-- The terminal check on the remaining supply follows all complete event spellings. -/
theorem Run.stopped (h : Run P pub lib fuel s c supply es last fin verdict) :
    Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict := by
  induction h with
  | accept t => exact .accept t
  | handoff t => exact .handoff t
  | rejectGuard t => exact .rejectGuard t
  | rejectCallback t failed reason =>
    simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using
      Run.rejectCallback (lib := lib) (fuel := fuel) t failed reason
  | @cons s c sup z es last fin verdict _ _ _ _ ih =>
    rw [drop_drop] at ih
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits] using ih

/-- Replay a locally valid chunk on any supply spelling all its events, with the
verified terminal check on the unread suffix. No extra RAM word guess is introduced. -/
theorem of_chunk (h : Chunk (P.fetch pub (macros lib fuel)) s c es last fin)
    (hp : Prefix supply (chunkBits es))
    (endRun : Run P pub lib fuel last fin (drop supply (chunkBits es).length) [] last fin verdict) :
    Run P pub lib fuel s c supply es last fin verdict := by
  induction h generalizing supply with
  | nil => simpa only [chunkBits,List.flatMap_nil,List.length_nil,drop_zero] using endRun
  | @cons s c e next es last fin action advance fits cap _ ih =>
    let z : Next w p r := ⟨e,next⟩
    obtain ⟨he,ht⟩ := (prefix_append supply z.bits (chunkBits es)).mp hp
    refine .cons (admits_action P pub _ s c _ action cap fits) ((decode_iff ..).mpr ⟨action,advance,cap,he⟩)
      fits (ih ht ?_)
    rw [drop_drop]
    simpa only [chunkBits,List.flatMap_cons,List.length_append,Next.bits,eventBits,z] using endRun

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP Filter

theorem step_le_ticks (w m g fuel q : ℕ) :
    instructionBudget w m g fuel q ≤ (1+q)*tickBudget w m g fuel := by
  unfold tickBudget instructionBudget eventBudget
  ring_nf
  omega

/-- Total elementary cost follows from the same sum of `1+q` that is checked
by the real instruction clock. No separate bound on the number of probes is needed. -/
theorem chunk_le_ticks {w : ℕ} (m g fuel : ℕ) (es : List (TeamRAM.Event w)) :
    chunkBudget w m g fuel es ≤ TeamTapeHandoff.cost es * tickBudget w m g fuel := by
  induction es with
  | nil => simp [TeamTapeHandoff.cost,RAMBuckets.cost]
  | cons e es ih =>
    rw [chunkBudget_cons,show TeamTapeHandoff.cost (e::es) = 1+e.action.extra+TeamTapeHandoff.cost es from rfl,
      Nat.add_mul]
    exact Nat.add_le_add (step_le_ticks ..) ih

private theorem tick_budget_le {w n fuel : ℕ} (m g : ℕ) (hn : 1 ≤ n) (hw : w ≤ n) (hf : fuel ≤ n^25+1) :
    tickBudget w m g fuel ≤ coefficient m g * n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have le1 : w+1 ≤ 2*n := by omega
  have le2 : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow, Nat.reducePow] using Nat.pow_le_pow_left le1 2
  have h₁ : 1050*(w+1)^2 ≤ 4200*n^25 := by
    calc _ ≤ 1050*(4*n^2) := Nat.mul_le_mul_left _ le2
         _ ≤ 1050*(4*n^25) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
         _ = _ := by ring
  have h₂ : 1200*(w+1) ≤ 2400*n^25 := by omega
  have h₃ : (fuel+1)*(3*(m*g)+2) ≤ (3*n^25)*(3*(m*g)+2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₄ : (2*g+4)*w ≤ (2*g+4)*n^25 := Nat.mul_le_mul_left _ (hw.trans lin)
  have h₅ : 2*(m*g)+20 ≤ (2*(m*g)+20)*n^25 := Nat.le_mul_of_pos_right _ (by omega)
  unfold tickBudget instructionBudget eventBudget coefficient
  simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

private theorem close_le {w n : ℕ} (hn : 1 ≤ n) (hw : w ≤ n) : closeBudget w ≤ 4500*n^25 := by
  have one : 1 ≤ n^25 := one_le_pow₀ hn
  have lin : n ≤ n^25 := Nat.le_self_pow (by decide) n
  have sq : n^2 ≤ n^25 := Nat.pow_le_pow_right hn (by decide)
  have lin' : w+1 ≤ 2*n := by omega
  have sq' : (w+1)^2 ≤ 4*n^2 := by simpa only [mul_pow,Nat.reducePow] using Nat.pow_le_pow_left lin' 2
  unfold closeBudget TeamBurstCallback.rejectCost
  omega

/-- Every admitted local path, including its terminal fetch, fits a fixed multiple
of the twenty-sixth power of the input length. A private native step bound of
`n^25` may use `n^25+1` clock checks to include the final halt. -/
theorem chunk_budget_le {w n fuel : ℕ} (m g : ℕ) (es : List (TeamRAM.Event w)) (hn : 1 ≤ n)
    (hw : w ≤ n) (hf : fuel ≤ n^25+1) (logical : TeamTapeHandoff.cost es ≤ n) :
    chunkBudget w m g fuel es + closeBudget w ≤ (coefficient m g+4500)*n^26 := by
  have h := (chunk_le_ticks m g fuel es).trans (Nat.mul_le_mul logical (tick_budget_le m g hn hw hf))
  have close := (close_le hn hw).trans (Nat.mul_le_mul_left 4500 (Nat.pow_le_pow_right hn (by decide : 25 ≤ 26)))
  calc
    _ ≤ n * (coefficient m g*n^25) + 4500*n^26 := Nat.add_le_add h close
    _ = _ := by ring

/-- The width, events, native clock, and all choices may vary with the site. Only
the fixed tape architecture contributes to the threshold for the physical bound. -/
theorem eventually_chunk_budget (m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w fuel : ℕ} (es : List (TeamRAM.Event w)), w ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n → chunkBudget w m g fuel es + closeBudget w ≤ n^27 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (coefficient m g+4500)] with n hn hc
  intro w fuel es hw hf bound
  calc
    _ ≤ (coefficient m g+4500)*n^26 := chunk_budget_le m g es hn hw hf bound
    _ ≤ n*n^26 := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointReject
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Redirect the explicit reject label, or retain an internal rejecting callback halt.
A verified zero-weight close is excluded by its observable close label. -/
theorem loop_terminal (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (q : TeamSite.Loop.Label P Q m g) (h : TeamSite.Loop.code P lib q = .halt false)
    (bad : ∀ sg live, q ≠ .close sg live) (base : Stacks (Port r k (m*g))) (bits : List Bool) :
    ∃ t ≤ 1, ∃ z, StackRuns (replay (code P lib)) t (.loop last q,bits) base (z,bits) base ∧
      code P lib z = .halt false ∧ ∀ sg, z ≠ .done sg := by
  by_cases reject : q = .reject
  · subst q
    exact ⟨1,le_rfl,.invalid,loop_reject P lib last base bits,rfl,fun _ he => by contradiction⟩
  · refine ⟨0,Nat.zero_le _,.loop last q,.nil ..,?_,fun _ he => by contradiction⟩
    have row : code P lib (.loop last q) = (TeamSite.Loop.code P lib q).rename Port.site (Label.loop last) := by
      cases q with
      | reject => contradiction
      | close sg live => exact False.elim (bad sg live rfl)
      | _ => rfl
    rw [row,h]; rfl

/-- Decode the actual live incoming frame, replay the complete rejecting instruction
prefix and retain exactly its unused choices. The terminal is distinct from every
successful finish, including a zero-weight private return. -/
theorem live_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start : TeamOpcode.State w p r)
    (H limit elapsed max : Word w) (safe : elapsed ≤ limit) (suffix script rest : List Bool)
    (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (steps : ℕ) (q : TeamSite.Loop.Label P Q m g) (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc),script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max)) (q,rest) final)
    (halt : TeamSite.Loop.code P lib q = .halt false) (bad : ∀ sg live, q ≠ .close sg live) :
    ∃ t ≤ Startup.budget r w + 1 + steps + 1, ∃ z out, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),script) base (z,rest) out ∧ code P lib z = .halt false ∧
      (∀ sg, z ≠ .done sg) ∧ ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t,ht,first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl, afterStartup, Startup.remaining,
    hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  obtain ⟨u,hu,z,hr,hz,distinct⟩ := loop_terminal P lib last q halt bad (installStacks Port.site mid final) rest
  exact ⟨t+steps+u,by omega,z,_,(first.trans body).trans hr,hz,distinct,
    fun i => installStacks_at (fun _ _ he => Port.site.inj he) mid final i⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- The complete signed input word splits into the actual parser initialization segment,
interior bits and canonical trailing zero padding. -/
theorem Wiring.word_processorFields (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    List.ofFn (G.word pin ext int u j) =
      (G.processorFields u pin ext ibase hbase starbase).row j ++
        List.ofFn (fun i => (G.interior j i).elim false int) ++
        List.replicate (n-(2*(G.program.length+t) + R*link + inner)) false := by
  calc
    _ = G.input pin ext int u j := G.read_bits pin ext (fun _ => int) u j
    _ = _ := ?_
  have he := flatten_exteriorRows u j (assignments ext (fun _ (_ : Edge) => false)) pin
  change (exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))).flatten =
    List.ofFn (OAI.Computability.BorderVNP.TeamContraction.exteriorBit ext u j) at he
  simp only [Wiring.input, ProcessorFields.row, Wiring.processorFields, TeamTapeInput.inputData,
    List.append_assoc]
  rw [← he]
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

variable {R r a inner : ℕ} {Edge : Type}

/-- Public row starts coincide with the processor-stride addresses used in the RAM. -/
theorem processor_rowStart {L : RoutingISA.Pins.Layout} (F : RoutingISA.Pins.ProcessorFields L)
    (i : Fin L.processors) : TeamTapeInputEmit.rowStart F.row i = i.val * L.stride := by
  let rows := (List.ofFn F.row).take i.val
  have widths : rows.map List.length = rows.map (fun _ => L.stride) := by
    apply List.map_congr_left
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hrow)
    exact F.row_length j
  change rows.flatten.length = _
  rw [List.length_flatten, widths, List.map_const']
  simp [rows]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyExits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamLocalClock

variable {w p r k a teams : ℕ}

/-- The charged schedule supplies a certificate for each independent physical exit. -/
theorem ChargedRows.endpoints {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)} (hs : ChargedRows P pub lib H limit cap f rows fs) :
    EndpointRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact hs
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim hs
    | cons out tail =>
      refine ⟨?_, ih hs.2⟩
      cases f with
      | accepted => exact hs.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,exit,hframe⟩ := hs.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        cases hh : rest.flatten with
        | nil => exact Or.inl (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)
        | cons => exact Or.inr (by simpa [chunkExit, chunkMode, hh, Finish.frame] using And.intro exit hframe)

/-- Independent physical endpoints plus the final accepted-halt requirement recover the
charged schedule. In particular a live handoff cannot precede a completely empty suffix
of accepted processors: that would require the exact same PC to be both accepting and
denied by the clock guard. -/
theorem EndpointRows.charged {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {f : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap f rows fs) (fits : p ≤ 2^w)
    (last : ∀ out, fs.getLast? = some out → out.halted = true) :
    ChargedRows P pub lib H limit cap f rows fs := by
  induction rows generalizing f fs with
  | nil => exact physical
  | cons es rest ih =>
    cases fs with
    | nil => exact False.elim physical
    | cons out tail =>
      have lastTail (x) (hx : tail.getLast? = some x) : x.halted = true := by
        apply last x
        cases tail with
        | nil => simp at hx
        | cons y ys => simpa only [List.getLast?_cons_cons] using hx
      have checked := ih physical.2 lastTail
      refine ⟨?_,checked⟩
      cases f with
      | accepted => exact physical.1
      | live word regs elapsed =>
        obtain ⟨ht,pc,z,fin,hw,run,hend⟩ := physical.1
        refine ⟨ht,pc,z,fin,hw,run,?_⟩
        rcases hend with ⟨exit,rfl⟩ | ⟨exit,rfl⟩
        · simp [chunkExit, chunkMode, checked.empty_halted, Finish.frame, exit]
        · have future : rest.flatten ≠ [] := by
            by_cases hr : rest = []
            · subst rest
              have ht0 : tail = [] := checked
              subst tail
              have := last (.live (packed w z.pc.val) z.reg fin.elapsed) rfl
              contradiction
            · intro flat
              have h := checked.local_live fits hr
              rw [flat] at h
              have halt := (accept_iff P pub lib z).mp h
              simp [TeamLocalClock.Loop.result, halt] at exit
          cases hh : rest.flatten with
          | nil => contradiction
          | cons => simp [chunkExit, chunkMode, Finish.frame, exit]

/-- A physically checked complete array starting at the prescribed registers recovers
the native locally accepting sequence without any assumed validity of a future path. -/
theorem EndpointRows.local_initial {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {s : TeamOpcode.State w p r}
    {rows : List (List (TeamRAM.Event w))} {fs : List (Frame w r)}
    (physical : EndpointRows P pub lib H limit cap (initial (packed w s.pc.val) s.reg) rows fs)
    (fits : p ≤ 2^w) (ne : rows ≠ []) (last : ∀ f, fs.getLast? = some f → f.halted = true) :
    TeamRAM.Local (P.fetch pub lib) s rows.flatten :=
  (physical.charged fits last).local_initial fits ne

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyEndpointBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape TeamRAM TeamSite TeamTapeHandoff
open BurstRAM (Word)
variable {Q Γ : Type} {w p r k a m g d : ℕ}

/-- An admitted chunk checked the true read length at every instruction. -/
theorem chunk_bursts {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)} (run : Chunk P s c es z fin) :
    ∀ e ∈ es, e.action.extra ≤ c.cap.val := by
  induction run with
  | nil => simp
  | cons _ _ _ hb _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact hb
    · exact ih _ ht

/-- The cap survives all genuine physical handoffs and is checked on every real event. -/
theorem endpoint_bursts {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap : Word w} {f : Frame w r} {rows : List (List (Event w))} {fs : List (Frame w r)}
    (h : EndpointRows P pub lib H limit cap f rows fs) :
    ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val := by
  induction rows generalizing f fs with
  | nil => simp
  | cons es rows ih =>
    cases fs with
    | nil => exact False.elim h
    | cons out fs =>
      intro e he
      rcases List.mem_append.mp he with head | tail
      · have one := h.1
        cases f with
        | accepted elapsed => obtain ⟨rfl,_,_⟩ := one; contradiction
        | live word regs elapsed =>
          obtain ⟨_,pc,z,fin,_,run,_⟩ := one
          exact chunk_bursts run e head
      · exact ih h.2 _ tail

private theorem native_choices {T : TeamPrivateTape.Table Q d} {n state tapes bits result u}
    (run : TeamPrivateFragment.Run T n state tapes bits result u) : bits.length ≤ n := by
  induction run with
  | stop => simp
  | one _ _ ih => omega
  | two _ _ _ ih => simpa using ih

private theorem at_exit (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bs : List Bool) (vs : List (Word w))
    {st : TeamOpcode.State w p r} {sg : Sign}
    (go : (out.action (TeamSiteEvents.macros lib fuel) bank).advance bs vs = some (st,sg)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | sign b pc => cases bs <;> cases vs <;> first | contradiction | simp
  | native cb =>
    cases cb <;> cases bs with
    | nil => simp
    | cons b bs => cases bs <;> cases vs <;> first | exact le_max_left _ _ | contradiction
  | call j addr len pc =>
    change (if vs.length = (bank.reg len).val then
      ((lib j).eval fuel vs bs).map (fun x => ((⟨pc,bank.reg⟩ : TeamOpcode.State w p r),x)) else none) = some _ at go
    split at go <;> try contradiction
    obtain ⟨out,he,_⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨n,hn,_,_,run,_⟩ := ((lib j).eval_iff ..).mp he
    exact (native_choices run).trans ((show n ≤ fuel-1 by omega).trans (le_max_right _ _))

/-- The actual native clock bounds the exact choice tape of every ordinary or private
instruction on every locally replayed path. -/
theorem local_choice_bounds_pred (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,next,go,rest⟩ := path
    intro f hf
    rcases List.mem_cons.mp hf with rfl | ht
    · rw [← TeamOpcode.prepare_action] at go
      exact at_exit lib fuel _ _ _ _ go
    · exact ih rest _ ht

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWiresSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape RAMSerialization RAMBoundary
open TeamTapeSorting (Fields embedFields incoming outgoing)
open TeamTapeInputRoute (comparisonSize comparisonBits rowBits)
open RAMTape.Boundary (recordBytes)

variable {d e W : ℕ}

private theorem recordBytes_raw (s : Fin 5 → Word W) :
    recordBytes s = List.ofFn (arrayBits 5 W s) := by
  have h := (SuccessorFields.raw_eq_flatten_words (arrayBits 5 W s)).symm
  simpa only [Boundary.recordBytes,Boundary.recordWords,Equiv.symm_apply_apply] using h

private theorem zeros_at (i : Fin (5*W)) : arrayBits 5 W (fun _ => 0) i = false := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [arrayBits_at,wordBits_zero]

private theorem boundary_read (f : SortEdge d e W → Bool) (before : Bool) (v : Word d) :
    List.ofFn (fun j => (boundarySlot before v j).elim false f) =
      recordBytes (if before then incoming (sortEquiv f) v else outgoing (sortEquiv f) v) := by
  rw [recordBytes_raw]
  apply congrArg List.ofFn
  funext i
  cases before
  · by_cases h : v.val+1 < 2^d
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,sortEquiv]
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,zeros_at]
  · by_cases h : 0 < v.val
    · simp [boundarySlot,incoming,h,sortEquiv]
    · simp [boundarySlot,incoming,h,zeros_at]

private theorem comparison_at (f : SortEdge d e W → Bool) (v : Word d) (i : Fin (comparisonSize d e W)) :
    (comparisonSlot v i).elim false f = incidentBits (embedFields (sortEquiv f)) v (incidentIndex i) := by
  generalize hk : (offset d (2^e) W).symm (incidentIndex i) = k
  have he : offset d (2^e) W k = incidentIndex i := by rw [← hk,Equiv.apply_symm_apply]
  unfold comparisonSlot
  rw [hk,← he,incidentBits_offset]
  rcases k with ⟨dir,j⟩ | ⟨l,dir,j⟩
  · have hval := congrArg Fin.val he
    rw [offset_successor] at hval
    change 8*W*dir.val+j.val = 16*W+i.val at hval
    have hj := j.isLt
    fin_cases dir <;> simp only [Nat.mul_zero,Nat.mul_one] at hval <;> omega
  · fin_cases dir
    · exact (incident_send (embedFields (sortEquiv f)) (.inr (l,v,j))).symm
    · exact (incident_receive_sort (embedFields (sortEquiv f)) l v j).symm

private theorem comparisons_read (f : SortEdge d e W → Bool) (v : Word d) :
    List.ofFn (fun i => (comparisonSlot v i).elim false f) = comparisonBits (sortEquiv f) v := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < comparisonSize d e W := by simpa using hi
    simp only [List.getElem_ofFn,comparisonBits,List.getElem_drop]
    exact comparison_at f v ⟨i,hi'⟩

/-- Real boundary fields and raw comparator messages are recovered from one assignment
of the actual physical wires. -/
theorem sortSlots_read (f : SortEdge d e W → Bool) (v : Word d) :
    (sortSlots v).map (fun k => k.elim false f) = rowBits (sortEquiv f) v := by
  simp only [sortSlots,List.map_append,List.map_ofFn,Function.comp_def,rowBits]
  rw [boundary_read f true v,boundary_read f false v,comparisons_read]
  rfl

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Conversely every complete guarded native chunk has its own exact physical close
witness at the specified weight, including a valid weight-zero chunk. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p))
    (closed : Closed P pub last fin live) (sg : Option Bool) (rs : List (WordRecord (w+1)))
    (base : Stacks (Port r k (m*g))) (suffix : List Bool) (safe : c.Safe)
    (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) n (.clock sg (.enter s.pc),chunkBits es++suffix) base
        (.close (chunkSign sg es) live,suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  let u := extend (chunkBits es)
  have hp : Prefix u (chunkBits es) := prefix_extend _
  rcases closed with ⟨rfl,endGuard⟩ | ⟨rfl,endGuard⟩
  · have run := of_chunk chunk hp (Run.accept endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) none from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩
  · have run := of_chunk chunk hp (Run.handoff endGuard)
    obtain ⟨t,q,b,ht,body,outcome,good⟩ := run.replay P pub lib fuel sg rs base suffix safe clock work space
    rw [show q = .close (chunkSign sg es) (some last.pc) from outcome] at body
    exact ⟨t,b,ht,body,good (by decide)⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

variable {R r a inner : ℕ} {Edge : Type}

/-- With every workspace stack empty, the real fixed entry table turns the site's
signed input word into its globally addressed record buffer and retains its actual
interior link bits and remaining literal advice. -/
theorem entryWiring_start_full (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w start) ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad ∧
        out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
        out (.inr .bucket) = List.replicate H true := by
  intro G fields data route start pad room cap
  let width := entryLiteral p w n a
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,entryWiring,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    change 2*width+R*link+inner ≤ n at fit
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(Entry.setupBits w n start H ++ List.ofFn (free u j)).length = width := by
    simp [width,entryLiteral,cutWidth,length_setupBits,Nat.add_assoc]
  have run := Entry.runs hw p n width start H (List.ofFn (free u j)) (fields.pins j) route (fields.exterior j) hH hc hs
  have hdata : data = TeamTapeInput.inputData
      (programPrefix p ++ parameters (digits n (2*width+R*link)) (digits n inner) ++
        (Entry.setupBits w n start H ++ List.ofFn (free u j))) (fields.exterior j) (fields.pins j) := by
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, ofFn_entryTail, List.append_assoc]
    rfl
  dsimp only at run
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega,←hdata] at run
  obtain ⟨k,out,hk,read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩ := run room cap
  have raw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = data ++ route ++ pad at raw
  exact ⟨k,out,hk,raw ▸ read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWires
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape TeamTapeInputRoute
open TeamTapeSorting (Fields)

variable {r k w e W : ℕ}

private theorem frames_read (f : Edge r k w e W → Bool) (receive : Bool) (j : Fin r) :
    (frameSlots receive j).map (fun i => i.elim false f) = frameInput (edgeEquiv f).1 receive j := by
  cases h : frameIndex receive j <;> simp [frameSlots,frameInput,h,List.map_ofFn,Function.comp_def]
  rfl

private theorem frameSlots_le (receive : Bool) (j : Fin r) :
    (frameSlots receive j : List (Option (Edge r k w e W))).length ≤ frameWidth k w := by
  cases h : frameIndex receive j <;> simp [frameSlots,h]

/-- Both endpoint payloads and at most two virtual routing chunks fit the declared
fixed-width interior field. -/
theorem activeSlots_le (j : Fin r) :
    (activeSlots j : List (Option (Edge r k w e W))).length ≤ innerWidth r k w e W := by
  have h₁ := frameSlots_le (k := k) (w := w) (e := e) (W := W) true j
  have h₂ := frameSlots_le (k := k) (w := w) (e := e) (W := W) false j
  cases h : secondary j <;> simp only [activeSlots,List.length_append,List.length_map,h,
    Option.elim_none,Option.elim_some,List.length_nil,sortSlots_length,innerWidth] <;> omega

private theorem ownerList (j : Fin r) : List.ofFn (ownerSlots (k := k) (w := w) (e := e) (W := W) j) =
    activeSlots j ++ List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) none := by
  have h := activeSlots_le (k := k) (w := w) (e := e) (W := W) j
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate]; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases hx : i < (activeSlots j : List (Option (Edge r k w e W))).length
    · rw [List.getElem_append_left hx]
      simp [ownerSlots,List.getElem?_eq_getElem hx]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate]
      simp [ownerSlots,List.getElem?_eq_none (Nat.le_of_not_gt hx)]

private theorem sortRead (f : Edge r k w e W → Bool) (v : Word (Nat.clog 2 r)) :
    (sortSlots v).map (fun i : Option (SortEdge (Nat.clog 2 r) e W) => (i.map Sum.inr).elim false f) =
      rowBits (edgeEquiv f).2 v := by
  have he (i : Option (SortEdge (Nat.clog 2 r) e W)) :
      (i.map Sum.inr).elim false f = i.elim false (fun z => f (.inr z)) := by cases i <;> rfl
  simp only [he]
  exact sortSlots_read (fun z => f (.inr z)) v

/-- Exact bits consumed by the handoff and sorting parsers, including the common
trailing zero-clamp padding. Interior variables are never used to supply these clamps. -/
theorem ownerSlots_read (f : Edge r k w e W → Bool) (j : Fin r) :
    List.ofFn (fun i => (ownerSlots j i).elim false f) =
      frameInput (edgeEquiv f).1 true j ++ frameInput (edgeEquiv f).1 false j ++
      ownerBits (edgeEquiv f).2 (primary j) (secondary j) ++
      List.replicate (innerWidth r k w e W - (activeSlots j : List (Option (Edge r k w e W))).length) false := by
  change List.ofFn ((fun i : Option (Edge r k w e W) => i.elim false f) ∘ ownerSlots j) = _
  rw [← List.map_ofFn,ownerList,List.map_append,List.map_replicate]
  cases h : secondary j <;> simp only [activeSlots,List.map_append,List.map_map,Function.comp_def,frames_read,
    h,Option.elim_some,Option.elim_none,sortRead,ownerBits,List.append_nil]

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWireScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open TeamScales TeamTapeInputRoute Filter

private theorem index_width {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Nat.clog 2 r+1 ≤ logWidth r n := by
  have hd : Nat.clog 2 (2*r) = Nat.clog 2 r+1 := by
    rw [Nat.clog_of_two_le (by decide) (by omega),show (2*r+2-1)/2 = r by omega]
  rw [← hd]
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  exact Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hn))

/-- All register-frame, comparator and boundary bits counted at their true physical
width, including the actual global zero clamps. -/
theorem innerWidth_bound {r n H : ℕ} (hr : 0 < r) (hn : 0 < n) (hH : 0 < H) (k D : ℕ) :
    let B := logWidth r n ^ D
    innerWidth r k B (sortExponent H) (B+1) ≤ (2*k+686)*H*logWidth r n^(D+2) := by
  intro B
  let L := logWidth r n
  let V := H*B*L^2
  have hd := index_width hr hn
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hB : 1 ≤ B := Nat.one_le_pow _ _ hL
  have hsq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hb : B ≤ V := (Nat.le_mul_of_pos_left _ hH).trans (Nat.le_mul_of_pos_right _ hsq)
  have hp : 2^sortExponent H ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have choose : (Nat.clog 2 r+1).choose 2 ≤ L^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hd (by dsimp [L]; omega))
  have hs : comparisonSize (Nat.clog 2 r) (sortExponent H) (B+1) ≤ 320*V := by
    calc
      _ ≤ 40*(4*H)*(2*B)*L^2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)) choose
      _ = _ := by unfold V; ring
  have hf : frameWidth k B ≤ (k+3)*V := by
    change 1+(k+2)*B ≤ (k+3)*V
    rw [show (k+3)*V = (k+2)*V+V by ring]
    have hmul := Nat.mul_le_mul_left (k+2) hb
    omega
  have he : (2*k+686)*H*logWidth r n^(D+2) = (2*k+686)*V := by
    unfold V B L; rw [pow_add]; ring
  rw [he]
  unfold innerWidth
  rw [show (2*k+686)*V = 2*((k+3)*V)+680*V by ring]
  omega

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency

variable {r k w : ℕ} {A : Type*}

private theorem readCanonical_bits (f : Frame w k) : readCanonical f.bits = f := by
  classical
  unfold readCanonical
  have h : ∃ g : Frame w k, g.bits = f.bits := ⟨f,rfl⟩
  rw [dite_eq_left h]
  exact Frame.bits_injective h.choose_spec

private theorem adjacent_bits (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (i j : Fin r) (h : j.val=i.val+1) :
    frameInput raw false i = frameInput raw true j := by
  have hi : i.val+1 < r := h ▸ j.isLt
  have eq : frameIndex false i = frameIndex true j := by
    simp [frameIndex,hi,h]
  simp only [frameInput, eq]

/-- Traversing accepted rows constructs all native chunks and typed outputs in order,
as well as the exact physical frame checks and final accepted status. The row predicate
may also retain its emitted records, local sorting verdict, choice bits and sign. -/
theorem collect (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (R : Fin r → Frame w k → A → Frame w k → Prop)
    (row : ∀ j f, Reads raw first j f → ∃ a g, R j f a g ∧ Writes raw j g) :
    ∃ payload : Fin r → A, ∃ input output : Fin r → Frame w k,
      FrameChecks raw first input output ∧
      (∀ j, R j (input j) (payload j) (output j)) ∧ ∀ j, j.val+1=r → (output j).halted=true := by
  let input := inputFrame raw first
  have validN (n : ℕ) : ∀ h : n < r, Reads raw first ⟨n,h⟩ (input ⟨n,h⟩) := by
    induction n with
    | zero => intro h; simp [Reads,input,inputFrame]
    | succ n ih =>
      intro h
      let i : Fin r := ⟨n,by omega⟩
      let j : Fin r := ⟨n+1,h⟩
      obtain ⟨a,g,_,sent⟩ := row i _ (ih i.isLt)
      have hs : g.bits = frameInput raw false i := by simpa only [Writes,show i.val+1<r from h,ite_true] using sent
      have incoming := hs.trans (adjacent_bits raw i j rfl)
      change Reads raw first j (input j)
      simp only [Reads,input,inputFrame,show j.val≠0 from Nat.succ_ne_zero n,ite_false,← incoming,readCanonical_bits]
  choose dat output certified sent using fun j => row j (input j) (validN j.val j.isLt)
  refine ⟨dat,input,output,⟨?_,?_,?_⟩,certified,?_⟩
  · intro j h; simp [input,inputFrame,h]
  · intro j h; simpa [Reads,Nat.ne_of_gt h] using validN j.val j.isLt
  · intro j h; simpa [Writes,h] using sent j
  · intro j h; simpa [Writes,h] using sent j

/-- An already validated array passes the same per-site predecessor and output tests. -/
theorem frame_conditions (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (ins outs : Fin r → Frame w k) (frames : FrameChecks raw first ins outs)
    (final : ∀ j, j.val+1=r → (outs j).halted=true) (j : Fin r) :
    Reads raw first j (ins j) ∧ Writes raw j (outs j) := by
  constructor
  · by_cases hj : j.val=0
    · simpa [Reads,hj] using frames.initial j hj
    · simpa [Reads,hj] using frames.received j (Nat.pos_of_ne_zero hj)
  · by_cases hj : j.val+1<r
    · simpa [Writes,hj] using frames.sent j hj
    · simpa [Writes,hj] using final j (by have := j.isLt; omega)

/-- For one physical assignment the canonical incoming frames agree regardless of the
path witnesses used to reconstruct them. -/
theorem same_inputs {raw : Fin (r-1) → Fin (frameWidth k w) → Bool} {first : Frame w k}
    {i₁ o₁ i₂ o₂ : Fin r → Frame w k} (a : FrameChecks raw first i₁ o₁) (b : FrameChecks raw first i₂ o₂) :
    i₁ = i₂ := by
  funext j
  by_cases h : j.val=0
  · exact (a.initial j h).trans (b.initial j h).symm
  · exact Frame.bits_injective ((a.received j (Nat.pos_of_ne_zero h)).trans (b.received j (Nat.pos_of_ne_zero h)).symm)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- Replacing the buffer by its physical alias preserves distinct work locations. -/
theorem site_injective : Function.Injective (site (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamSite.Port r k d := match p with
    | .route (.inr (.entry (.inr (.emit (.buffer i))))) => TeamSite.probe (.buffer i)
    | .work i => i
    | _ => .high
  apply Function.LeftInverse.injective (g := back)
  rintro (i|i|i|_|_|i) <;> first | rfl | (cases i <;> first | rfl | (rename_i j; cases j <;> rfl))

/-- The physical decoder has exactly one destination per fixed public register. -/
theorem publicPort_injective : Function.Injective (publicPort (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamPublicStartup.Port (k+8) := match p with
    | .route (.inr (.entry q)) => .inl q
    | .width => .inr .width
    | .tmp => .inr .tmp
    | .work (.clock q) => (backHeader q).elim (.inr .input) (fun i => .inr (.pub i))
    | _ => .inr .input
  apply Function.LeftInverse.injective (g := back)
  rintro (p | p)
  · rfl
  · cases p with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [publicPort,paramPort,Fin.append,clockPort,back,backHeader]
      · fin_cases j <;> simp [publicPort,paramPort,Fin.append,headerPort,clockPort,back,backHeader]
    | _ => rfl

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteLayoutFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

local notation "P" => Port r k d

private theorem marks_runs (n : ℕ) (s : Stacks P) (ht : s .tmp = []) :
    (marks n).Runs (n*(5*(s .width).length+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+n*(s .width).length) true ++ s .frameWidth)) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_one, List.singleton_append]
    exact .cons (.push rfl) (.nil ..)
  | succ n ih =>
    let L := (s .width).length
    let mid := Function.update s .frameWidth (List.replicate L true ++ s .frameWidth)
    have h₁ : (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run (.tmp : P) .frameWidth (fun _ => true)
        (show (Port.width : P) ≠ .tmp by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) s ht
    have h₂ := ih mid (by simpa [mid] using ht)
    change (marks n).Runs (n*(5*L+2)+1) mid
      (Function.update mid .frameWidth (List.replicate (1+n*L) true ++ mid .frameWidth)) at h₂
    change (marks (n+1)).Runs ((n+1)*(5*L+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+(n+1)*L) true ++ s .frameWidth))
    rw [show (n+1)*(5*L+2)+1 = (5*L+2)+(n*(5*L+2)+1) by ring,
      show 1+(n+1)*L = (1+n*L)+L by ring, List.replicate_add, List.append_assoc]
    simpa only [marks,mid,Function.update_idem,Function.update_self] using h₁.followedBy h₂

/-- The constructor uses one marker per tag or word bit, independent of all frame values. -/
theorem frameMarks_runs (s : Stacks P) (hw : (s .width).length = w)
    (hs : s .frameWidth = []) (ht : s .tmp = []) :
    frameMarks.Runs ((r+2)*(5*w+2)+1) s
      (Function.update s .frameWidth (List.replicate (frameSize r w) true)) := by
  simpa only [frameMarks,frameSize,hw,hs,List.append_nil] using marks_runs (r+2) s ht

private theorem wordPorts_injective (f : FrameSource) : Function.Injective (wordPorts (r := r) (k := k) (d := d) f) := by
  intro i j h; cases f <;> cases i <;> cases j <;> simp_all [wordPorts,FrameSource.source,FrameSource.dest]

/-- The extracted frame preserves every bit, including invalid payloads, and the route
stream now begins with the next field. -/
theorem takeFrame_runs (f : FrameSource) (s : Stacks P) (data tail : List Bool)
    (hin : s f.source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s f.dest = []) :
    (takeFrame f).Runs (6*data.length+2) s
      (Function.update (Function.update s f.source tail) f.dest data) := by
  let small := s ∘ wordPorts f
  unfold takeFrame
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective f)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done)) (entry := .collect)
    (exit := .done) rfl rfl (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro q
    cases f <;> cases q <;> simp_all [small,wordPorts,FrameSource.source,FrameSource.dest]
  · intro p h
    have hi := Ne.symm (h .input)
    have ho := Ne.symm (h .out)
    simp only [wordPorts] at hi ho
    simp [hi,ho]

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d : ℕ}

/-- Frame scratch and RAM ports are all distinct after the processor installation. -/
theorem endpoint_injective : Function.Injective (endpoint (r := r) (k := k) (d := d)) := by
  intro i j h
  cases i with
  | site i =>
    cases j with
    | site j => exact congrArg _ (site_injective h)
    | _ =>
      cases i <;> first | contradiction | (rename_i u; cases u <;> first | contradiction |
        (rename_i v; cases v <;> contradiction))
  | _ =>
    cases j <;> first | rfl | contradiction | (rename_i i; cases i <;> first | contradiction |
      (rename_i u; cases u <;> first | contradiction | (rename_i v; cases v <;> contradiction)))

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem wordEqWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false := by
  intro G F
  have h := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = F.row j ++
    List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) ++ _ at h
  rw [Wires.ownerSlots_read] at h
  exact h

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entryReadyWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true := by
  intro G F data stride base pad more room cap
  have result := entryWiring_start_full physical (S.siteBits P n e)
    Wires.ownerSlots d link n (w+1) (2^e) (by omega) hH fit u j pin ext int ibase hbase starbase room cap
  obtain ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩ := result
  have route : List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) = ownerStream int j :=
    Wires.ownerSlots_read int j
  have moreEq : List.ofFn (S.siteBits P n e u j) = more := ofFn_payloadBits ..
  rw [route] at inc
  rw [route, moreEq] at peek
  exact ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Bank

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting
open RAMSerialization (WordRecord)

variable {r k d w : ℕ}

variable (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w) (H limit max : Word w)
    (literalTail wires marks ingress egress : List Bool)

/-- The three subprograms see the same pre-decoding bank. In particular the PC, each
architectural register, and the elapsed clock are empty until the frame is read. -/
theorem startup_view :
    (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ endpoint ∘
      Endpoint.startup) = TeamLocalClock.Startup.input pub H limit max ingress := by
  symm
  apply installStacks_frame TeamLocalClock.Startup.codecPorts_injective
  · intro i
    cases i with
    | field i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [TeamLocalClock.Startup.codecPorts, TeamLocalClock.Startup.fieldPort,
            Function.comp_def, Endpoint.startup, endpoint, site, loaded, preClock,
            TeamTapeHandoff.Codec.incoming]
    | _ => rfl
  · intro u hu
    cases u with
    | wire => exact (hu .wire rfl).elim
    | width => exact (hu .width rfl).elim
    | tmp => exact (hu .tmp rfl).elim
    | tag => exact (hu .tag rfl).elim
    | pc => exact (hu (.field 0) rfl).elim
    | clock x =>
      cases x with
      | isa v =>
        cases v with
        | reg j =>
          exact (hu (.field j.castSucc.succ) (by simp [TeamLocalClock.Startup.codecPorts,
            TeamLocalClock.Startup.fieldPort])).elim
        | logPort j => cases j <;> rfl
        | _ => rfl
      | meter v =>
        cases v with
        | reg j =>
          have ne : j ≠ 2 := by
            rintro rfl
            exact hu (.field (Fin.last r).succ) (by simp [TeamLocalClock.Startup.codecPorts,
              TeamLocalClock.Startup.fieldPort])
          fin_cases j <;> first | rfl | contradiction
        | logPort j => cases j <;> rfl
        | pub j => exact Fin.elim0 j
        | _ => rfl
      | _ => rfl

/-- The initial word records emitted from this site's own input tape are the starting
prefix for all subsequent read, write, and private-burst operations. -/
theorem workReady {hw : 2 ≤ w+1} {capacity a : ℕ} {bits : List Bool}
    {rs : List (WordRecord (w+1))}
    (ready : TeamTapeInputEmit.Ready hw capacity a bits rs
      (s ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)) :
    Work.Ready hw capacity rs
      (loaded (r := r) (d := d) s pub H limit max literalTail wires marks ingress egress ∘ site) := by
  refine ⟨fun _ => Nat.zero_le _, rfl, fun _ => Nat.zero_le _, ready.buffer,
    ready.fields, ?_, rfl, rfl, fun _ => rfl⟩
  intro i
  cases i <;> exact Nat.zero_le _

variable {m g n e D : ℕ}

/-- The retained sorter geometry and parser scratch prepare both virtual lanes on
the physical owner. The public and wire streams may have arbitrary unused suffixes. -/
theorem routeReady (f : Fields D e (w+1)) (v : Word D) (other : Option (Word D))
    (literal : ∃ t, literalTail = TeamTapeInputRoute.metadataBits n e (w+1) v other ++ t)
    (incident : ∃ t, wires = TeamTapeInputRoute.ownerBits f v other ++ t)
    (width : (s (.inr .start)).length = w+1) (bucket : (s (.inr .bucket)).length = 2^e)
    (bits : s (.inl .bits) = []) (high : s (.inl .high) = []) (scratch : s (.inl .scratch) = []) :
    RouteReady n f v other (loaded (r := r) (d := m*g) s pub H limit max literalTail wires marks ingress egress) :=
  ⟨literal,incident,width,bucket,rfl,bits,high,scratch,rfl,rfl,fun _ _ => rfl,fun _ => rfl⟩

end TeamSite.Processor.Bank

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamTapeSorting

variable {r k m g d e w n : ℕ}

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor
open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g d w : ℕ}

private theorem entry_injective : Function.Injective (entry (r := r) (k := k) (d := d)) := by
  intro i j e
  cases e
  rfl

private theorem initial_installed (raw : List Bool) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => [])
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) = StackCompiler.labeledInput input raw := by
  funext p
  by_cases hi : ∃ i, entry i = p
  · obtain ⟨i,rfl⟩ := hi
    rw [installStacks_at entry_injective]
    change _ = (if entry i = entry (.inl (.cut .input)) then raw else [])
    simp only [entry_injective.eq_iff]
    rcases i with i | i
    · cases i with
      | cut p => cases p <;> rfl
      | _ => rfl
    · rfl
  · have hn : p ≠ input := fun h => hi ⟨.inl (.cut .input),h.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hi)]
    simp only [StackCompiler.labeledInput,hn,↓reduceIte]

private theorem fromEntry_installed (small : Stacks TeamTapeInput.Entry.Port) :
    installStacks (entry (r := r) (k := k) (d := d)) (fun _ => []) small = Bank.fromEntry small := by
  funext j
  cases j with
  | route j =>
    rcases j with j | j
    · exact installStacks_outside _ _ (fun i h => by cases h)
    · cases j with
      | entry i => exact installStacks_at entry_injective _ _ i
      | _ => exact installStacks_outside _ _ (fun i h => by cases h)
  | _ => exact installStacks_outside _ _ (fun i h => by cases h)

/-- Every physical input initialization run lifts from the sole occupied raw input stack
to the corresponding full processor bank, retaining its exact cost. -/
theorem initialize_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (small : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (run : TeamTapeInput.Entry.program.Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) small) :
    StackRuns (code P lib) t start (StackCompiler.labeledInput input raw)
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small) := by
  have lifted := TeamLink.routine run (code P lib)
    entry entry_injective Label.beginSetup (.parameters (TeamPublicStartup.program (k+8)).body.entry)
    (fun _ => []) (fun _ => rfl)
  rwa [initial_installed,fromEntry_installed] at lifted

private theorem public_before (s : Stacks TeamTapeInput.Entry.Port) (i : TeamPublicStartup.Port (k+8)) :
    Bank.fromEntry s (publicPort (r := r) (d := d) i) = blankPublic s i := by
  rcases i with i | i
  · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [publicPort,paramPort,Fin.append_left]
        rfl
      · simp only [publicPort,paramPort,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private theorem public_after (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (i : TeamPublicStartup.Port (k+8)) :
    paramsLoaded (r := r) (d := d) s pub H limit max tail (publicPort i) =
      TeamPublicStartup.loaded (blankPublic s) (parameters pub H limit max) tail i := by
  rcases i with i | i
  · rcases i with i | i
    · cases i with
      | cut u | peek u => cases u <;> rfl
      | _ => rfl
    · rfl
  · cases i with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_left]
        rfl
      · simp only [TeamPublicStartup.loaded,publicPort,paramPort,parameters,Fin.append_right]
        fin_cases j <;> rfl
    | _ => rfl

private theorem public_outside (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool) (j : Layout.Port r k d)
    (hj : ∀ i, publicPort i ≠ j) :
    paramsLoaded s pub H limit max tail j = Bank.fromEntry s j := by
  have hp (i : Fin k) := hj (.inr (.pub (i.castAdd 8)))
  have hh (i : Fin 8) := hj (.inr (.pub (i.natAdd k)))
  simp only [publicPort,paramPort,Fin.append_left] at hp
  simp only [publicPort,paramPort,Fin.append_right] at hh
  cases j with
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry i => exact (hj (.inl i) rfl).elim
      | _ => rfl
  | width => exact (hj (.inr .width) rfl).elim
  | work j =>
    cases j with
    | clock u =>
      cases u with
      | isa v =>
        cases v with
        | pub i => exact (hp i rfl).elim
        | persistent => exact (hh 3 rfl).elim
        | _ => rfl
      | meter v =>
        cases v with
        | reg i =>
          fin_cases i <;> first | rfl | exact (hh 0 rfl).elim | exact (hh 1 rfl).elim |
            exact (hh 5 rfl).elim | exact (hh 6 rfl).elim | exact (hh 7 rfl).elim
        | persistent => exact (hh 4 rfl).elim
        | _ => rfl
      | maxBurst => exact (hh 2 rfl).elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- The common processor loads all RAM parameters and eight meter words, consumes
exactly their public bytes, and resumes at frame measurement on its original incident bits. -/
theorem parameters_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (small : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (tail : List Bool)
    (width : (small (.inr .start)).length = w+1)
    (literal : small (.inl (.peek .input)) = TeamPublicWords.bytes (parameters pub H limit max) ++ tail) :
    StackRuns (code P lib) ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1))
      (.parameters (TeamPublicStartup.program (k+8)).body.entry) (Bank.fromEntry small)
      (.measure frameMarks.body.entry)
      (Bank.loaded small pub H limit max tail (small (.inl (.cut .incident))) [] [] []) := by
  let args := parameters pub H limit max
  let base : Stacks (Layout.Port r k (m*g)) := Bank.fromEntry small
  let out := TeamPublicStartup.loaded (blankPublic small) args tail
  have run := TeamPublicStartup.runs (blankPublic small) args tail width literal rfl rfl (fun _ => rfl)
  have before : installStacks publicPort base (blankPublic small) = base :=
    installStacks_eq publicPort_injective _ _ (public_before small)
  have after : installStacks publicPort base out = paramsLoaded small pub H limit max tail := by
    funext j
    by_cases hi : ∃ i, publicPort i = j
    · obtain ⟨i,rfl⟩ := hi
      exact (installStacks_at publicPort_injective base out i).trans (public_after ..).symm
    · exact (installStacks_outside _ _ (not_exists.mp hi)).trans
        (public_outside small pub H limit max tail j (not_exists.mp hi)).symm
  have lifted := TeamLink.routine run (code P lib) publicPort publicPort_injective Label.parameters
    (.measure frameMarks.body.entry) base (fun _ => rfl)
  rwa [before,show installStacks publicPort base (TeamPublicStartup.loaded (blankPublic small) args tail) =
    paramsLoaded small pub H limit max tail from after] at lifted

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g w : ℕ}

local notation "Bank" => Stacks (Layout.Port r k (m*g))

/-- Read both role flags from the actual public stream and leave the complete frame
contents untouched until the selected cutter begins. -/
theorem roleFlags_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (tail : List Bool) (hi : s metadata = first::last::tail) :
    StackRuns (code P lib) 2 .first s (.incoming first last (takeFrame (incomingSource first)).body.entry)
      (Function.update s metadata tail) := by
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject .last) rfl) ?_
  simp only [hi,List.head?_cons,Option.elim_some,List.tail_cons]
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject (fun last =>
    .incoming first last (takeFrame (incomingSource first)).body.entry)) rfl) ?_
  simp only [Function.update_self,List.head?_cons,Option.elim_some,List.tail_cons,Function.update_idem]
  exact .nil ..

private theorem incoming_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (data tail : List Bool)
    (hi : s (incomingSource first).source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s (incomingSource first).dest = []) :
    StackRuns (code P lib) (6*data.length+2) (.incoming first last (takeFrame (incomingSource first)).body.entry)
      s (afterReceive last) (Function.update (Function.update s (incomingSource first).source tail) (incomingSource first).dest data) :=
  TeamLink.routine_id (takeFrame_runs (incomingSource first) s data tail hi hw ht he) (code P lib)
    (.incoming first last) (afterReceive last) (fun _ => rfl)

private theorem outgoing_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (data tail : List Bool) (hi : s incident = data ++ tail)
    (hw : s .frameWidth = List.replicate data.length true) (ht : s .tmp = []) (he : s .outgoing = []) :
    StackRuns (code P lib) (6*data.length+2) (.outgoing (takeFrame .next).body.entry) s (beginBlock false)
      (Function.update (Function.update s incident tail) .outgoing data) :=
  TeamLink.routine_id (takeFrame_runs .next s data tail hi hw ht he) (code P lib)
    .outgoing (beginBlock false) (fun _ => rfl)

/-- Fixed parser on arbitrary ingress and egress payloads. The endpoint checker receives
the original bits, and every unrelated port, including the record buffer, is preserved. -/
theorem roles_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (incoming outgoing literalTail wires : List Bool)
    (literal : s metadata = roleBytes first last incoming literalTail)
    (route : s incident = incidentBytes first last incoming outgoing wires)
    (width : s .frameWidth = List.replicate incoming.length true)
    (outWidth : last = false → outgoing.length = incoming.length)
    (tmp : s .tmp = []) (emptyIn : s .incoming = []) (emptyOut : s .outgoing = []) :
    StackRuns (code P lib) (roleTime last incoming.length) .first s (beginBlock last)
      (staged s literalTail wires incoming (if last then [] else outgoing)) := by
  let prefixTail := (if first then incoming else []) ++ literalTail
  let wire := (if last then [] else outgoing) ++ wires
  let s₁ := Function.update s metadata prefixTail
  let src := incomingSource first
  let tail := if first then literalTail else wire
  let s₂ := Function.update (Function.update s₁ src.source tail) src.dest incoming
  have flags := roleFlags_run P lib s first last prefixTail literal
  have take := incoming_run P lib s₁ first last incoming tail (by
    cases first <;> simp_all [s₁,incomingSource,FrameSource.source,tail,prefixTail,wire,incidentBytes,List.append_assoc])
    (by simpa [s₁] using width) (by simpa [s₁] using tmp)
    (by cases first <;> simpa [s₁,incomingSource,FrameSource.dest] using emptyIn)
  have head : StackRuns (code P lib) (2+(6*incoming.length+2)) .first s (afterReceive last) s₂ :=
    flags.trans take
  have hm : s₂ metadata = literalTail := by cases first <;> simp [s₂,s₁,prefixTail,src,incomingSource,tail,FrameSource.source,FrameSource.dest]
  have hw : s₂ incident = wire := by
    cases first <;> simp_all [s₂,s₁,src,incomingSource,tail,wire,FrameSource.source,FrameSource.dest,incidentBytes]
  have hin : s₂ .incoming = incoming := by cases first <;> simp [s₂,src,incomingSource,FrameSource.dest]
  have hout : s₂ .outgoing = [] := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,emptyOut]
  have hs {j : Layout.Port r k (m*g)} (hneMeta : j ≠ metadata) (hneWire : j ≠ incident) (hneIn : j ≠ .incoming) :
      s₂ j = s j := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,hneMeta,hneWire,hneIn]
  cases last with
  | true =>
    have he : s₂ = staged s literalTail wires incoming [] := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simpa [h₂,staged,wire] using hw
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simpa [h₄,staged] using hout
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,afterReceive,he] using head
  | false =>
    have second := outgoing_run P lib s₂ outgoing wires (by simpa [wire] using hw)
      (by rw [hs (j := .frameWidth) (by simp) (by simp) (by simp),outWidth rfl]; exact width)
      ((hs (j := .tmp) (by simp) (by simp) (by simp)).trans tmp) hout
    have he : Function.update (Function.update s₂ incident wires) .outgoing outgoing =
        staged s literalTail wires incoming outgoing := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simp [h₂,staged]
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simp [h₄,staged]
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,outWidth rfl,he] using head.trans second

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Budget

open Filter TeamTapeSorting

/-- All phases fit below the chosen elementary clock, uniformly in the site, its
handoff contents, the number of emitted records, and the chosen RAM path. -/
theorem total_le {r k n d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool)
    (hn : 4000010 ≤ n) (hr : r+2 ≤ n) (hk : k+8 ≤ n) (hw : w+1 ≤ n) (hB : 2^e ≤ n)
    (hd : 2+e+d ≤ n) (hdata : dataLength ≤ n) (hbody : body ≤ n^28) :
    total r k n d e w dataLength body rowCount last ≤ n^29 := by
  have pos : 1 ≤ n := by omega
  have lin : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have one : 1 ≤ n^2 := pos.trans lin
  have log : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have init : inputCost n w (2^e) dataLength ≤ 400*n^2 := by
    calc
      _ ≤ 46*n+19+(3*n+9*n+7*n+4)+(10*n+20*n+13+(n*(138*n+60)+1)) := by
        unfold inputCost TeamTapeInputEmit.budget; gcongr
      _ ≤ _ := by nlinarith
  have width : w ≤ n := by omega
  have role : roleTime last (Layout.frameSize r w) ≤ 30*n^2 := by
    have size : Layout.frameSize r w ≤ 1+n*n :=
      Nat.add_le_add_left (Nat.mul_le_mul hr width) 1
    cases last <;> simp only [roleTime, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> nlinarith
  have front : prefixCost r k w last ≤ 60*n^2 := by
    calc
      _ ≤ ((5*n+2+2)+(n*(6*n+2)+1))+(n*(5*n+2)+1)+30*n^2 := by
        unfold prefixCost; gcongr
      _ ≤ _ := by nlinarith
  have cube : n^2 ≤ n^3 := Nat.pow_le_pow_right pos (by decide)
  have bound : endpoint r w body ≤ n^28+262*n^3 := by
    have reg : 8*r+200 ≤ 208*n := by omega
    have finish : 7*r+45 ≤ 52*n := by omega
    calc
      _ ≤ 208*n*n^2+1+n^28+52*n*n+1 := by
        unfold endpoint TeamLocalClock.Startup.budget; gcongr
      _ ≤ _ := by nlinarith
  have closed : close w (2^e) rowCount ≤ 190*n^2 := by
    have slots : 4*2^e-rowCount ≤ 4*n := (Nat.sub_le ..).trans (Nat.mul_le_mul_left 4 hB)
    calc
      _ ≤ 4*n*(25*n+12)+1+(2*(4*n*5*n)+1) := by unfold close; gcongr
      _ ≤ _ := by nlinarith
  have sorter := TeamTapeSorting.siteBudget_le hn (hB.trans (by omega)) hd hw
  have add : (n+1)^2 ≤ 4*n^2 := by nlinarith
  have sorted : sort n d e w ≤ 2400*n^2+2*n^8+1 := by unfold sort; omega
  have p2 : n^2 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p3 : n^3 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p8 : n^8 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  calc
    _ ≤ 4000*n^28 := by unfold total; omega
    _ ≤ n*n^28 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The fixed source and register table determine the threshold. The same threshold
covers all processor counts, choices and inputs satisfying the geometry bounds. -/
theorem eventually_clock (r k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → body ≤ n^28 →
      total r k n d e w dataLength body rowCount last ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010, eventually_ge_atTop (r+2),
    eventually_ge_atTop (k+8)] with n hn hr hk
  intro d e w dataLength body rowCount last hw hB hd hdata hbody
  exact (total_le rowCount last hn hr hk hw hB hd hdata hbody).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

/-- The source's native private-machine clock and the block's logical tick charge
already suffice for the whole processor. There is one threshold for every word
width, processor index, record count and native path of the fixed table. -/
theorem eventually_chunk_clock (r k m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength fuel : ℕ} (es : List (TeamRAM.Event w))
      (rowCount : ℕ) (last : Bool), w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n →
      total r k n d e w dataLength (Work.chunkBudget w m g fuel es + Work.closeBudget w)
        rowCount last ≤ n^36 := by
  filter_upwards [eventually_clock r k, Work.eventually_chunk_budget m g, eventually_ge_atTop 1]
    with n full chunk pos
  intro d e w dataLength fuel es rowCount last hw hB hd hdata hf charge
  exact full rowCount last hw hB hd hdata
    ((chunk es (by omega) hf charge).trans (Nat.pow_le_pow_right pos (by decide)))

end TeamSite.Processor.Budget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteRoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff TeamSite.Processor

variable {r k reg w e a : ℕ}

/-- Each incoming frame has the true register bank width, regardless of the handoff bits. -/
theorem ingress_size (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    (ingress start int j).length = TeamSite.Layout.frameSize reg w := by
  by_cases h : j.val = 0
  · simp [ingress,h,Frame.bits_length,TeamSite.Layout.frameSize]
  · simp [ingress,h,Wires.frameInput,Wires.frameIndex,show 0 < j.val by omega,
      TeamSite.Layout.frameSize,Wires.frameWidth]

/-- Every processor with a successor receives a full candidate outgoing frame. -/
theorem egress_size (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = false) :
    (egress int j).length = TeamSite.Layout.frameSize reg w := by
  have h : j.val+1 < r := by
    have := j.isLt
    simp [last] at hl
    omega
  simp [egress,Wires.frameInput,Wires.frameIndex,h,TeamSite.Layout.frameSize,Wires.frameWidth]

/-- The final owner has no outgoing frame. -/
theorem egress_at_last (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (hl : last j = true) :
    egress int j = [] := by
  have h : j.val+1 = r := of_decide_eq_true hl
  simp [egress,Wires.frameInput,Wires.frameIndex,h]

/-- The handoff decoder's role-dependent stream is exactly the wired contraction stream. -/
theorem ownerStream_roles (start : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    ownerStream int j = incidentBytes (first j) (last j) (ingress start int j) (egress int j)
      (sortTail int j) := by
  by_cases hf : j.val = 0 <;> by_cases hl : j.val+1 = r <;>
    simp [ownerStream,incidentBytes,first,last,ingress,egress,sortTail,hf,hl,Wires.frameInput,
      Wires.frameIndex,List.append_assoc]
  all_goals rintro rfl; rfl

/-- The public loader and role decoder consume their actual contiguous bytes. -/
theorem payload_roles (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (tail : List Bool) :
    payload pub H limit burst start j e n advice free ++ tail =
      TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
        roleBytes (first j) (last j) (ingress start int j)
          (metadataTail pub H limit burst start j e n advice free ++ tail) := by
  by_cases h : j.val = 0 <;> simp [payload,sitePrefix,roleBytes,first,last,ingress,metadataTail,h,List.append_assoc]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Field F] [Fintype F] in
/-- Decoding synchronized track heads reads precisely the original symbols. -/
theorem symbols_tracks (A : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) :
    symbols A (heads (tracks A ts)) = fun i => (ts i).head := by
  funext i
  simpa only [symbols,heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using A.read_bits (ts i).head

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightPrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment

variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Field F] [Fintype F] in
/-- The field-valued native observation is the same on symbol tapes and their synchronized tracks. -/
theorem trackReturn_eq (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b)
      f q (tracks M.alphabet ts) bs =
      FieldSelect.nativeReturn M.table M.alphabet.blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    have sym := symbols_tracks M.alphabet ts
    change (fun i : Fin m => M.alphabet.read (fun j => heads (tracks M.alphabet ts) (finProdFinEquiv (i,j)))) =
      (fun i => (ts i).head) at sym
    cases h : M.table q (fun i => (ts i).head) with
    | halt ok sg => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,symbols_tracks]
    | one c => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,tracks_apply]; exact ih ..
    | two l r =>
      cases bs with
      | nil => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h]
      | cons b bs =>
        cases b <;> simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,Bool.false_eq_true,
          ite_false,ite_true,tracks_apply] <;> exact ih ..

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteRowUnique
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteChoices TeamSiteEvents SupplyRun
open BurstRAM (Word)
open TeamRAM (Event)

variable {Q Γ : Type} {w p r k a m g : ℕ}

private theorem live_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w)
    (word : Word w) (regs : Fin r → Word w) (elapsed : Word w) (es : List (Event w)) (f : Frame w r)
    (h : EndpointRow P pub (macros lib fuel) H limit cap (.live word regs elapsed) es f) :
    ∃ pc : Fin p, ∃ z fin verdict, word = packed w pc.val ∧
      Run P pub lib fuel ⟨pc,regs⟩ (blockWindow H limit elapsed cap) (extend (chunkBits es)) es z fin verdict ∧
      resultFrame z fin f verdict := by
  obtain ⟨_,pc,z,fin,word,chunk,stopped⟩ := h
  have hp : Prefix (extend (chunkBits es)) (chunkBits es) := prefix_extend _
  rcases stopped with ⟨ha,frame⟩ | ⟨hh,frame⟩
  · exact ⟨pc,z,fin,.accepted,word,of_chunk chunk hp (Run.accept (congrArg Prod.fst ha)),frame⟩
  · exact ⟨pc,z,fin,.handoff,word,of_chunk chunk hp (Run.handoff (congrArg Prod.fst hh)),frame⟩

/-- An accepted or propagated local row has a unique native event list and output
frame once its input frame and exact finite spelling are fixed. -/
theorem EndpointRow.determined (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (H limit cap : Word w) (fits : p ≤ 2^w)
    (f : Frame w r) {x y : List (Event w)} {out₁ out₂ : Frame w r}
    (hx : EndpointRow P pub (macros lib fuel) H limit cap f x out₁)
    (hy : EndpointRow P pub (macros lib fuel) H limit cap f y out₂)
    (bits : chunkBits x = chunkBits y) : x = y ∧ out₁ = out₂ := by
  cases f with
  | accepted elapsed => exact ⟨hx.1.trans hy.1.symm,hx.2.2.trans hy.2.2.symm⟩
  | live word regs elapsed =>
    obtain ⟨pc,z,c,v,hpc,run,out⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hx
    obtain ⟨pc',z',c',v',hpc',run',out'⟩ := live_run P pub lib fuel H limit cap word regs elapsed _ _ hy
    have same : pc = pc' := by
      apply Fin.ext
      have he := congrArg Fin.val (hpc.symm.trans hpc')
      simpa only [packed_val (lt_of_lt_of_le pc.isLt fits), packed_val (lt_of_lt_of_le pc'.isLt fits)] using he
    subst pc'
    obtain ⟨he,rfl,rfl,rfl⟩ := run.of_same_bits run' bits
    cases v with
    | accepted | handoff => exact ⟨he,out.trans out'.symm⟩
    | reject => exact False.elim out

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointTimes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The final elapsed word stores the total charge of the concatenated native path. -/
theorem EndpointRows.last_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (last : out.getLast? = some final) :
    final.elapsed.val = first.elapsed.val + cost rows.flatten := by
  induction rows generalizing first out with
  | nil =>
    have eq : out = [] := checked
    simp [eq] at last
  | cons es rest ih =>
    cases out with
    | nil => simp at last
    | cons next fs =>
      have here := checked.1.elapsed_cost.1
      cases fs with
      | nil =>
        have e : next = final := by simpa using last
        subst final
        cases rest with
        | nil => simpa [cost] using here
        | cons => exact False.elim checked.2
      | cons f fs =>
        have hz := ih checked.2 (by simpa only [List.getLast?_cons_cons] using last)
        simp [hz,here,cost,Nat.add_assoc]

/-- Testing only the actual final halt bit recovers the complete canonical final frame
and exact total time when the initial public timestamp is zero. -/
theorem EndpointRows.final_frame {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (zero : first.elapsed = 0)
    (last : out.getLast? = some final) (halt : final.halted = true) :
    out.getLast? = some (.accepted (packed w (cost rows.flatten))) := by
  have he := checked.last_elapsed last
  rw [zero,Fin.val_zero,Nat.zero_add] at he
  cases final with
  | live => contradiction
  | accepted t =>
    change t.val = cost rows.flatten at he
    have word : t = packed w (cost rows.flatten) := by
      apply Fin.ext
      rw [packed_val (he ▸ t.isLt),he]
    exact word ▸ last

end TeamSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorPrelude
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g w d : ℕ}

private theorem loaded_marks (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing marks' : List Bool) :
    Function.update (Bank.loaded (d := d) (r := r) s pub H limit max literalTail wires marks incoming outgoing)
      .frameWidth marks' = Bank.loaded s pub H limit max literalTail wires marks' incoming outgoing := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

private theorem loaded_staged (s : Stacks TeamTapeInput.Entry.Port) (pub : Fin k → Word w)
    (H limit max : Word w) (literalTail wires marks incoming outgoing lit' wires' in' out' : List Bool) :
    staged (r := r) (m := m) (g := g) (Bank.loaded s pub H limit max literalTail wires marks incoming outgoing)
      lit' wires' in' out' = Bank.loaded s pub H limit max lit' wires' marks in' out' := by
  funext j
  cases j with
  | work j => cases j <;> rfl
  | route j =>
    rcases j with j | j
    · rfl
    · cases j with
      | entry j =>
        rcases j with j | j
        · cases j with
          | cut i | peek i => cases i <;> rfl
          | _ => rfl
        · rfl
      | _ => rfl
  | _ => rfl

/-- One actual raw-input initialization run passes through the public loader and both
field cutters. This is valid for all frame bits, regardless of what the subsequent
canonicality and RAM checks decide. -/
theorem prelude_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (raw : List Bool) (s : Stacks TeamTapeInput.Entry.Port) {t : ℕ}
    (init : TeamTapeInput.Entry.program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s)
    (pub : Fin k → Word w) (H limit max : Word w) (first last : Bool)
    (ingress egress literalTail wireTail : List Bool) (width : (s (.inr .start)).length = w+1)
    (literal : s (.inl (.peek .input)) =
      TeamPublicWords.bytes (parameters pub H limit max) ++ roleBytes first last ingress literalTail)
    (wires : s (.inl (.cut .incident)) = incidentBytes first last ingress egress wireTail)
    (inSize : ingress.length = frameSize r w) (outSize : last = false → egress.length = frameSize r w) :
    StackRuns (code P lib) (preludeTime t r k w last) start (StackCompiler.labeledInput input raw)
      (beginBlock last) (Bank.loaded s pub H limit max literalTail wireTail
        (List.replicate (frameSize r w) true) ingress (if last then [] else egress)) := by
  let lit := roleBytes first last ingress literalTail
  let route := incidentBytes first last ingress egress wireTail
  let marks := List.replicate (frameSize r w) true
  let initBank := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route [] [] []
  let marked := Bank.loaded (r := r) (d := m*g) s pub H limit max lit route marks [] []
  have parsed :=  initialize_run P lib raw s init
  have words := parameters_run P lib s pub H limit max lit width literal
  rw [wires] at words
  have measure := frameMarks_runs initBank (show (initBank .width).length = w from List.length_replicate)
    (show initBank .frameWidth = [] from rfl) (show initBank .tmp = [] from rfl)
  rw [loaded_marks] at measure
  have linked : StackRuns (code P lib) ((r+2)*(5*w+2)+1)
      (.measure frameMarks.body.entry) initBank .first marked :=
    TeamLink.routine_id measure (code P lib) .measure .first (fun _ => rfl)
  have roles := roles_run P lib marked first last ingress egress literalTail wireTail rfl rfl
    (by rw [inSize]; rfl) (fun hl => (outSize hl).trans inSize.symm) rfl rfl rfl
  rw [inSize,loaded_staged] at roles
  exact ((parsed.trans words).trans linked).trans roles

/-- The complete endpoint path sits inside the assembled signed processor and consumes
exactly the same choice prefix. The record close and sorter receive its actual final bank. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    {t q bits localBank q' rest out} (hr : StackRuns (replay (Endpoint.code P lib)) t (q,bits) localBank (q',rest) out)
    (s : Stacks (Layout.Port r k (m*g))) (ready : s ∘ endpoint = localBank) :
    StackRuns (replay (code P lib)) t (.block q,bits) s (.block q',rest) (installStacks endpoint s out) := by
  have h := TeamLink.replay_lift hr (code P lib) endpoint endpoint_injective .block s (by
    intro q hc; cases q <;> first | rfl | simp [Endpoint.code] at hc)
  rwa [installStacks_eq endpoint_injective s localBank (congrFun ready)] at h

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

theorem Context.windowSafe (elapsed : Word w) (ok : elapsed ≤ X.limit) : (X.window elapsed).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total X.block X.limit elapsed X.cap ok]
  exact X.limit.isLt

/-- Actual starting RAM clock bank at the beginning of the live row. -/
theorem Context.loopBank_clock (s : TeamOpcode.State w p r) (elapsed : Word w) :
    X.loopBank s elapsed ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s :=
  funext fun i => installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ i

/-- Initialized chronological records and all private scratch survive the startup decoder. -/
theorem Context.loopBank_work (s : TeamOpcode.State w p r) (elapsed : Word w) :
    Work.Ready X.hw₂ (2^e) X.initial (X.loopBank s elapsed) := X.work.installClock _

/-- The physical ending-frame test on a live block is exactly the row's transmitted
candidate (or the final halt test). -/
theorem Context.guard_frame (live : Option (Fin p)) (regs : Fin r → Word w) (elapsed : Word w) :
    X.guard (Finish.frame (Endpoint.closeMode live) regs elapsed) =
      Endpoint.valid (Endpoint.closeMode live) X.last regs elapsed (X.base .outgoing) := by
  cases hl : X.last <;> cases live <;> simp [Context.guard,Endpoint.valid,hl,Endpoint.closeMode,Finish.frame,Finish.Mode.halted,Frame.halted]

/-- An exact guarded native chunk gives a true physical terminal. Its transmitted frame
and memory sorting tests determine whether that terminal validates the chunk. -/
theorem Context.live_model (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    X.Model (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  let sg := chunkSign (some false) es
  let decoded := X.loopBank s elapsed
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,ht,run,wr,cr⟩ := close_complete P X.pub lib fuel chunk live closed (some false) X.initial
    decoded [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [inputFrame] at view
  obtain ⟨tt,htt,out,hfull,hsites⟩ := Endpoint.live_block P lib X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun cr i)
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer) := by
    have same : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer = b ∘ probe ∘ TeamProbeEmit.Port.buffer :=
      funext fun i => hsites _
    rw [same,Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply X.finish es sg _ (nativeCost w m g fuel es) _ hfull hb
  change t ≤ nativeCost w m g fuel es at ht
  nlinarith

/-- From a typed live exit certificate, recover the exact native chunk and close mode. -/
theorem Context.forward_live (fuel : ℕ) (word elapsed : Word w) (regs : Fin r → Word w)
    (inputFrame : X.frame = .live word regs elapsed) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  rw [inputFrame] at certificate
  obtain ⟨ok,pc,z,fin,hpc,chunk,endMode⟩ := certificate
  subst word
  let s : TeamOpcode.State w p r := ⟨pc,regs⟩
  rcases endMode with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
  · exact X.live_model fuel s z elapsed inputFrame ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
  · exact X.live_model fuel s z elapsed inputFrame ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowHalt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape Layout TeamTapeHandoff TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Exact terminal execution after a prior acceptance, including on wrong successor
bits, an excessive global tick, or malformed comparison messages. -/
theorem Context.halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    X.Model [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  have ready : (X.base ∘ endpoint) ∘ Endpoint.startup = TeamLocalClock.Startup.input
      X.pub X.block X.limit X.cap ((Frame.accepted elapsed : Frame w r).bits ++ []) := by
    simpa only [frame, List.append_nil, Function.comp_assoc] using X.startup
  obtain ⟨t,ht,out,ep,_,preserve⟩ := Endpoint.halted_run P lib X.last P.base.entry X.fits X.pub
    X.block X.limit elapsed X.cap [] [] (X.base ∘ endpoint) ready X.payload
  have bufferEq : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer =
      (X.base ∘ site) ∘ probe ∘ TeamProbeEmit.Port.buffer :=
    funext fun j => preserve (probe (.buffer j))
  apply X.finish [] (some false) _ 0 (by omega) ep
  have noEvents : X.slots [] = X.initial := List.append_nil _
  rw [bufferEq,noEvents]
  exact X.work.buffer

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowReadout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- The unmasked sorter verdict fixes both the actual masked halt and the
reported negative bit for every physically checked terminal label. -/
theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib q = .halt sg.isSome ∧ negative q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  exact ⟨by simp [code,withWeight,Routine.standalone,Routine.close,row,StackOp.rename],rfl⟩

/-- The native and physical row have the same terminal and exact spelling on
any common extension of their finite choice strings. -/
private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {clock t : ℕ}
    (h : X.Model bs weight pass clock) (left : Prefix u bits) (right : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib)) t (start,bits)
      (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank) (halt : code P lib q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',model,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u left right run model halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

private theorem some_getD (s : Option Bool) (alive : s.isSome = true) : s = some (s.getD false) := by
  cases s <;> first | rfl | contradiction

private theorem terminal_certified {fuel : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (covers : X.coverage fuel envelope) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib)) t (start,bits) (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank)
    (halt : code P lib q = .halt b) :
    (b = true → X.certified fuel bits (some (negative q))) ∧
      (∀ sg, Checked q sg → X.certified fuel bits sg) := by
  let u := extend bits
  have hpBits : Prefix u bits := prefix_extend _
  rcases covers u with ⟨bs,weight,T,hp,model⟩ | ⟨es,out,hp,cert,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hpBits hp run halt
    exact ⟨fun hb => ((accept.mp hb).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hpBits hp run halt
    constructor
    · intro hb
      obtain ⟨⟨guard,sorted⟩,alive⟩ := accept.mp hb
      refine ⟨es,out,cert,guard,sorted,eq,?_⟩
      rw [sign hb]
      exact some_getD _ alive
    · intro sg h
      obtain ⟨⟨guard,sorted⟩,hs⟩ := (check sg).mp h
      exact ⟨es,out,cert,guard,sorted,eq,hs.symm⟩

/-- The unmasked terminal dictionary contains exactly the certified native rows,
including valid paths of zero weight. -/
theorem Context.checked_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,hq⟩
    exact (terminal_certified X covers run (checked_halt hq).1).2 sg hq
  · rintro ⟨es,out,cert,frame,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := forward es out cert
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,(check _).mpr ⟨⟨frame,sort⟩,rfl⟩⟩

/-- An actual accepting leaf has the certified event spelling and its exact
positive or negative sign. The proof compares the terminal of the full physical
processor with the native row on an extension of that same choice string. -/
theorem Context.leaf_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal_certified X covers run halt).1 rfl
  · rintro ⟨es,out,cert,frame,sort,rfl,hs⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := forward es out cert
    have yes := valid.mpr ⟨⟨frame,sort⟩,hs ▸ rfl⟩
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,yes ▸ halt,(sign yes).trans (by rw [hs]; rfl)⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor TeamTapeHandoff

variable {pc reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

omit [Fintype Q] in
set_option maxRecDepth 3000 in
/-- The fixed processor starts on the tape carrying the supplied physical interpreter.
At its first RAM block instruction, both the endpoint and its assigned sorter see their
correct inputs, including the true initial record buffer and unmodified handoffs. -/
theorem sitePreludeWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    let incoming := ingress (S.start P u) int j
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ t bank, t ≤ preludeTime (entryBudget w n e data.length) reg k w (last j) ∧
      StackRuns (Processor.code P lib) t Processor.start (StackCompiler.labeledInput Layout.input raw)
        (beginBlock (last j)) bank ∧
      bank ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input
        (S.publicWords u) S.block S.limit S.burst incoming ∧
      Work.Ready (by omega : 2 ≤ w+1) (2^e) (TeamTapeInputEmit.records (w+1) base data)
        (bank ∘ Layout.site) ∧
      RouteReady n (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) bank ∧
      bank .outgoing = egress int j ∧ bank .payload = [] ∧ bank .tmp = [] := by
  intro G F data stride base raw incoming room cap
  obtain ⟨ticks,out,clock,init,ready,incident,addr,peek,bits,high,scratch,bucket⟩ :=
    entryReadyWith physical P S d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
  let rest := (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad
  let metadataRest := metadataTail (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
    (S.advice u j) (S.free u j) ++ rest
  have width : (out (.inr .start)).length = w+1 := by rw [addr,length_wordBits]
  have pubData : out (.inl (.peek .input)) =
      TeamPublicWords.bytes (Layout.parameters (S.publicWords u) S.block S.limit S.burst) ++
        roleBytes (first j) (last j) incoming metadataRest := by
    rw [peek]
    simpa only [rest,metadataRest,incoming,List.append_assoc] using
      payload_roles (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
        (S.advice u j) (S.free u j) int rest
  have linkData := incident.trans (ownerStream_roles (S.start P u) int j)
  let outgoing := egress int j
  let marks := List.replicate (Layout.frameSize reg w) true
  let bank := Bank.loaded (r := reg) (d := m*g) out (S.publicWords u) S.block S.limit S.burst
    metadataRest (sortTail int j) marks incoming (if last j then [] else outgoing)
  have prefixRun := prelude_run P lib raw out init (S.publicWords u) S.block S.limit S.burst (first j) (last j)
    incoming outgoing metadataRest (sortTail int j) width pubData linkData
      (ingress_size ..) (egress_size int j)
  refine ⟨preludeTime ticks reg k w (last j),bank,?_,prefixRun,Bank.startup_view ..,?_,?_,?_,rfl,rfl⟩
  · change ticks ≤ entryBudget w n e data.length at clock
    unfold preludeTime
    omega
  · apply Bank.workReady
    exact ready
  · apply Bank.routeReady
    · unfold metadataRest metadataTail
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact width
    · rw [bucket,List.length_replicate]
    · exact bits
    · exact high
    · exact scratch
  · change (if last j then [] else outgoing) = egress int j
    cases h : last j with
    | false => rfl
    | true => exact (egress_at_last int j h).symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteRowContext
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}

variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- Parser and frame extraction consume at most the prefix budget used by the uniform
row clock. -/
theorem RowInstalled.prefix_le (h : RowInstalled S u j int f raw data address X) :
    X.preludeTicks ≤ Budget.inputCost n w (2^e) data.length + Budget.prefixCost reg k w X.last := by
  rw [h.lastEq]
  have pre := h.preludeBound
  unfold preludeTime entryBudget at pre
  unfold Budget.inputCost Budget.prefixCost
  omega

/-- The first optional padded sorter block cannot coincide with its real owner. -/
private theorem secondary_ne (j : Fin r) (v : Word (Nat.clog 2 r))
    (h : Wires.secondary j = some v) : v ≠ Wires.primary j := by
  unfold Wires.secondary at h
  split at h
  · cases h
    intro eq
    have val := congrArg Fin.val eq
    change j.val+r = j.val at val
    have bound := j.isLt
    omega
  · contradiction

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3000 in
/-- Construction of the row context from the genuine fixed input tape, including
all input registers, the signed-loop bank and both actual sorting lanes. A sender
can supply any candidate output bits. The typed incoming frame names its bits. -/
theorem siteRowContextWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → Macro Q Γ m g) (S : SiteData R r reg k w a)
    (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := by
  intro G F data stride address raw room space
  have initSpace : 2*data.length ≤ 4*2^e := by omega
  obtain ⟨t,bank,clock,parsed,startup,work,route,sent,payload,_⟩ :=
    sitePreludeWith physical P lib S d link n e fit hw hB u j pin ext int ibase hbase starbase room initSpace
  let X : Row.Context P lib n (Nat.clog 2 r) e w := {
    raw := raw
    base := bank
    last := last j
    preludeTicks := t
    startupRun := parsed
    pub := S.publicWords u
    block := S.block
    limit := S.limit
    cap := S.burst
    frame := f
    startup := by rw [incoming]; exact startup
    payload := payload
    fields := (Wires.edgeEquiv int).2
    primary := Wires.primary j
    secondary := Wires.secondary j
    distinct := secondary_ne j
    initial := TeamTapeInputEmit.records (w+1) address data
    hw₂ := by omega
    capacity := capacity
    hd := hD
    hw := hW
    hB := hB
    hL := hL
    work := work
    space := by simpa only [TeamTapeInputEmit.length_records] using space
    fits := pcs
    route := route }
  have len := congrArg List.length (wordEqWith physical P S d link n e fit u j pin ext int ibase hbase starbase)
  change raw.length = (data ++ ownerStream int j ++ _).length at len
  have width : raw.length = n := List.length_ofFn
  simp only [List.length_append,width] at len
  exact ⟨X, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sent,by omega,clock⟩

variable [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3000 in
/-- The signed physical processor instance, using its own universal program prefix. -/
theorem siteRowContext (d link n e : ℕ) (fit : Fits P lib r w a R link n e)
    (hw : 0 < w) (hB : 2^e ≤ n) (hD : Nat.clog 2 r ≤ n) (hW : w+1 ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (capacity : 2^Nat.clog 2 r*2^e < 2^(w+1)) (pcs : pc ≤ 2^w)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) (f : Frame w reg) (incoming : f.bits = ingress (S.start P u) int j) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let address := j.val*stride
    let raw := List.ofFn (G.word pin ext int u j)
    2*(address+data.length) ≤ 2^(w+1) → 2*data.length+2*S.block.val ≤ 4*2^e →
    ∃ X : Row.Context P lib n (Nat.clog 2 r) e w, RowInstalled S u j int f raw data address X := siteRowContextWith (Processor.machine P lib) P lib S d link n e fit hw hB hD hW hL
    capacity pcs u j pin ext int ibase hbase starbase f incoming

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins
open Packing.Directory

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The fixed processor's prefix (including its code) consumes this many physical
positions before the free bits are assigned. -/
theorem freeStart_eq (n : ℕ) :
    freeStart P lib r w n =
      entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1) := by
  simp only [freeStart,adviceOffset,entryLiteral,Nat.add_assoc]

variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamScales TeamContraction.Wires Filter
open BurstRAM (Word)

/-- All RAM and physical-sorter word hypotheses hold uniformly in the real team size at
the paper's exact rounded time, burst, local-block and polylogarithmic word widths. -/
theorem eventually_setupGeometry {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) (p D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      Geometry teams n p (logWidth teams n^(D+1)) (block ξ n) (width n (1/2))
        (ticks ξ teams n) (sortExponent (block ξ n)) := by
  filter_upwards [eventually_rpow_gap (show 1-ξ/3 < 1 by linarith) 4,
    eventually_ticks_fit hξ hξ', eventually_ge_atTop (max p 2)] with n sub schedule hn
  intro teams ht
  have hnpos : 0 < n := by omega
  let H := block ξ n
  let L := logWidth teams n
  let w := L^(D+1)
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1-ξ/3))
  change (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) at floor
  rw [Real.rpow_one] at sub
  have four : 4*H ≤ n := by exact_mod_cast (show 4*(H : ℝ) ≤ n by linarith)
  have pack := schedule teams ht
  change ticks ξ teams n < teams*(H-width n (1/2)) at pack
  have qlt : width n (1/2) < H := by
    by_contra! no
    rw [Nat.sub_eq_zero_of_le no, Nat.mul_zero] at pack
    omega
  have hL : L = Nat.clog 2 (2*n*teams) := by
    unfold L logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have scale : 2*n*teams ≤ 2^L := hL ▸ Nat.le_pow_clog (by decide) _
  have positive : 0 < L := by
    by_contra! hz
    have eq : L=0 := by omega
    rw [eq,pow_zero] at scale
    have := Nat.le_mul_of_pos_right (2*n) ht
    omega
  have lower : L ≤ w := by
    dsimp [w]; rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos positive _)
  have bound := scale.trans (Nat.pow_le_pow_right (by decide : 0<2) lower)
  have big : n < 2^w := by have := Nat.le_mul_of_pos_right (2*n) ht; omega
  have dpad := TeamSorting.padding_lt_twice ht
  have epad := TeamSorting.padding_lt_twice (show 0<2*H by omega)
  have localSort : 2^sortExponent H ≤ n := by unfold sortExponent; omega
  change Geometry teams n p w H (width n (1/2)) (ticks ξ teams n) (sortExponent H)
  refine ⟨by omega, by omega, by omega, by omega,
    (TeamTapeHandoff.ticks_fit_word hξ.le hnpos ht).trans_le (Nat.pow_le_pow_right (by decide) lower),
    ?_,?_,Nat.le_pow_clog (by decide) _,pack.le,localSort⟩
  · calc
      2^Nat.clog 2 teams * 2^sortExponent H < (2*teams)*2^sortExponent H :=
        Nat.mul_lt_mul_of_pos_right dpad (Nat.two_pow_pos _)
      _ ≤ (2*teams)*n := Nat.mul_le_mul_left _ localSort
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound
      _ ≤ 2^(w+1) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      teams*(3*H) ≤ teams*(2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*n*teams := by ring
      _ ≤ 2^w := bound

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProcessorLiteralScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamScales Wires Filter
open TeamTapeInputRoute (comparisonSize)

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- Explicit cost of the true finite program prefix and every public parameter in its
literal. The logarithm includes the incoming PC and both sorting roles. -/
theorem freeStart_le (teams w n : ℕ) (ht : 0 < teams) (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStart P lib teams w n ≤ ((programPrefix (TeamSite.Processor.machine P lib)).length + k + reg + 48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates ht hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  rw [freeStart_eq]
  unfold entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1 + (2*Nat.clog 2 (n+1)+1)) +
    ((k+8)*w+2 + (1+(reg+2)*w) + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 teams+1)+1+1))) ≤
    (len+k+reg+48)*w
  nlinarith

/-- Reducing the team-size exponent preserves every previous large-input bound. -/
theorem admissible_smaller {n teams : ℕ} {u v : ℝ} (hn : 1 ≤ n) (huv : u ≤ v)
    (h : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^u)) : (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^v) :=
  h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) huv))

/-- One team-size exponent accommodates arbitrary fixed code overheads in the reserved
literal and arbitrary constant multiples of the physical bit-port budget. -/
theorem exists_common_exponent (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      c*logWidth teams n^D ≤ literal α n ∧ c*block ξ n*logWidth teams n^(D+2) ≤ n := by
  let γ := (1-α/3)/2
  obtain ⟨u,hu,hp⟩ := exists_polylog_budget D (show 0 < γ by dsimp [γ]; linarith)
  obtain ⟨v,hv,hs⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨min u v,lt_min hu hv,fun c => ?_⟩
  filter_upwards [hp,hs c,eventually_ge_atTop 1,
    eventually_rpow_gap (show γ < 1-α/3 by dsimp [γ]; linarith) c] with n hl hsort hn hgap
  intro teams ht bound
  have a := hl teams ht (admissible_smaller hn (min_le_left _ _) bound)
  refine ⟨?_,hsort teams ht (admissible_smaller hn (min_le_right _ _) bound)⟩
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans hgap

/-- Choose the polynomial logarithmic word exponent before the admissible team exponent.
Every fixed RAM program then has one large-input threshold, uniform in positive team
size, number of exterior teams, all fixed pins and all actual interior assignments. -/
theorem eventually_siteGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1)) (sortExponent (block ξ n)) := by
  obtain ⟨ω,hω,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  let len := (programPrefix (TeamSite.Processor.machine P lib)).length
  let C := 2*(len+k+reg+48) + (2*reg+700)
  filter_upwards [cap C,TeamSiteConsistency.eventually_setupGeometry hξ hsmall pc D,
    eventually_ge_atTop 1] with n hcap hgeo hn
  intro teams hr hrmax other
  let L := logWidth teams n
  let w := L^(D+1)
  let H := block ξ n
  let e := sortExponent H
  let V := H*L^(D+1+2)
  obtain ⟨prefixBound,slots⟩ := hcap teams hr hrmax
  change C*w ≤ literal α n at prefixBound
  change C*H*L^(D+1+2) ≤ n at slots
  rw [Nat.mul_assoc] at slots
  change C*V ≤ n at slots
  have geo := hgeo teams hr
  obtain ⟨hL,_,hd⟩ := log_dominates hr hn
  have hH : 0 < H := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  have hwide : L ≤ w := by
    change L ≤ L^(D+1)
    simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
  have hPow : w ≤ L^(D+1+2) := Nat.pow_le_pow_right hL (by omega)
  have hwV : w ≤ V := hPow.trans (Nat.le_mul_of_pos_left _ hH)
  have hV : 1 ≤ V := (hL.trans hwide).trans hwV
  have hHV : H ≤ V := Nat.le_mul_of_pos_right _ (pow_pos hL _)
  have hp := freeStart_le P lib teams w n hr hn hwide
  have hpre : 2*freeStart P lib teams w n ≤ literal α n := by
    apply (Nat.mul_le_mul_left 2 hp).trans
    change 2*((len+k+reg+48)*w) ≤ _
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right w (by dsimp [C]; omega)).trans prefixBound
  let a := siteFree P lib α teams w n
  have literalEq : entryLiteral (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity teams k reg w n+1+a) = literal α n := by
    have base := freeStart_eq (r := teams) (w := w) P lib n
    unfold entryLiteral at base ⊢
    dsimp only [a,siteFree]; omega
  have strideEq : entryStride (TeamSite.Processor.machine P lib) (w+1) n
      (prefixCapacity teams k reg w n+1+a) other (link ξ (other+1) n) = 2*literal α n+other*link ξ (other+1) n := by
    simp only [entryStride,literalEq]
  have fields : 2*literal α n+other*link ξ (other+1) n ≤ 3*H := by
    simpa only [Nat.add_sub_cancel] using input_fields_le hn hξ.le horder (other+1)
  have inner : innerWidth teams reg w e (w+1) ≤ (2*reg+686)*V := by
    simpa only [w,L,V,H,e,Nat.mul_assoc] using innerWidth_bound hr hn hH reg (D+1)
  have portBound : 3*H + innerWidth teams reg w e (w+1) ≤ n := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left 3 hHV) inner).trans ?_
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right V (by dsimp [C]; omega)).trans slots
  have hE : 2^e ≤ 4*H := (TeamSorting.padding_lt_twice (show 0 < 2*H by omega)).le.trans_eq (by ring)
  have ee : e ≤ 2^e := Nat.lt_two_pow_self.le
  have ddim : Nat.clog 2 teams ≤ V := (hd.trans hwide).trans hwV
  have slack : 10*V ≤ n := (Nat.mul_le_mul_right _ (by dsimp [C]; omega : 10 ≤ C)).trans slots
  change SiteGeometry P lib α ξ teams n other w e
  refine ⟨geo,by omega,by omega,?_,hpre,literalEq,strideEq,fields,?_⟩
  · have hi := (Nat.le_add_left _ _).trans portBound
    unfold innerWidth at hi
    omega
  · unfold Fits
    rw [strideEq]
    exact (Nat.add_le_add_right fields _).trans portBound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightEvents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP TeamSite TeamRAM TeamPrivateFragment TeamPrivateTape TeamContraction
open VPVNP.BurstRAM (Word)
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g width : ℕ} {F : Type*} [Field F]

omit [Field F] in
private theorem track_isSome {d : ℕ} {T : Table Q d} {n q t bs out u} (h : Run T n q t bs out u)
    (w : Q → (Fin d → Bool) → Bool → F) (fuel : ℕ) (hf : n < fuel) :
    (trackReturn T w fuel q t bs).isSome = out.isSome := by
  induction h generalizing fuel with
  | @stop q t ok sg op =>
    cases fuel with
    | zero => omega
    | succ f => cases ok <;> simp [trackReturn,op]
  | one op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)
  | two b op _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simpa only [trackReturn,op] using ih f (by omega)

/-- On a fetched native transition, the signed event weight times the processor's
correction is precisely the original finite-field value, even on a zero return. -/
theorem event_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s next : TeamOpcode.State width p r) (e : Event width)
    (adv : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign)) :
    eventWeight lib w fuel (TeamOpcode.prepare P pub s).1 e = (e.sign.value : F) * eventAdjustment lib w fuel (TeamOpcode.prepare P pub s).1 e := by
  rw [← TeamOpcode.prepare_action] at adv
  cases tag : (TeamOpcode.prepare P pub s).1 with
  | native | sign => simp [eventWeight,eventAdjustment]
  | call j addr len pc =>
    simp only [tag,TeamOpcode.Exit.action,Instr.advance] at adv
    split at adv <;> try contradiction
    obtain ⟨sg,eval,eq⟩ := Option.map_eq_some_iff.mp adv
    have hs : sg = e.sign := congrArg Prod.snd eq
    obtain ⟨n,hn,out,u,native,hsg⟩ := ((lib j).eval_iff ..).mp eval
    have hnz := track_isSome native (fun q h b => w j q (symbols (lib j).alphabet h) b) fuel hn
    unfold Macro.initial at hnz
    rw [trackReturn_eq] at hnz
    change (returned (lib j) (w j) fuel e).isSome = out.isSome at hnz
    rw [← hs,← hsg]
    cases out with
    | none =>
      have hz : returned (lib j) (w j) fuel e = none := by cases hz : returned (lib j) (w j) fuel e <;> simp_all
      simp [eventWeight,eventAdjustment,hz,TeamPrivateCall.sign,Sign.value,signBit]
    | some sg =>
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hnz
      cases sg <;> simp [eventWeight,eventAdjustment,hz,← hs,← hsg,TeamPrivateCall.sign,Sign.value,signBit,adjustment,signed]

/-- The processor's sign compensation multiplies over the true fetched private calls. -/
theorem pathProduct_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word width)
    (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) (fuel : ℕ)
    (s : TeamOpcode.State width p r) (es : List (Event width))
    (localSteps : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib w fuel s es = (pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib w fuel) s es := by
  induction es generalizing s with
  | nil => simp [pathProduct,foldEvents,pathWeight]
  | cons e es ih =>
    obtain ⟨_,next,adv,tail⟩ := localSteps
    simp only [pathProduct,foldEvents,adv,pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib w fuel s next e adv]
    have eq := ih next tail
    change foldEvents P pub lib fuel (eventWeight lib w fuel) next es = _ at eq
    rw [eq]
    unfold pathWeight
    ring

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency.Setup

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamSite TeamContraction
open BurstRAM (Word)
variable {teams w p r k a e m g : ℕ} {Q Γ : Type}
variable (cfg : Setup teams w p r k a e)

private theorem last_output (z : RawHistory teams r w e) :
    (List.ofFn z.frames).getLast? = some (z.frames cfg.finalIndex) := by
  have hne : List.ofFn z.frames ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
  rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn]
  rfl

/-- The endpoint-only local verifier is equivalent to full physical-history validity,
and its true guards imply every one of the declared native resource bounds. -/
theorem endpointChecks_iff_fuel (z : RawHistory teams r w e) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (clock : max 1 (fuel-1) ≤ cfg.privateClock) :
    cfg.EndpointChecks z ↔ let es := (List.ofFn z.blocks).flatten
      z.Valid cfg.program cfg.pub cfg.lib cfg.start cfg.block cfg.limit cfg.cap cfg.input cfg.width cfg.sorter
        es (es.map Event.choices) ∧ Within cfg.limit.val cfg.cap.val cfg.privateClock es := by
  let es := (List.ofFn z.blocks).flatten
  let j := cfg.finalIndex
  have endj : j.val+1 = teams := by dsimp [j,finalIndex]; have := cfg.positive; omega
  have last := cfg.last_output z
  have point := endpointRows_iff_pointwise cfg.program cfg.pub cfg.lib cfg.block cfg.limit cfg.cap cfg.first z.blocks z.frames
  constructor
  · rintro ⟨rows,halt,wires⟩
    have hs := point.mpr rows
    have hf := hs.final_frame (zero := rfl) last (halt j endj)
    have finalHalted : ∀ f, (List.ofFn z.frames).getLast? = some f → f.halted = true := by
      intro f he; rw [hf, Option.some.injEq] at he; subst f; rfl
    have charged := hs.charged cfg.pcs finalHalted
    have time := hs.last_elapsed last
    change (z.frames j).elapsed.val = 0+cost es at time
    have stop := (rows j).elapsed_cost.2
    have ne : List.ofFn z.blocks ≠ [] := mt List.ofFn_eq_nil_iff.mp cfg.positive.ne'
    have loc := hs.local_initial cfg.pcs ne finalHalted
    rw [hlib] at loc
    have choices := local_choice_bounds_pred cfg.program cfg.pub lib fuel loc
    refine ⟨⟨⟨rfl,charged,hf⟩,rfl,wires⟩,?_,endpoint_bursts hs,fun e he => (choices e he).trans clock⟩
    exact (Nat.zero_add _ ▸ time.symm).trans_le stop
  · rintro ⟨⟨⟨_,charged,hf⟩,_,wires⟩,_⟩
    refine ⟨point.mp charged.endpoints,?_,wires⟩
    intro i hi
    have eq : i = j := Fin.ext (by omega)
    subst i
    have he := Option.some.inj (last.symm.trans hf)
    rw [he]; rfl

end TeamSiteConsistency.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionSpelling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program p regs pub a} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

/-- Exactly the histories without an absorbed zero in any real processor have nonzero weight. -/
theorem rawWeight_ne_zero_iff (z : RawHistory teams regs w e) :
    z.weight ≠ 0 ↔ ∀ j, (chunkSign (some false) (z.blocks j)).isSome = true := by
  rw [rawWeight_prod,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  cases chunkSign (some false) (z.blocks j) with
  | none => decide
  | some b => cases b <;> decide

/-- A nonzero history specifies its physical scripts and terminal sign bits exactly;
only membership of those exact pairs in the actual replay-leaf sets remains to check. -/
theorem spells_exists_iff (z : RawHistory teams regs w e) (hz : z.weight ≠ 0) :
    (∃ s : SiteWitness G P lib pin ext team, Spells z s) ↔
      ∀ j, (chunkBits (z.blocks j), (chunkSign (some false) (z.blocks j)).getD false) ∈
        physicalLeaves G Layout.input (Processor.code P lib) Processor.negative Processor.start
          36 pin ext z.links team j := by
  have hs := (rawWeight_ne_zero_iff z).mp hz
  constructor
  · rintro ⟨⟨f,s⟩,h⟩
    obtain rfl : f = z.links := h.links
    intro j
    rw [h.bits j,h.sign j]
    exact (s j).property
  · intro h
    refine ⟨⟨z.links,fun j => ⟨_,h j⟩⟩,rfl,fun _ => rfl,?_⟩
    intro j
    cases eq : chunkSign (some false) (z.blocks j) with
    | none => have := hs j; simp [eq] at this
    | some b => simp [eq]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionSiteEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents
open scoped BigOperators Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable {M : Setup teams w p regs pub a e} {lib : Fin a → Macro Q Γ m g}
variable {G : Wiring R teams t d link inner n (Edge teams regs w e (w+1))}
variable {pin : Fin d → Bool} {ext : Exterior R teams link → Bool} {team : Fin (R+1)}

variable (b : SpellingBijection M G lib pin ext team)

/-- Every bit and sign agree pointwise under the physical-to-raw identification. -/
theorem SpellingBijection.spells_equiv (s : SiteWitness G M.program lib pin ext team) :
    Spells (b.rawEquiv s).val.val s := (b.sound s).choose_spec.1

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTraversalSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteTraversal

open VPVNP RAMTape TeamTapeHandoff TeamContraction.Wires TeamSiteConsistency TeamTapeSorting
open TeamSite TeamTapeInputRoute.Verify TeamEventRecords
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {w r k e d W p pub a m g : ℕ} {Q Γ : Type}

private theorem valid_same (hw : 2 ≤ W) (hc : 2^d*2^e < 2^W) (f : Fields d e W)
    (v : Word d) (xs ys : Word d → List (WordRecord W)) (eq : xs v = ys v) :
    valid hw hc f (rowInput e xs) v ↔ valid hw hc f (rowInput e ys) v := by
  have blocks : RAMSort.block (2+e) v.val (wire (rowInput e xs)) =
      RAMSort.block (2+e) v.val (wire (rowInput e ys)) := by
    funext i
    simp [RAMSort.block, wire, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
      Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt,eq]
  simp only [valid,blocks]

/-- The local memory post-pass and the complete physical sorting array agree exactly
on this owner's data. The time equality follows by counting charges along the shared
predecessor frames. -/
theorem sorted_iff_global (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (links : Edge r k w e (w+1) → Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (f : Frame w k) (elapsed : f.elapsed.val+1 = 1+blockOffset blocks j) :
    sorted hw hc input links j f (blocks j) ↔
      ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j) := by
  let slots := TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    TeamEventRecords.historySlots (f.elapsed.val+1) (blocks j)
  let xs (v : Word (Nat.clog 2 r)) := if v = primary j then slots else []
  let ys := padRows (realRows input blocks)
  have main : xs (primary j) = ys (primary j) := by
    simp [xs,slots,ys,padRows,realRows,primary,elapsed]
  have other (u : Word (Nat.clog 2 r)) (hu : secondary j = some u) : xs u = ys u := by
    unfold secondary at hu
    split at hu <;> try contradiction
    cases hu
    have notReal : ¬ j.val+r < r := by omega
    have neq : (⟨j.val+r,by assumption⟩ : Word (Nat.clog 2 r)) ≠ primary j := by
      intro h
      have hh := congrArg Fin.val h
      change j.val+r = j.val at hh
      have := j.isLt
      omega
    simp [xs,ys,padRows,notReal,neq]
  change (valid hw hc _ (rowInput e xs) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e xs) u) ↔
    valid hw hc _ (rowInput e ys) _ ∧ ∀ u, secondary j = some u → valid hw hc _ (rowInput e ys) u
  apply and_congr (valid_same hw hc _ _ _ _ main)
  exact forall_congr' fun u => imp_congr_right fun hu => valid_same hw hc _ _ _ _ (other u hu)

/-- Two fully checked histories with the same raw interior assignment and the same
physical choice spelling coincide. The argument uses the unique incoming frame at
each receiver and the actual native decoder for every local block. -/
theorem histories_unique_fuel (cfg : Setup r w p k pub a e) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (hlib : cfg.lib = TeamSiteEvents.macros lib fuel) (bound : max 1 (fuel-1) ≤ cfg.privateClock)
    (x y : cfg.Histories) (links : x.val.links = y.val.links)
    (bits : ∀ j, chunkBits (x.val.blocks j) = chunkBits (y.val.blocks j)) : x = y := by
  have hx := (cfg.endpointChecks_iff_fuel x.val lib fuel hlib bound).mpr x.property
  have hy := (cfg.endpointChecks_iff_fuel y.val lib fuel hlib bound).mpr y.property
  have incoming := same_inputs hx.2.2.1 (raw := (edgeEquiv x.val.links).1) (links ▸ hy.2.2.1)
  have eq (j : Fin r) : x.val.blocks j = y.val.blocks j ∧ x.val.frames j = y.val.frames j := by
    have left := hx.1 j
    have right := hy.1 j
    rw [← incoming] at right
    apply EndpointRow.determined cfg.program cfg.pub lib fuel cfg.block cfg.limit cfg.cap cfg.pcs _
      (bits := bits j)
    · simpa only [← hlib] using left
    · simpa only [← hlib] using right
  apply Subtype.ext
  obtain ⟨⟨xb,xf,xl⟩,xvalid⟩ := x
  obtain ⟨⟨yb,yf,yl⟩,yvalid⟩ := y
  exact (congrArg₂ (fun u v => RawHistory.mk u v xl) (funext fun j => (eq j).1) (funext fun j => (eq j).2)).trans
    (congrArg (RawHistory.mk yb yf) links)

end TeamSiteTraversal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape TeamSiteConsistency TeamContraction.Wires TeamSite TeamSiteEvents TeamTapeHandoff TeamSiteTraversal
open scoped Classical

variable {R teams t d link inner n p regs pub a e w m g : ℕ} {Q Γ : Type}
variable (M : Setup teams w p regs pub a e) (G : Wiring R teams t d link inner n (Edge teams regs w e (w+1)))
    (lib : Fin a → Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (team : Fin (R+1))

variable {M G lib pin ext team}

/-- Recover a complete checked history from any collection of actual local leaves on
one shared assignment. Replaying the exact finite branch bits makes this history unique. -/
theorem RowDictionary.history (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (s : SiteWitness G M.program lib pin ext team) : ∃! z : M.Histories, Spells z.val s := by
  let R' (j : Fin teams) (f : Frame w regs) (es : List (TeamRAM.Event w)) (out : Frame w regs) :=
    EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
    sorted M.width M.sorter M.input s.1 j f es ∧ chunkBits es = (s.2 j).val.1 ∧
      chunkSign (some false) es = some (s.2 j).val.2
  have find (j : Fin teams) (f : Frame w regs) (input : Reads (edgeEquiv s.1).1 M.first j f) :
      ∃ es out, R' j f es out ∧ Writes (edgeEquiv s.1).1 j out := by
    obtain ⟨es,out,row,guard,sort,bs,sign⟩ :=
      (localLaw s.1 j f input (s.2 j).val.1 (s.2 j).val.2).mp (s.2 j).property
    exact ⟨es,out,⟨row,sort,bs.symm,sign⟩,guard⟩
  obtain ⟨bs,input,out,frames,rows,last⟩ := collect (edgeEquiv s.1).1 M.first R' find
  obtain rfl : input = predecessor M.first out := (frameChecks_iff.mp frames).2
  let z : RawHistory teams regs w e := ⟨bs,out,s.1⟩
  have checks : M.EndpointChecks z := by
    refine ⟨fun j => (rows j).1,last,frames,?_⟩
    intro j
    exact (sorted_iff_global M.width M.sorter M.input s.1 bs j (predecessor M.first out j)
      (elapsed M (fun j => (rows j).1) j)).mp (rows j).2.1
  let hist : M.Histories := ⟨z,(M.endpointChecks_iff_fuel z lib fuel hlib clock).mp checks⟩
  have spelled : Spells hist.val s := ⟨rfl,fun j => (rows j).2.2.1,fun j => (rows j).2.2.2⟩
  refine ⟨hist,spelled,?_⟩
  intro other hother
  exact histories_unique_fuel M lib fuel hlib clock other hist (hother.links.symm.trans spelled.links)
    (fun j => (hother.bits j).trans (spelled.bits j).symm)

/-- Conversely, each nonzero genuine checked history contributes its prescribed raw
links, sign and script to the actual leaf set on every real processor. -/
theorem RowDictionary.witness (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock)
    (z : M.NonzeroHistories) : ∃ s : SiteWitness G M.program lib pin ext team, Spells z.val.val s := by
  apply (spells_exists_iff z.val.val z.property).mpr
  have checks := (M.endpointChecks_iff_fuel z.val.val lib fuel hlib clock).mpr z.val.property
  obtain ⟨rows,last,frames,owners⟩ := checks
  intro j
  let f := predecessor M.first z.val.val.frames j
  have both := frame_conditions (edgeEquiv z.val.val.links).1 M.first _ _ frames last j
  apply (localLaw _ j f both.1 ..).mpr
  refine ⟨_,_,rows j,both.2,(sorted_iff_global M.width M.sorter M.input _ _ j f (elapsed M rows j)).mpr (owners j),rfl,?_⟩
  have good := (rawWeight_ne_zero_iff z.val.val).mp z.property j
  cases eq : chunkSign (some false) (z.val.val.blocks j) with
  | none => simp [eq] at good
  | some b => rfl

/-- The actual local replay dictionary suffices for the global signed identification.
The native shared-memory execution, scheduler and link uniqueness all follow from
the physical endpoint, frame and sorter checks. -/
theorem RowDictionary.bijection (localLaw : RowDictionary M G lib pin ext team)
    (fuel : ℕ) (hlib : M.lib = macros lib fuel) (clock : max 1 (fuel-1) ≤ M.privateClock) :
    SpellingBijection M G lib pin ext team :=
  ⟨localLaw.history fuel hlib clock,localLaw.witness fuel hlib clock⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowSupply
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

private theorem model_cast {bits sg pass pass' T T'} (h : X.Model bits sg pass T)
    (he : pass ↔ pass') (ht : T ≤ T') : X.Model bits sg pass' T' := by
  have h' := propext he
  subst pass'
  obtain ⟨t,time,q,out,b,rest⟩ := h
  exact ⟨t,time.trans_le ht,q,out,b,rest⟩

/-- A genuine typed endpoint row has the full physical model, whether live or propagated. -/
theorem Context.forward (fuel : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  cases hf : X.frame with
  | live pc regs elapsed => exact X.forward_live fuel pc elapsed regs hf cert
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply model_cast X (X.halted_model elapsed hf)
    · cases h : X.last <;> simp [Endpoint.haltValid,Context.guard,h,safe,Frame.halted]
    · unfold Context.cost Budget.endpoint; omega

private theorem invalid (bits : List Bool) (q : Endpoint.Label P Q m g) {t out}
    (hr : StackRuns (replay (Endpoint.code P lib)) t (.startup X.last (Startup.entry p r),bits)
      (X.base ∘ endpoint) (q,[]) out)
    (bad : Endpoint.code P lib q = .halt false) (away : ∀ sg, q ≠ .done sg) :
    X.Model bits none False (X.preludeTicks+t+1) := by
  have pre := replay_segment X.startupRun bits
  have endRun := endpoint_replay P lib hr X.base rfl
  have eq : code P lib (.block q) = .halt false := by
    cases q with
    | done sg => exact (away sg rfl).elim
    | _ => simp only [code,bad,StackOp.rename]
  exact ⟨_,by omega,_,_,false,pre.trans endRun,eq,by simp,fun z => by simp [Checked],by simp⟩

private theorem invalidStartup (fuel : ℕ) (u : Supply) (bad : Startup.result p X.frame X.limit = .reject) :
    X.Supplied fuel u := by
  obtain ⟨t,_,pre⟩ := Endpoint.predecessor_run P lib X.last X.fits X.pub X.frame X.block X.limit X.cap
    [] [] (X.base ∘ endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using X.startup)
  rw [bad] at pre
  exact Or.inl ⟨[],none,_,prefix_nil _,invalid X [] .invalid pre rfl (by simp)⟩

private theorem suppliedLive (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply)
    (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    X.Supplied fuel u := by
  let c := X.window elapsed
  let base := X.loopBank s elapsed
  have safety := X.windowSafe elapsed safe
  obtain ⟨es,z,fin,v,h⟩ := exists_run P X.pub lib fuel s c u safety bound
  have ch := h.chunk
  have stopped := h.stopped
  have pre := h.prefix
  have finish (out : Frame w r) (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
      X.Supplied fuel u := Or.inr ⟨es,out,pre,cert,X.forward fuel es out cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    obtain ⟨t,q,b,_,run,bad,_⟩ := h.replay P X.pub lib fuel (some false) X.initial base []
      safety (X.loopBank_clock ..) (X.loopBank_work ..) X.space
    rw [List.append_nil] at run
    obtain ⟨time,_,z',out,hend,halt,away,_⟩ := Endpoint.live_reject P lib X.last X.fits X.pub s
      X.block X.limit elapsed X.cap safe [] (chunkBits es) [] (X.base ∘ endpoint)
      (by simpa only [List.append_nil,Function.comp_assoc,frame] using X.startup) t q b run bad.1 bad.2
    exact Or.inl ⟨chunkBits es,none,_,pre,invalid X _ z' hend halt away⟩

/-- Complete supply interpretation for arbitrary typed predecessor frames, including
word-PC values outside the fixed instruction table and already halted predecessors. -/
theorem Context.supply (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply) : X.Supplied fuel u := by
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases hf : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact suppliedLive X fuel bound u ⟨pc,regs⟩ elapsed (by simpa only [eq] using hf) ok
      · apply invalidStartup X fuel u
        simp [Startup.result,hf,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
        rw [hf]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,X.forward fuel [] _ cert⟩
  · apply invalidStartup X fuel u
    simp [Startup.result,safe]

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowIff
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamContraction.Replay

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Every accepting leaf of the signed raw input is exactly a native guarded row
with the supplied incident frame, consistent memory records and the same sign. -/
theorem Context.row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (negativeBit : Bool) :
    (bits,negativeBit) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some negativeBit) :=
  X.leaf_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits negativeBit

/-- The terminal consistency witness includes paths whose private sign is zero.
It always reaches the actual unmasked successful sorter row. -/
theorem Context.checked_row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg :=
  X.checked_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits sg

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteProcessorRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamTapeHandoff Filter

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Native endpoint validation bounds the charged events by this row's actual
initial local countdown, including already halted predecessor frames. -/
theorem Context.charge_le (fuel : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    TeamTapeHandoff.cost es ≤ X.block.val := by
  cases frame : X.frame with
  | accepted elapsed =>
    rw [frame] at certificate
    obtain ⟨rfl,_,_⟩ := certificate
    exact Nat.zero_le _
  | live word regs elapsed =>
    rw [frame] at certificate
    obtain ⟨ok,pc,z,fin,_,chunk,_⟩ := certificate
    exact (chunk.clock (X.windowSafe elapsed ok)).1

/-- The total physical budget covers the row cost when its executed prefix is
bounded by the input parser and word/frame loader costs. -/
theorem Context.cost_le_total (dataLength : ℕ) (prefixBound : X.preludeTicks ≤
      Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total r k n d e w dataLength body (X.slots es).length X.last := by
  unfold Context.cost Budget.total
  omega

/-- At every sufficiently large length, one clock covers all measured physical
rows and every endpoint certificate. The threshold depends on the fixed machine
architecture. The words, processor roles, inputs, and histories may all vary. -/
theorem eventually_row_clock (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Context P lib n d e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (nativeCost w m g fuel es) es) := by
  filter_upwards [Budget.eventually_chunk_clock r k m g] with n clock
  intro d e w X fuel dataLength block dim data native front es out certificate
  have ticks := (X.charge_le fuel certificate).trans block
  exact (X.cost_le_total dataLength front _ es).trans
    (clock es (X.slots es).length X.last X.hw X.hB dim data native ticks)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteRowChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamSite TeamSite.Processor
open TeamSiteTraversal (Reads Writes)

variable {pc reg k routines m g R r w a n e : ℕ} {Q Γ : Type}
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {S : SiteData R r reg k w a} {u : Fin (R+1)} {j : Fin r}
    {int : Wires.Edge r reg w e (w+1) → Bool} {f : Frame w reg}
    {raw data : List Bool} {address : ℕ} {X : Row.Context P lib n (Nat.clog 2 r) e w}

/-- The traversal predicate reads exactly the sender or public frame chosen by the
real local processor. At the first site this uses injectivity of the frame bits. -/
theorem ingress_eq_iff (start f : Frame w reg) (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) :
    f.bits = ingress start int j ↔ Reads (Wires.edgeEquiv int).1 start j f := by
  by_cases first : j.val = 0
  · simp only [ingress,Reads,first,ite_true]
    exact Frame.bits_injective.eq_iff
  · simp only [ingress,Reads,first,ite_false]

/-- The actual guard for a proposed endpoint is the traversal's full frame comparison
at an interior owner and its accepting-halt test at the last owner. -/
theorem RowInstalled.guard_iff (h : RowInstalled S u j int f raw data address X) (out : Frame w reg) :
    X.guard out = true ↔ Writes (Wires.edgeEquiv int).1 j out := by
  have bound := j.isLt
  by_cases interior : j.val+1 < r
  · have later : j.val+1 ≠ r := by omega
    simp [Row.Context.guard,h.lastEq,last,later,h.outgoing,egress,Writes,interior]
  · have final : j.val+1 = r := by omega
    simp [Row.Context.guard,h.lastEq,last,final,Writes]

/-- The two real sorting lanes read the chronological probes for exactly this owner,
starting at its global input address and at the tick of the decoded predecessor. -/
theorem RowInstalled.sorted_iff (h : RowInstalled S u j int f raw data address X)
    (rows : Fin r → List Bool) (source : data = rows j)
    (offset : address = TeamTapeInputEmit.rowStart rows j) (es : List (TeamRAM.Event w)) :
    X.sorted es ↔ TeamSiteTraversal.sorted X.hw₂ X.capacity rows int j f es := by
  have eq : X.rows es = fun v => if v = Wires.primary j then
      TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart rows j) (rows j) ++
        TeamEventRecords.historySlots (f.elapsed.val+1) es else [] := by
    funext v
    simp only [Row.Context.rows,Row.Context.slots,h.primaryEq,h.initialEq,h.frameEq,source,offset,chunkSlots]
  simp only [Row.Context.sorted,TeamSiteTraversal.sorted,eq,h.primaryEq,h.secondaryEq,h.fieldsEq]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProcessorInstallation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamSite TeamSite.Processor TeamScales Filter

variable {pc reg k routines m g teams other n e w d : ℕ} {Q Γ : Type} [Fintype Q]
variable {P : TeamOpcode.Program pc reg k routines} {lib : Fin routines → Macro Q Γ m g}
variable {α ξ : ℝ}

/-- The actual parsed row length equals the charged stride for arbitrary exterior
bits and arbitrary optional pin assignments. -/
theorem SiteGeometry.input_length (geo : SiteGeometry P lib α ξ teams n other w e)
    (S : SiteData other teams reg k w (siteFree P lib α teams w n)) (u : Fin (other+1)) (j : Fin teams)
    (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d (link ξ (other+1) n) n e geo.fits
    let F := G.processorFields u pin ext ibase hbase starbase
    (F.row j).length = 2*literal α n+other*link ξ (other+1) n := by
  intro G F
  apply (F.row_length j).trans
  let t := entryLiteral (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n)
  change t+(other+1-1)*link ξ (other+1) n+t = _
  have he : t = literal α n := geo.literalSize
  rw [he,Nat.add_sub_cancel]; ring

/-- The universal clock covers every row at the validated numerical geometry. -/
theorem SiteGeometry.measured_of_clock (geo : SiteGeometry P lib α ξ teams n other w e)
    (clock : ∀ (X : Row.Context P lib n (Nat.clog 2 teams) e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+Nat.clog 2 teams ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost reg k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (Row.nativeCost w m g fuel es) es)) : geo.measured := by
  intro S hBlock fuel hfuel d u j pin ext int ibase hbase starbase f incoming G F stride
  have len : (F.row j).length = stride := geo.input_length S u j pin ext ibase hbase starbase
  have localCap : stride ≤ 3*block ξ n := geo.localInput
  have atEnd : (j.val+1)*stride ≤ 2^w :=
    (Nat.mul_le_mul j.isLt localCap).trans geo.baseline.header
  have hwidth := geo.baseline.width
  have dim := geo.dimensions
  have prepare := siteRowContext P lib S d (link ξ (other+1) n) n e geo.fits (by omega)
    geo.baseline.localSort (by omega) geo.widened geo.comparators geo.baseline.sorter geo.baseline.pcs
    u j pin ext int ibase hbase starbase f incoming
  change (2*(j.val*(entryStride (Processor.machine P lib) (w+1) n
    (prefixCapacity teams k reg w n+1+siteFree P lib α teams w n) other (link ξ (other+1) n)) + (F.row j).length) ≤ 2^(w+1)) →
    2*(F.row j).length + 2*S.block.val ≤ 4*2^e → _ at prepare
  rw [geo.stride] at prepare
  obtain ⟨X,hX⟩ := prepare
    (by rw [len,pow_succ]; change 2*(j.val*stride+stride) ≤ 2^w*2; rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_left 2 atEnd).trans_eq (Nat.mul_comm ..))
    (by rw [len,hBlock]; have := geo.baseline.rowCapacity; omega)
  have hn : block ξ n ≤ n := by have h₁ := geo.baseline.rowCapacity; have h₂ := geo.baseline.localSort; omega
  exact ⟨X,hX,clock X fuel _ (hX.blockEq ▸ hBlock ▸ hn) dim hX.dataWithin hfuel hX.prefix_le⟩

/-- Uniform instantiation of the quantitative team layout and the whole physical row clock.
The positive team exponent is fixed before the RAM program. Every permitted team size and
every setting of the optional pins, public data and exterior/interior bits is covered. -/
theorem eventually_measured_sites (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
        (Wires.sortExponent (block ξ n)), geo.measured := by
  obtain ⟨ω,hω,hgeom⟩ := eventually_siteGeometry D hα hξ hsmall horder
  refine ⟨ω,hω,?_⟩
  intro pc reg k routines m g Q Γ inst P lib
  filter_upwards [hgeom P lib,Row.eventually_row_clock P lib] with n geometry clock
  intro teams hr bound other
  have geo := geometry teams hr bound other
  exact ⟨geo,geo.measured_of_clock (fun X => clock X)⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProcessorUniform
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open TeamScales Wires Filter

private theorem eventually_port_ratio (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (hsmall : ξ < 3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams →
      (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
      let w := logWidth teams n^D
      c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n := by
  obtain ⟨ω,hω,cap⟩ := eventually_sorting_links (D+2) hξ
  refine ⟨ω,hω,fun reg c => ?_⟩
  filter_upwards [cap (c*(2*reg+686)),eventually_ge_atTop 1] with n hc hn
  intro teams ht bound w
  have H : 0 < block ξ n := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n : ℝ))
      (show 0 ≤ 1-ξ/3 by linarith)
  exact (Nat.mul_le_mul_left c (innerWidth_bound ht hn H reg D)).trans
    (by simpa only [Nat.mul_assoc] using hc teams ht bound)

/-- Uniform quantitative installation at the full processor range of §§7.1–7.2.
The logarithmic allowance `γ` can be `Δ/100`. The arbitrary constant multiple
in the second conjunct expresses the physical per-site interior port count as
`o(n)` uniformly in the team size. The third conjunct constructs the actual
word/register/clock geometry and verifies the physical path clock. -/
theorem uniform_installation (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3)
    (hξ : 0 < ξ) (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        (logWidth teams n : ℝ)^logDegree ≤ (n : ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*innerWidth teams reg w (sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
        (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : SiteGeometry P lib α ξ teams n other (logWidth teams n^(D+1))
          (sortExponent (block ξ n)), geo.measured) := by
  obtain ⟨u,hu,logs⟩ := exists_polylog_budget logDegree hγ
  obtain ⟨v,hv,ports⟩ := eventually_port_ratio (D+1) hξ (by linarith)
  obtain ⟨z,hz,measured⟩ := eventually_measured_sites D hα hξ hsmall horder
  let ω := min u (min v z)
  refine ⟨ω,lt_min hu (lt_min hv hz),?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn (min_le_left ..) bound)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_left ..)) bound)
  · intro pc reg k routines m g Q Γ inst P lib
    filter_upwards [measured P lib,eventually_ge_atTop 1] with n cap hn
    intro teams ht bound
    exact cap teams ht (admissible_smaller hn ((min_le_right ..).trans (min_le_right ..)) bound)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorFrames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
theorem rowProduct_live (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (fits : p ≤ 2^w) (es : List (TeamRAM.Event w)) :
    rowProduct P pub lib weights fuel (.live (packed w s.pc.val) s.reg elapsed) es =
      pathProduct P pub lib weights fuel s es := by
  have he := packed_val (s.pc.isLt.trans_le fits)
  have hp : (packed w s.pc.val).val < p := by rw [he]; exact s.pc.isLt
  simp only [rowProduct,hp,dite_true]
  congr 1
  have eq : (⟨(packed w s.pc.val).val,hp⟩ : Fin p) = s.pc := Fin.ext he
  rw [eq]

omit [Fintype F] in
private theorem chunk_append (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (ch : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) (suffix : List (TeamRAM.Event w)) :
    pathProduct P pub lib weights fuel s (es++suffix) =
      pathProduct P pub lib weights fuel s es * pathProduct P pub lib weights fuel z suffix := by
  induction ch with
  | nil => simp [pathProduct,foldEvents]
  | cons _ adv _ _ _ ih =>
    simpa only [List.cons_append,pathProduct,foldEvents,adv,mul_assoc] using congrArg (eventWeight lib weights fuel _ _ * ·) ih

private theorem accepted_tail {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap elapsed : Word w} {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (check : EndpointRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rows ih =>
    cases frames with
    | nil => exact check.elim
    | cons f fs =>
      obtain ⟨⟨rfl,_,rfl⟩,rest⟩ := check
      exact ih rest

omit [Fintype F] in
/-- Across all true incoming frames, multiplying the local field products is the
field product of the complete chronological event list on the original registers. -/
theorem product_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (fits : p ≤ 2^w) (H limit cap : Word w)
    (start : TeamOpcode.State w p r) (blocks : Fin teams → List (TeamRAM.Event w)) (outs : Fin teams → Frame w r)
    (checked : EndpointRows P pub (macros lib fuel) H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn blocks) (List.ofFn outs)) :
    (∏ j : Fin teams, rowProduct P pub lib weights fuel (predecessor (initial (packed w start.pc.val) start.reg) outs j) (blocks j)) =
      pathProduct P pub lib weights fuel start (List.ofFn blocks).flatten := by
  have aux (N : ℕ) (first : Frame w r) (rows : Fin N → List (TeamRAM.Event w)) (fs ins : Fin N → Frame w r)
      (hd : ∀ j, j.val = 0 → ins j = first) (adj : ∀ i j, j.val = i.val+1 → ins j = fs i)
      (rowsOK : EndpointRows P pub (macros lib fuel) H limit cap first (List.ofFn rows) (List.ofFn fs))
      (firstFits : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p) :
      (∏ j : Fin N, rowProduct P pub lib weights fuel (ins j) (rows j)) =
        rowProduct P pub lib weights fuel first (List.ofFn rows).flatten := by
    induction N generalizing first with
    | zero =>
      cases first with
      | accepted => simp [rowProduct]
      | live word regs elapsed => simp [rowProduct,firstFits word regs elapsed rfl,pathProduct,foldEvents]
    | succ N ih =>
      rw [List.ofFn_succ,List.ofFn_succ] at rowsOK
      obtain ⟨here,later⟩ := rowsOK
      have nextFits : ∀ word regs elapsed, fs 0 = .live word regs elapsed → word.val < p := by
        intro word regs elapsed outEq
        cases first with
        | accepted t =>
          have he := here.2.2
          rw [outEq] at he; contradiction
        | live word₀ regs₀ t =>
          obtain ⟨_,_,z,fin,_,_,he⟩ := here
          rcases he with ⟨_,h⟩ | ⟨_,h⟩
          · rw [outEq] at h; contradiction
          · rw [outEq] at h
            have eq := (Frame.live.inj h).1
            rw [eq,packed_val (z.pc.isLt.trans_le fits)]
            exact z.pc.isLt
      have sub := ih (fs 0) (fun j => rows j.succ) (fun j => fs j.succ) (fun j => ins j.succ)
        (fun j h => adj 0 j.succ (by simp [h])) (fun i j h => adj i.succ j.succ (by simp [h])) later nextFits
      rw [Fin.prod_univ_succ,hd 0 rfl,sub,List.ofFn_succ,List.flatten_cons]
      cases first with
      | accepted t =>
        obtain ⟨he,_,h⟩ := here
        simp [h,rowProduct]
      | live word regs elapsed =>
        obtain ⟨_,pc,z,fin,hword,ch,he⟩ := here
        rw [hword]
        let s : TeamOpcode.State w p r := ⟨pc,regs⟩
        rw [rowProduct_live P pub lib weights fuel s elapsed fits, rowProduct_live P pub lib weights fuel s elapsed fits,
          chunk_append P pub lib weights fuel ch]
        rcases he with ⟨_,h⟩ | ⟨_,h⟩
        · rw [h] at later ⊢
          simp [s,accepted_tail later,rowProduct,pathProduct,foldEvents]
        · rw [h,rowProduct_live P pub lib weights fuel z fin.elapsed fits]
  let first := initial (packed w start.pc.val) start.reg
  have frames := native_frame_checks first outs
  have hf : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p := by
    intro word regs elapsed h
    have he := (Frame.live.inj h).1
    rw [← he,packed_val (start.pc.isLt.trans_le fits)]
    exact start.pc.isLt
  exact (aux teams first blocks outs (predecessor first outs) frames.initial frames.adjacent checked hf).trans
    (rowProduct_live P pub lib weights fuel start 0 fits _)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorTeamValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape UniversalMachine TeamSite TeamContraction TeamSiteConsistency TeamSiteEvents
open TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {R teams t d link inner n p r k a e w m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
variable (M : Setup teams w p r k a e) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (G : Wiring R teams t d link inner n (Wires.Edge teams r w e (w+1)))
variable (pin : Fin d → Bool) (ext : Exterior R teams link → Bool) (u : Fin (R+1))

omit [Fintype Q] in
/-- The row values and the original physical/signed path dictionary identify each
entire team's field product with the actual finite-field RAM path sum. -/
theorem witnesses_sum (fuel : ℕ) (hlib : M.lib = macros lib fuel) (hclock : max 1 (fuel-1) ≤ M.privateClock)
    (dictionary : RowDictionary M G lib pin ext u) (values : RowValues M lib weights G pin ext u fuel) :
    (∑ s : SiteWitness G M.program lib pin ext u, ∏ j, leafValue M.program lib weights G pin ext s.1 u j (s.2 j)) =
      nativeSum M lib weights fuel := by
  let b := dictionary.bijection fuel hlib hclock
  let := Fintype.ofFinite M.Paths
  have sumNZ : nativeSum M lib weights fuel =
      ∑ z : NonzeroPath M.machine M.limit.val M.cap.val M.privateClock, pathProduct M.program M.pub lib weights fuel M.start z.val.val := by
    unfold nativeSum
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z : M.Paths => pathWeight z.val ≠ 0)
      (fun z => pathProduct M.program M.pub lib weights fuel M.start z.val)]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro z _
    have zero : pathWeight z.val.val = 0 := not_ne_iff.mp z.property
    have loc := (TeamRAM.execute_spec z.val.property.1).1
    change TeamRAM.Local (M.program.fetch M.pub M.lib) M.start z.val.val at loc
    rw [hlib] at loc
    rw [pathProduct_eq _ _ _ _ _ _ _ loc,zero,Int.cast_zero,zero_mul]
  rw [sumNZ]
  apply Finset.sum_equiv b.nativeEquiv (by simp)
  intro s _
  let z := b.rawEquiv s
  have spelled := b.spells_equiv s
  let raw := z.val.val
  obtain ⟨rows,last,frames,owners⟩ := (M.endpointChecks_iff_fuel raw lib fuel hlib hclock).mpr z.val.property
  let ins := predecessor M.first raw.frames
  have site (j : Fin teams) : leafValue M.program lib weights G pin ext s.1 u j (s.2 j) =
      rowProduct M.program M.pub lib weights fuel (ins j) (raw.blocks j) := by
    have f := frame_conditions (Wires.edgeEquiv raw.links).1 M.first ins raw.frames frames last j
    have checked := (sorted_iff_global M.width M.sorter M.input raw.links raw.blocks j (ins j)
      (OAI.Computability.BorderVNP.TeamContraction.elapsed M rows j)).mpr (owners j)
    have good := (rawWeight_ne_zero_iff raw).mp z.property j
    have native := values raw.links j (ins j) f.1 (raw.blocks j) (raw.frames j) (rows j) f.2 checked good
    have linkEq : s.1 = raw.links := spelled.links
    have tapeEq : chunkBits (raw.blocks j) = (s.2 j).val.1 := spelled.bits j
    rw [← linkEq,tapeEq] at native
    let E := FieldStack.leafEquiv (Processor.code M.program lib) (factor lib weights) terminal Processor.negative (n^36)
      Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext s.1 u j)) 1
    exact FieldReplay.output_unique _ _ _ _ _ (s.2 j).val.1 (E (s.2 j)).property native
  have all := (endpointRows_iff_pointwise ..).mpr rows
  rw [hlib] at all
  exact (Finset.prod_congr rfl fun j _ => site j).trans (product_rows M.program M.pub lib weights fuel M.pcs
    M.block M.limit M.cap M.start raw.blocks raw.frames all)

variable {Edge : Type}

/-- The physical team sum is over the same finite set of signed-site witnesses,
with the field output supplied by each unique instrumented replay. -/
theorem eventually_witnesses (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ (R teams t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R teams t d link inner n Edge), G.program = programPrefix (machine P lib weights) → ∀ pin ext u,
      FieldTeam.fieldValue G F pin ext u = ∑ s : SiteWitness G P lib pin ext u, ∏ j, leafValue P lib weights G pin ext s.1 u j (s.2 j) := by
  filter_upwards [FieldTeam.eventually_replay_value Layout.input 36 (by decide) (by decide)
    (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro R teams t d link inner Edge _ G h pin ext u
  rw [hn _ _ _ _ _ _ _ G h]
  refine Eq.trans ?_ (Fintype.sum_sigma' (fun (int : Edge → Bool) (xs : (j : Fin teams) → ↥(physicalLeaves G
    Layout.input (Processor.code P lib) Processor.negative Processor.start 36 pin ext int u j)) =>
      ∏ j, leafValue P lib weights G pin ext int u j (xs j))).symm
  apply Finset.sum_congr rfl
  intro int _
  let E := Equiv.piCongrRight (fun j : Fin teams => FieldStack.leafEquiv (Processor.code P lib) (factor lib weights)
    terminal Processor.negative (n^36) Processor.start (StackCompiler.labeledInput Layout.input (G.input pin ext int u j)) 1)
  exact (E.sum_comp (fun xs => ∏ j, (xs j).val.2)).symm

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorInstallation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSiteEvents TeamContraction TeamSiteConsistency
open TeamContraction.ProcessorSlots TeamSiteTraversal TeamTapeHandoff Filter
open scoped BigOperators Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1000000 in
/-- For every bounded native routine and valid physical dimensions, the actual
field team sum equals its adaptive finite-field RAM execution on the initialized
header. The native private bound is n²⁵ transitions plus one halt check. -/
theorem eventually_installed (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g)
    (weights : Returns Q Γ F m routines) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith (machine P lib weights) reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      (∀ j vs, vs.length ≤ S.burst.val → (lib j).bounded (n^25+1) (vs : List (Word w))) →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith (machine P lib weights) P S d link n e fit
        let fields := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (fields.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) fields.row own
          FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1) := by
  filter_upwards [Processor.Row.eventually_row_clock P lib, eventually_witnesses P lib weights, eventually_ge_atTop 1] with n rowClock readout hn
  intro R r w a d link e S fit hr geo hw hd hL hH bounded u pin ext ibase hbase starbase G fields own M
  let physical := machine P lib weights
  let fuel := n^25+1
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart fields.row j := by
    apply Eq.trans _ (processor_rowStart fields j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit+R*link = (lit+((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]
    ac_rfl
  have lookup (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg)
      (received : Reads (Wires.edgeEquiv int).1 M.first j f) :
      ∃ X : Processor.Row.Context P lib n (Nat.clog 2 r) e w,
        RowInstalled S u j int f (List.ofFn (G.word pin ext int u j)) (fields.row j) (j.val*stride) X ∧
        X.raw = G.input pin ext int u j ∧
        X.coversClock fuel (n^36) (fun es => X.cost (Processor.Row.nativeCost w m g fuel es) es) := by
    have incoming := (ingress_eq_iff (S.start P u) f int j).mpr received
    have room := row_input_size fields.row M.header j
    rw [← offset j] at room
    have space : 2*(fields.row j).length+2*S.block.val ≤ 4*2^e := by
      have h := own j
      have r := geo.rowCapacity
      omega
    obtain ⟨X,hX⟩ := siteRowContextWith physical P lib S d link n e fit (by have := geo.width; omega)
      geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext int ibase hbase starbase f incoming room space
    exact ⟨X,hX,hX.rawEq.trans (G.read_bits pin ext (fun _ => int) u j),rowClock X fuel (fields.row j).length
      (hX.blockEq ▸ hH) hd hX.dataWithin le_rfl hX.prefix_le⟩
  have dict : RowDictionary M G lib pin ext u := by
    intro int j f recv bits neg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.row_iff fuel (n^36) bound clock bits neg
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have checked : CheckedDictionary M G lib pin u ext := by
    intro int j f recv bits sg
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have bound (j : Fin routines) (vs : List (Word w)) (len : vs.length ≤ X.cap.val) : (lib j).bounded fuel vs := bounded j vs (hX.capEq ▸ len)
    have row := X.checked_row_iff fuel (n^36) bound clock bits sg
    unfold Processor.Row.Context.checkedRun at row
    rw [raw] at row
    refine row.trans ?_
    unfold Processor.Row.Context.certified
    simp only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq,hX.guard_iff,hX.sorted_iff fields.row rfl (offset j)]
    rfl
  have values : RowValues M lib weights G pin ext u fuel := by
    intro int j f recv es out cert write sort nonzero
    obtain ⟨X,hX,raw,clock⟩ := lookup int j f recv
    have pm : M.program = P := rfl
    have pubM : M.pub = S.publicWords u := rfl
    have libM : M.lib = macros lib fuel := rfl
    have hb : M.block = S.block := rfl
    have hl : M.limit = S.limit := rfl
    have hcap : M.cap = S.burst := rfl
    rw [pm,pubM,libM,hb,hl,hcap] at cert
    rw [pm,pubM]
    have hc : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out := by
      simpa only [hX.pubEq,hX.blockEq,hX.limitEq,hX.capEq,hX.frameEq] using cert
    have run := row_leaf P lib weights X fuel (n^36) es out hc ((hX.guard_iff out).mpr write)
      ((hX.sorted_iff fields.row rfl (offset j) es).mpr sort) nonzero (clock es out hc)
    simpa only [raw,hX.pubEq,hX.frameEq] using run
  have limit : max 1 (fuel-1) ≤ M.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    have := Nat.pow_pos (by omega : 0 < n) (n := 25)
    omega
  refine ⟨?_,dict.bijection fuel rfl limit,checked,values⟩
  have sum := witnesses_sum M lib weights G pin ext u fuel rfl limit dict values
  have hm : M.program = P := rfl
  rw [hm] at sum
  have evaluated := readout R r _ d link _ (Wires.Edge r reg w e (w+1)) G rfl pin ext u
  refine evaluated.trans (Eq.trans ?_ sum)
  apply Finset.sum_congr
  · ext s; simp only [Finset.mem_univ]
  · intro s _; rfl

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical

private theorem start_le (physical : Program) (args regs teams w n : ℕ) (hr : 0 < teams)
    (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStartWith physical teams args regs w n ≤ ((programPrefix physical).length+args+regs+48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.log_dominates hr hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix physical).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  unfold freeStartWith FiniteBoot.offset entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1+(2*Nat.clog 2 (n+1)+1))+
    ((args+8)*w+2+(1+(regs+2)*w)+(2*Nat.clog 2 (n+1)+1)+2*(2*Nat.clog 2 teams+1)+1+1))) ≤ (len+args+regs+48)*w
  nlinarith

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

/-- Replace the fixed finite processor description while retaining the same RAM and
sorter geometry. The new description and its complete startup header fit the literal. -/
theorem Scale.of_reserved (physical : Program) (geo : SiteGeometry P lib α ξ teams n other w e)
    (reserved : 2*freeStartWith physical teams k reg w n ≤ literal α n) :
    Scale physical pc reg k α ξ teams n other w e := by
  let free := freeWidth physical α k reg teams w n
  have litEq : entryLiteral physical (w+1) n (prefixCapacity teams k reg w n+1+free) = literal α n := by
    unfold freeWidth freeStartWith FiniteBoot.offset entryLiteral at *
    dsimp only [free,freeWidth,freeStartWith,FiniteBoot.offset,entryLiteral]
    omega
  have fit := geo.fits
  unfold Fits at fit
  rw [geo.stride] at fit
  refine ⟨geo.baseline,geo.dimensions,geo.widened,geo.comparators,reserved,litEq,geo.localInput,?_⟩
  unfold fitsWith entryStride
  rw [litEq]
  exact fit

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

set_option maxHeartbeats 1000000 in
/-- Finite-field form of the team simulation of Lemma 7.1. The team-size exponent
is chosen before the finite field, RAM, private routines and all field return values.
The interior-bit budget is sublinear uniformly over these positive team sizes. -/
theorem reductionHelper3e5f6465d807 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  obtain ⟨v,hv,logs,ports,sites⟩ := uniform_installation D logDegree hα hξ hsmall horder hγ
  obtain ⟨u,hu,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro pc reg k a m g Q Γ _ F _ _ P lib weights
    let physical := machine P lib weights
    let C := 2*((programPrefix physical).length+k+reg+48)
    filter_upwards [sites P lib,cap C,eventually_installed P lib weights,eventually_ge_atTop 1] with n atSite room installed hn
    intro teams hr batch other
    let W := logWidth teams n^(D+1)
    let E := Wires.sortExponent (block ξ n)
    obtain ⟨orig,_⟩ := atSite teams hr (admissible_smaller hn (min_le_right ..) batch) other
    have budget := (room teams hr (admissible_smaller hn (min_le_left ..) batch)).1
    have hL := (OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.log_dominates hr hn).1
    have hwide : logWidth teams n ≤ W := by simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
    have hpre := Nat.mul_le_mul_left 2 (start_le physical k reg teams W n hr hn hwide)
    have hreserved : 2*freeStartWith physical teams k reg W n ≤ literal α n := hpre.trans (by rwa [← Nat.mul_assoc])
    let geo := Scale.of_reserved P lib physical orig hreserved
    refine ⟨geo,?_⟩
    intro pub regs advice free bounded d team pin ext ib hb sb S G rows
    have own (j : Fin teams) : (rows j).length ≤ 3*S.block.val := by
      have size := (G.processorFields team pin ext ib hb sb).row_length j
      let lit := entryLiteral physical (W+1) n (prefixCapacity teams k reg W n+1+freeWidth physical α k reg teams W n)
      change (rows j).length = lit+((other+1)-1)*link ξ (other+1) n+lit at size
      have he : lit = literal α n := geo.literalSize
      rw [size,he,Nat.add_sub_cancel]
      exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by ring) ▸ geo.localInput
    refine ⟨own,?_⟩
    have hH : block ξ n ≤ n := by have h1 := geo.baseline.rowCapacity; have h2 := geo.baseline.localSort; omega
    exact installed other teams W _ d _ E S geo.fits hr geo.baseline geo.widened geo.dimensions geo.comparators hH
      bounded team pin ext ib hb sb own

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.FieldProcessor
open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical
variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)
set_option maxHeartbeats 1000000 in
theorem solution (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  first
  | exact @OAI.Computability.BorderVNP.FieldProcessor.reductionHelper3e5f6465d807
  | apply OAI.Computability.BorderVNP.FieldProcessor.reductionHelper3e5f6465d807 <;> assumption
end
