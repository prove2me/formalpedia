-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.eventually_measured_seed
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T19:21:01.885215+00:00
-- url     : https://prove2.me/submissions/e328a19a-1a56-48bd-81c6-0b189cdb8483

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_1f.hex_69.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_epoch_nodes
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
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CompressionParameters
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Every positive choice of the block exponent yields arbitrarily many blocks
at sufficiently large input lengths. -/
theorem tendsto_blockCount {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (blockCount θ) Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp (Filter.Tendsto.const_mul_atTop hθ
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp tendsto_natCast_atTop_atTop))

end Compression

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

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCoverScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths satisfy the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CompressionBudget
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPotential
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- A positive gap between exponents absorbs constants even when the target power is rounded
to an integral processor width. -/
theorem eventually_le_rounded_width {a b ε : ℝ} (hab : a < b) (hb : 0 < b) (hε : 0 < ε)
    (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a ≤ ε * width n b := by
  have hgap := VPVNP.Compression.eventually_absorb_polylog A 0 hab
    (show 0 < ε / 2 by positivity)
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hgap, hbig] with n hn hn'
  simp only [pow_zero, mul_one] at hn
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ b)
  change _ < (width n b : ℝ) + 1 at hf
  change 2 ≤ (n : ℝ) ^ b at hn'
  exact hn.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2 * (width n b : ℝ) - (n : ℝ)^b by linarith)])

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTailCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- The volume and index overhead per processor, before dividing by the initial batch size,
are little-o of the batch size times the number of reserved bits in one processor's literal. -/
theorem eventually_private_tail_room {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D ≤
          ε * ((width n α * (literal α n / 2) : ℕ) : ℝ) := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A ε hA hε ↦ ?_⟩
  have hlit : 0 < 1 - α / 3 := by linarith
  have batch := eventually_le_rounded_width (show α / 2 < α by linarith) hα
    (show (0 : ℝ) < 1 by norm_num) 1
  have data := eventually_le_rounded_width
    (show 1 + τ / 20 + τ / 2000 - α / 2 < 1 - α / 3 by linarith) hlit
    (show 0 < ε / 4 by positivity) A
  have two := eventually_le_rounded_width hlit hlit (show (0 : ℝ) < 1 by norm_num) 2
  filter_upwards [hlog, batch, data, two, eventually_ge_atTop 1] with n hl hb hd ht hn
  simp only [one_mul] at hb
  simp only [Real.rpow_zero, mul_one, one_mul] at ht
  have ht' : 2 ≤ literal α n := by exact_mod_cast ht
  have half : (literal α n : ℝ) ≤ 4 * ((literal α n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show literal α n ≤ 4 * (literal α n / 2) by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hrmax
  calc
    _ ≤ A * (n : ℝ) ^ (1 + τ / 20) * (n : ℝ) ^ (τ / 2000) :=
      mul_le_mul_of_nonneg_left (hl r hr hrmax) (by positivity)
    _ = (n : ℝ) ^ (α / 2) * (A * (n : ℝ) ^ (1 + τ / 20 + τ / 2000 - α / 2)) := by
      rw [mul_assoc, mul_left_comm _ A, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ (width n α : ℝ) * (ε / 4 * literal α n) :=
      mul_le_mul hb hd (by positivity) (by positivity)
    _ ≤ (width n α : ℝ) * (ε / 4 * (4 * ((literal α n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- All bottom bundles' site strings fit into the reserved tails of the actual number of
teams in (7.1), using the site-data bound from the volume in (7.2). -/
theorem eventually_private_directory_fits {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r K V dB : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        ((V * dB : ℕ) : ℝ) ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
        K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2) := by
  obtain ⟨ω, hω, room⟩ := eventually_private_tail_room hα hsmall hτ hτsmall D
  refine ⟨ω, hω, fun A hA ↦ ?_⟩
  filter_upwards [room A 1 hA (by norm_num)] with n hn
  intro r K V dB hr hrmax hsite
  have hcap := hn r hr hrmax
  simp only [one_mul] at hcap
  have hper : V * dB ≤ r * (width n α * (literal α n / 2)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D) := by
        simpa only [volume, mul_assoc, mul_left_comm] using hsite
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hcap (by positivity)
  simpa only [teams, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (K ^ epochs τ n) hper

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

/-- Cost per tile and reconstruction time in Proposition 7.2 (i)–(ii). The factor `n^(1/10+Δ)`
is the scale `s/V`. All fixed constants implicit in local routing, the site count, and the growth
of retained histories can be absorbed in `A`. The same choice of `ω` works for every `A`. -/
theorem eventually_sparse_resources_below {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ γ := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget (D + 1) (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A hA => ?_⟩
  have hw := eventually_le_rounded_width
    (show α / 10 + α + (1 / 10 + τ / 20) + τ / 2000 < 1 / 5 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have hd := eventually_le_rounded_width (show α / 10 + α < 1 / 100 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have ht := VPVNP.Compression.eventually_absorb_polylog A 0
    hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw, hd, ht, hpoly, eventually_ge_atTop 2] with n hnw hnd hnt hp hn
  intro r hr hrmax
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := (logWidth r n : ℝ)
  have hL : 1 ≤ L := by
    have harg : 2 ≤ (2 * (n : ℝ) * r) := by
      have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := ((Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by norm_num) (by positivity)).mpr harg)
      _ ≤ _ := Nat.le_ceil _
  have hD : L ^ D ≤ (n : ℝ) ^ (τ / 2000) :=
    (pow_le_pow_right₀ hL (Nat.le_succ D)).trans (hp r hr hrmax)
  have he := epoch_growth_le hC hn1 hτ.le hgrowth
  have hb : (width n α : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hpre : A * C ^ epochs τ n * width n α ≤ A * (n : ℝ) ^ (α / 10 + α) := by
    rw [Real.rpow_add hn0]
    calc
      _ ≤ A * (n : ℝ) ^ (α / 10) * (n : ℝ) ^ α := by gcongr
      _ = _ := by ring
  refine ⟨?_, hpre.trans (by simpa using hnd), ?_⟩
  · calc
      _ ≤ A * (n : ℝ) ^ (α / 10 + α) * (n : ℝ) ^ (1 / 10 + τ / 20) * (n : ℝ) ^ (τ / 2000) := by
        gcongr
      _ = A * (n : ℝ) ^ (α / 10 + α + (1 / 10 + τ / 20) + τ / 2000) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 (α / 10 + α) _]; ring
      _ ≤ _ := by simpa using hnw
  · have hR := teams_le hK hn1 hτ.le hteams
    have hT := epoch_le_logWidth hτ.le (by linarith) hn1 hr
    have hTL : (epochs τ n : ℝ) * L ^ D ≤ (n : ℝ) ^ (τ / 2000) := by
      calc
        _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hT (by dsimp [L]; positivity)
        _ = L ^ (D + 1) := (pow_succ' L D).symm
        _ ≤ _ := hp r hr hrmax
    simp only [pow_zero, mul_one] at hnt
    calc
      _ = (r : ℝ) * (A * teams α τ K n * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          ((epochs τ n : ℝ) * L ^ D)) := by dsimp [L]; ring
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          (n : ℝ) ^ (τ / 2000)) := by gcongr
      _ = (r : ℝ) * (A * (n : ℝ) ^ (2 * α + 9 / 10 + 1 / 100 + τ / 2000)) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 _ (1 / 100), Real.rpow_add hn0 _ (9 / 10)]; ring
      _ ≤ (r : ℝ) * (1 / 2 * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hnt hr0.le
      _ < _ := by nlinarith [mul_pos hr0 (Real.rpow_pos_of_pos hn0 γ)]

/-- The paper's public traversal exponent for the same expanded and sparse bounds. -/
theorem eventually_sparse_resources {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ (93 / 100 : ℝ) :=
  eventually_sparse_resources_below hα' hτ hτ' hK hteams hC hgrowth D (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuitCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- An upper bound on the local compilation recurrence bounds the whole tree,
including depth zero and a unary tree. -/
theorem le_historyTreeCost {k leaf node : ℕ} (cost : ℕ → ℕ) (d : ℕ)
    (base : cost 0 ≤ leaf) (step : ∀ j < d, cost (j+1) ≤ k * cost j + node) :
    cost d ≤ historyTreeCost k leaf node d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    exact (step d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (fun j hj => step j (by omega)))) node)

/-- There are `k^d` leaves and at most `d*k^d` internal nodes, including the root. -/
theorem historyTreeCost_le {k : ℕ} (hk : 0 < k) (leaf node d : ℕ) :
    historyTreeCost k leaf node d ≤ k^d * (leaf + d*node) := by
  induction d with
  | zero => simp [historyTreeCost]
  | succ d ih =>
    calc
      _ ≤ k * (k^d * (leaf + d*node)) + node :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k ih) node
      _ ≤ k * (k^d * (leaf + d*node)) + k^(d+1)*node :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left node (pow_pos hk _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Traversal of all subrounds uses exactly the epoch pack multiplicity in the leaf factor. -/
theorem historyTreeCost_epochs {k : ℕ} (hk : 0 < k) (b t leaf node : ℕ) :
    historyTreeCost k leaf node (b*t) ≤ (k^b)^t * (leaf + (b*t)*node) := by
  rw [← pow_mul]
  exact historyTreeCost_le hk leaf node (b*t)

/-- The strict Section 7.3 budget for a complete public traversal. The assumptions
on `leaf` and `node` are the sparse per-pack costs: tile count times maximum
descriptor count times a fixed power of the address width. The threshold is
independent of `r` and of the costs within those caps. -/
theorem eventually_historyTreeCost_below {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^γ := by
  have hK : 1 ≤ k^b := pow_pos hk b
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below hα hτ hτ' hK hteams hg hgrowth D γ hγ
  refine ⟨ω,hω,fun A hA => ?_⟩
  have hT : ∀ᶠ n : ℕ in atTop, 1 ≤ epochs τ n :=
    (VPVNP.Compression.tendsto_blockCount hτ).eventually_ge_atTop 1
  filter_upwards [hT, eventually_ge_atTop 1, work 1 (by norm_num),
    work (((b:ℝ)+1)*A) (by positivity)] with n hTn hn hrow hcost
  intro r hr hmax T cap leaf node hleaf hnode
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hTn
  have hα' : 0 ≤ α := by linarith
  have hwidth : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα')
  have hteam : (k^b)^T ≤ teams α τ (k^b) n := Nat.le_mul_of_pos_left _ hwidth
  have htile : growth^T * (width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    (by simpa only [one_mul] using (hrow r hr hmax).2.1 :
      growth^T * (width n α : ℝ) ≤ width n (1/100)).trans
        (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have ht := (hcost r hr hmax).2.2
  have hsum : (leaf : ℝ) + b*T*node ≤ (((b : ℝ)+1)*T)*cap := by
    calc
      _ ≤ cap + (b:ℝ)*T*cap := add_le_add hleaf (mul_le_mul_of_nonneg_left hnode (by positivity))
      _ ≤ T*cap + (b:ℝ)*T*cap := add_le_add_left
        (le_mul_of_one_le_left (hleaf.trans' (Nat.cast_nonneg leaf)) ht') _
      _ = _ := by ring
  have htree := historyTreeCost_epochs hk b T leaf node
  have htree' : (historyTreeCost k leaf node (b*T) : ℝ) ≤ ((k^b)^T : ℕ) *
      ((leaf : ℝ) + (b:ℝ)*T*node) := by exact_mod_cast htree
  calc
    _ ≤ _ := htree'
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T)*cap) :=
      mul_le_mul (by exact_mod_cast hteam) hsum (by positivity) (by positivity)
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T) *
          (A * (r * (n : ℝ)^(9/10 : ℝ)) * (n : ℝ)^(1/100 : ℝ) * (logWidth r n : ℝ)^D)) := by
      dsimp only [cap]
      gcongr
    _ = _ := by ring
    _ < _ := ht

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEquiv
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

variable {S : System k b A} (C : Codec S G)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedChoiceMux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRawWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort

/-- Reading the low `w` bits from most to least significant reconstructs the residue. -/
theorem bigValue_testBit (w a : ℕ) :
    value (fun i : Fin w => a.testBit (w-1-i.val)) = a % 2^w := by
  induction w with
  | zero => simp [value, Nat.mod_one]
  | succ w ih =>
    have ht (i : Fin w) : w-i.succ.val = w-1-i.val := by
      simp only [Fin.val_succ]
      omega
    have hb : (a.testBit w).toNat = a / 2^w % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : a / 2^w % 2 = 1 <;> simp [h]
      omega
    simp only [value, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, ht, ih, hb,
      pow_succ, Nat.mod_mul (a := 2^w) (b := 2)]
    ring

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

private theorem node_size (f : Frame (LocalPins k U G) (Result V)) : (node f).size ≤ f.size + 2*k+3 := by
  have hh := every_size (fun i : Fin k => (StatementCircuit.Expr.input (.inl (.inl (i,.inr ()))) : Expr (NodePins k U G ⊕ Result V)))
    1 (fun _ => le_rfl)
  have hv : (validExpr (k := k) (U := U) (V := V) (G := G)).size ≤ 2*k+3 := by
    simp only [validExpr, StatementCircuit.Expr.size]
    omega
  have h := Frame.step_size_le (Frame.initial (id : NodePins k U G ⊕ Result V → _)) (fun _ : Unit => validExpr)
    _ (fun _ => hv)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [node, post, Frame.subst_size, Frame.withInput_size, Frame.select_size, Frame.initial_size,
    Nat.zero_add, Nat.add_assoc] using Nat.add_le_add_left h f.size

theorem gather_size (children : Fin k → Frame σ (Result U)) :
    (gather children).size ≤ 1 + ∑ i, (children i).size := by
  rw [gather,Frame.select_size]
  exact (Crossing.exists_parallelFrames children).choose_spec.1

theorem combine_size (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : (combine f children guess).size ≤ (∑ i, (children i).size) + f.size + (2*k+4) := by
  rw [combine, Frame.subst_size, sources, Frame.select_size, Frame.withInput_size]
  have h₁ := gather_size children
  have h₂ := node_size f
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

variable (step : Steps k b W G)

/-- The per-node physical frames and initial bundles give the cost of the full DAG, with
no factor depending on the number of profile assignments. -/
theorem compile_size (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n) (L M : ℕ)
    (hl : everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) n fs)
    (hm : ∀ j (hj : j<n), (step j (lt_of_lt_of_le hj hn)).size + (2*k+4) ≤ M) :
    (compile step n hn fs).size ≤ historyTreeCost k (L+1) M n := by
  induction n with
  | zero =>
    change fs.size ≤ L at hl
    have hc := Frame.step_size_le (Frame.initial (id : σ ⊕ Slot k G 0 → _)) (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_unit, one_mul, zero_add] at hc
    let f : Frame σ (W 0) := fs
    change (leaf (k := k) (G := G) f).size ≤ L+1
    simp only [leaf,Crossing.parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hl hc
  | succ n ih =>
    let hs (i : Fin k) := (compile step n (by omega) (fs i)).subst (Frame.initial (restrict n i))
    have hchild (i : Fin k) : (hs i).size ≤ historyTreeCost k (L+1) M n := by
      simpa [hs] using ih (by omega) (fs i) (hl i) (fun j hj => hm j (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    apply (combine_size (step n hn) hs (fun g => .inr (.inr g))).trans
    simp only [historyTreeCost, Nat.add_assoc]
    exact Nat.add_le_add hsum (hm n (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

private theorem every_flat {T : Type*} (test : T → Prop) (n : ℕ) (t : Fin (k^n) → T) (ht : ∀ i, test (t i)) :
    everyLeaf test n (leavesEquiv k T n t) := by
  induction n with
  | zero => exact ht 0
  | succ n ih => exact fun i => ih (fun j => t (copyIndex k n (i,j))) (fun j => ht _)

theorem flatEpoch_size (step : Steps k b W G) (M : ℕ) (hm : ∀ j (hj : j<b), (step j hj).size + (2*k+4) ≤ M) :
    (flatEpoch step).size ≤ historyTreeCost k 1 M b :=
  compile_size step b le_rfl (leafFrames k b (W 0)) 0 M
    (every_flat (fun f : Frame (Fin (k^b) × W 0) (W 0) => f.size ≤ 0) b _ (fun _ => le_rfl)) hm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAdapters
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

/-- The surrounding frames add exactly their individual gate counts. -/
theorem wrappedEpoch_size :
    (wrappedEpoch pre step post).size = pre.size + (flatEpoch step).size + post.size := by
  simp [wrappedEpoch,outputStage,inputStage,parallelFrame_size]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNestedCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

variable {k b T : ℕ} {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1)))

theorem nestedSteps_size (hk : 0<k) (M : ℕ) (hM : 1≤M) (t : ℕ) (ht : t<T)
    (start : (pre t ht).size ≤ M) (finish : (post t ht).size ≤ M)
    (nodes : ∀ j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) :
    (nestedSteps inner pre post t ht).size + (2*(k^b)+4) ≤ epochFactor k b*M := by
  have htree := (flatEpoch_size (inner t ht) M nodes).trans (historyTreeCost_le hk 1 M b)
  have hinner : (flatEpoch (inner t ht)).size ≤ (k^b)*((1+b)*M) :=
    htree.trans (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; omega))
  have overhead : 2*(k^b)+4 ≤ (2*(k^b)+4)*M := Nat.le_mul_of_pos_right _ hM
  change (wrappedEpoch (pre t ht) (inner t ht) (post t ht)).size + _ ≤ _
  rw [wrappedEpoch_size]
  calc
    _ ≤ M + (k^b)*((1+b)*M) + M + (2*(k^b)+4)*M :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start hinner) finish) overhead
    _ = _ := by unfold epochFactor; ring

/-- The outer node's true guess type is the disjoint union of its inner guesses,
with no rank, motion ordinal, padding or duplicate witnesses added by nesting. -/
theorem nestedSlots_size (k b M : ℕ) (hk : 0<k) (G : ℕ → Type) [∀ j, Fintype (G j)]
    («fields» : ∀ j<b, Fintype.card (G j) ≤ M) : Fintype.card (Slot k G b) ≤ epochFactor k b*M := by
  have h := (slot_card_le k G b M «fields»).trans (historyTreeCost_le hk 0 M b)
  refine h.trans ?_
  unfold epochFactor
  ring_nf
  omega

private theorem repeated_size {σ U : Type} [Fintype σ] [Fintype U] (k : ℕ) (f : Frame σ U) (n : ℕ) :
    everyLeaf (fun g : Frame σ U => g.size ≤ f.size) n (repeatLeaf k f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun _ => ih

set_option maxHeartbeats 1200000 in
/-- Both kinds of public work on the actual epoch circuit fit the strict 0.92
exponent. The bound is uniform over the physical circuits for every absolute
level and over the number of processors in the specified range. -/
theorem eventually_nested_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ < α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1≤growth) (hgrowth : τ*Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r*(n:ℝ)^(9/10:ℝ)) * (growth^T*width n α) * (logWidth r n:ℝ)^D
      ∀ (M : ℕ), (M:ℝ)≤cap →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        f.size+1 ≤ M → (∀ t (ht : t<T), (pre t ht).size ≤ M ∧ (post t ht).size ≤ M) →
        (∀ t (ht : t<T) j (hj : j<b), (inner t ht j hj).size + (2*k+4) ≤ M) →
        (∀ t<T, ∀ j<b, Fintype.card (G t j) ≤ M) →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  have hteam : τ*Real.logb 2 ((k^b)^1 : ℕ) ≤ α := by simpa using hteams
  have hβ : 2*α+9/10+1/100+τ/2000 < (183:ℝ)/200 := by linarith
  obtain ⟨ω,hω,hwork⟩ := eventually_historyTreeCost_below 1 D hα hτ hτ' (pow_pos hk b) hteam hg hgrowth _ hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  let factor := epochFactor k b
  filter_upwards [hwork (factor*A) (by positivity),
    eventually_rpow_gap (show (183:ℝ)/200 < 92/100 by norm_num) (Q+1)] with n hb gap
  intro r hr hr' T cap M hM σ _ O W G _ _ _ f inner pre post hf hio hn hw
  have bound := hb r hr hr'
  dsimp only at bound
  simp only [Nat.one_mul] at bound
  have hcap : ((factor*M:ℕ):ℝ) ≤ (factor*A)*(r*(n:ℝ)^(9/10:ℝ))*(growth^T*width n α)*(logWidth r n:ℝ)^D := by
    push_cast
    calc
      _ ≤ factor*cap := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      _ = _ := by dsimp [cap]; ring
  have hfac : 0<factor := by dsimp [factor,epochFactor]; omega
  have hleaf : ((f.size+1:ℕ):ℝ) ≤ (factor*M:ℕ) := by exact_mod_cast hf.trans (Nat.le_mul_of_pos_left M hfac)
  let steps := nestedSteps inner pre post
  let fs := repeatLeaf (k^b) f T
  have hg := compile_size steps T le_rfl fs f.size (factor*M) (repeated_size _ _ _)
    (fun t ht => nestedSteps_size inner pre post hk M (by omega) t ht (hio t ht).1 (hio t ht).2 (hn t ht))
  have hs := slot_card_le (k^b) (fun t => Slot k (G t) b) T (factor*M)
    (fun t ht => nestedSlots_size k b M hk (G t) (hw t ht))
  have gate : ((compile steps T le_rfl fs).size : ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hg : ((compile steps T le_rfl fs).size : ℝ) ≤ historyTreeCost (k^b) (f.size+1) (factor*M) T).trans_lt
      (bound (f.size+1) (factor*M) (hleaf.trans hcap) hcap)
  have slots : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) < r*(n:ℝ)^(183/200:ℝ) :=
    (by exact_mod_cast hs : (Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T):ℝ) ≤
        historyTreeCost (k^b) 0 (factor*M) T).trans_lt
      (bound 0 (factor*M) (by simpa using (Nat.cast_nonneg (factor*M)).trans hcap) hcap)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^(183/200:ℝ)) + r*(n:ℝ)^(183/200:ℝ) :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left gate.le (Nat.cast_nonneg _)) slots
    _ = r*((Q+1)*(n:ℝ)^(183/200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg _)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open PackedHistogram ParseBatchLookup ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {I σ : Type*} [Fintype I] [Fintype σ] {w : ℕ}

private theorem extended_value (s : ℕ) (i : I) (x : I × Fin s → Bool) :
    wordValue x (extended s i) = value (fun j => x (i,j)) := by
  have h := prepend_map (StatementCircuit.Expr.eval x)
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  exact (congrArg value h).trans (by simp [value_prepend, Function.comp_def, StatementCircuit.Expr.eval, zeros])

private theorem extended_size (s : ℕ) (i : I) (j : Fin (sumBits I s)) : (extended s i j).size = 1 := by
  let h := prepend_map StatementCircuit.Expr.size
    (fun _ : Fin (Nat.clog 2 (Fintype.card I + 1)) => (StatementCircuit.Expr.const false : Expr (I × Fin s)))
    (fun j : Fin s => StatementCircuit.Expr.input (i,j))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (Nat.clog 2 (Fintype.card I+1)) => ())
    (fun _ : Fin s => ())
  exact congrFun (h.trans he.symm) j

theorem sumFrame_size (I : Type*) [Fintype I] (s : ℕ) :
    (sumFrame I s).size ≤ queryCost (batchBits I Unit) 0 (sumBits I s) := by
  simp only [sumFrame, Frame.select_size]
  simpa only [queryCost, batchBits, Nat.mul_one] using queries_size (layout I Unit)
    (fun _ (j : Fin 0) => j.elim0) (extended s) (fun _ (j : Fin 0) => j.elim0) 1 le_rfl
    (fun _ j => j.elim0) (fun i j => (extended_size s i j).le) (fun _ j => j.elim0)

/-- The summation circuit is exact for every input assignment. -/
theorem sumFrame_value (I : Type*) [Fintype I] (s : ℕ) (x : I × Fin s → Bool) :
    value ((sumFrame I s).eval x) = ∑ i, value (fun j => x (i,j)) := by
  have cap : (∑ i : I, value (fun j => x (i,j))) < 2^(sumBits I s) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (value_lt (fun j => x (i,j))).le)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    apply h.trans_lt
    rw [sumBits, pow_add, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)) (Nat.two_pow_pos s)
  let keys := fun (_ : I) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  let qs := fun (_ : Unit) (j : Fin 0) => (j.elim0 : Expr (I × Fin s))
  have hzero (f : Fin 0 → Expr (I × Fin s)) : wordValue x f = 0 := rfl
  have hfit (a : ℕ) : (∑ i, if wordValue x (keys i) = a then wordValue x (extended s i) else 0) < 2^(sumBits I s) := by
    by_cases ha : a = 0
    · simpa only [hzero, ha, ite_true, extended_value] using cap
    · simp [hzero, Ne.symm ha]
  have h := queries_value (layout I Unit) keys (extended s) qs x hfit ()
  have he : (sumFrame I s).eval x = fun j => (queries (layout I Unit) keys (extended s) qs).eval x ((),j) :=
    funext fun j => Frame.select_eval _ _ _ _
  rw [he, h]
  simp only [hzero, ite_true, extended_value]

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDeckScoreCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

/-- Sorting-and-scan overhead is cubic in the index and record widths per physical lane. -/
theorem queryCost_le (b k w : ℕ) : queryCost b k w ≤ 2^b * (150*(b+k+w+1)^3) := by
  unfold queryCost
  apply Nat.mul_le_mul_left
  ring_nf
  omega

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {FieldBit : Type*} {sites cables k w : ℕ}

/-- Every public input row is still accessible after the join. -/
theorem join_input [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (j : Inputs FieldBit sites cables k w) :
    (join FieldBit w fit).eval x (.inl j) = x j := Frame.withInput_eval_inl _ _ _

/-- Every bit of a valid source or target record agrees with the addressed
site's public data, even for repeated endpoint requests. -/
theorem join_bits [Fintype FieldBit] (fit : sites ≤ 2^k)
    (x : Inputs FieldBit sites cables k w → Bool) (row : Fin cables) (source : Bool)
    (site : Fin sites) (valid : address x row source = site.val) (j : FieldBit) :
    (join FieldBit w fit).eval x (.inr ((row,source),j)) = x (.inl (site,j)) := by
  rw [join, Frame.withInput_eval_inr, Frame.select_eval]
  have result := PackedLookup.lookup_bits (layout (Fin sites) (Fin cables × Bool))
    (Fin.castLEEmb fit) table request x (row,source) site valid (Fintype.equivFin FieldBit j)
  simpa only [table, Equiv.symm_apply_apply, StatementCircuit.Expr.eval] using result

/-- Gate bound with one physical lane per site or endpoint request up to
binary padding, and cubic overhead in address, row, and ordinal lengths. -/
theorem join_size (FieldBit : Type*) [Fintype FieldBit] {sites cables k : ℕ} (w : ℕ)
    (fit : sites ≤ 2^k) :
    (join (cables := cables) FieldBit w fit).size ≤
      300 * (sites + 2*cables + 1) *
        (Nat.clog 2 (sites + 2*cables) + k + Fintype.card FieldBit + 1)^3 := by
  let Q := Fin cables × Bool
  let b := PackedDeckScore.batchBits (Fin sites) Q
  have hb : b = Nat.clog 2 (sites+2*cables) := by
    simp [b, Q, PackedDeckScore.batchBits, Nat.mul_comm]
  have pad : 2^b ≤ 2*(sites+2*cables+1) := by
    by_cases hp : 0 < sites+2*cables
    · have := PackedHistogram.layout_size (Fin sites) Q (by simpa [Q, Nat.mul_comm] using hp)
      rw [hb]
      simp only [Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm cables] at this
      omega
    · have hz : sites+2*cables = 0 := Nat.eq_zero_of_not_pos hp
      simp [hb, hz]
  have base : (join (cables := cables) FieldBit w fit).size ≤
      PackedDeckScore.queryCost b k (Fintype.card FieldBit) := by
    rw [join, Frame.withInput_size, Frame.select_size]
    simpa only [PackedLookup.lookup, PackedDeckScore.queryCost, b, PackedDeckScore.batchBits, Nat.mul_one] using
      queries_size (layout (Fin sites) Q) (fun i => PackedHistogram.fixed (Fin.castLEEmb fit i))
        (table (FieldBit := FieldBit) (cables := cables) (k := k) (w := w)) request 1 le_rfl
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  calc
    _ ≤ 2^b * (150*(b+k+Fintype.card FieldBit+1)^3) := base.trans (PackedDeckScore.queryCost_le ..)
    _ ≤ (2*(sites+2*cables+1)) * (150*(b+k+Fintype.card FieldBit+1)^3) := Nat.mul_le_mul_right _ pad
    _ = _ := by rw [hb]; ring

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicEndpointSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

variable [Fintype B]

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane BorderVNP.Epoch

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Translating an endpoint from a template changes the tile name by multiplication with the
fixed carry. This formula works also for seam points. -/
theorem productAddress_translate (d : ℕ) (a : I → gamma 1) (z : HyperbolicHost I) :
    productAddress d (productProjection (d+1) (translatePoint a z)) =
      reduceMove d a * productAddress d (productProjection (d+1) z) := by
  funext i
  change (↑(Frame.toBaseTile (gammaSL 1 (a i) • z i))⁻¹ : Deck (d+1)) =
    (↑(a i) : Deck (d+1)) * (↑(Frame.toBaseTile (z i))⁻¹ : Deck (d+1))
  rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv,QuotientGroup.mk_mul]

/-- The finite subdivision table computes the actual quotient tile of each segment endpoint or
midpoint by a single right multiplication. -/
theorem hopAddress {L h : ℝ} (t : Hop I L h) (f : ℝ) (d : ℕ) (a : I → gamma 1) :
    productAddress d (productProjection (d+1) (translatePoint a (hopPosition t f))) =
      reduceMove d a * reduceMove d (hopCarry t f) := productAddress_translate _ _ _

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset

section Arrays

variable {G S J : Type*} [Group G] [Fintype S] [Fintype J]

/-- Bounded initial load per tile implies bounded load at every fixed slot type. -/
theorem slotMass_le_max (rows : G → S → ℝ) (offset : S × J → G) {M : ℝ}
    (hpos : ∀ g s, 0 ≤ rows g s) (hM : ∀ g, sourceMass rows g ≤ M) (b : G) :
    slotMass rows offset b ≤ Fintype.card (S × J) * M := by
  calc
    _ ≤ ∑ _t : S × J, M := by
      apply sum_le_sum
      intro t _
      exact (single_le_sum (fun s _ => hpos _ s) (mem_univ t.1)).trans (hM _)
    _ = _ := by simp

variable {E : Type*} [Fintype E]

omit [Group G] [Fintype S] [Fintype J] in
/-- Nonnegative wire charges give nonnegative public rows. -/
theorem sourceRows_nonneg (atTile : E → G) (move : E → S) {charge : E → ℝ} (hc : ∀ e, 0 ≤ charge e) :
    ∀ a s, 0 ≤ sourceRows atTile move charge a s := by
  classical
  exact fun _ _ => sum_nonneg fun e _ => by split_ifs <;> simp_all

omit [Group G] [Fintype J] in
/-- Grouping by move preserves the source count. -/
theorem sourceMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ) (a : G) :
    sourceMass (sourceRows atTile move charge) a = ∑ e, if atTile e = a then charge e else 0 := by
  classical
  simp only [sourceMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : atTile e = a <;> simp [h]

/-- The histogram with carries counts exactly the wires whose actual slot lands at the
specified tile. -/
theorem slotMass_rows [DecidableEq G] (atTile : E → G) (move : E → S) (charge : E → ℝ)
    (offset : S × J → G) (b : G) :
    slotMass (sourceRows atTile move charge) offset b =
      ∑ e, ∑ j : J, if atTile e * offset (move e,j) = b then charge e else 0 := by
  classical
  simp only [slotMass,sourceRows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (move e)]
  · simp [eq_mul_inv_iff_mul_eq]
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

end Arrays

open BorderVNP.Epoch
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ}

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSitePack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Epoch BorderVNP.Shortening BorderVNP.Crossing
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {D d : ℕ} {P R : Type*} {bits : P → ℕ}

namespace SiteRoutes

variable {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- Subdivision preserves the complete tensor on all external port assignments. -/
theorem tensor_subdivided [CommSemiring R] (h : ℝ) : (r.subdivided h).tensor = p.tensor := by
  funext x
  exact p.layout.value_subdivide (r.routes h) p.table x

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSubdivisionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Exact public and expanded counts at arbitrary tested sites after equality subdivision. -/
theorem subdivision_records_eq (N : Network D P bits) (routes : Network.WireRoutes N)
    (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : (N.subdivide routes).Site → Prop) :
    localRecords (N.subdivide routes) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) test =
      localRecords N expanded prior payload (fun v => test (.inl v)) +
        ∑ e : N.Edge, ∑ j : Fin (routes.interior e), if test (.inr ⟨e,j⟩) then
          1+2*recordCost expanded (N.width e) else 0 := by
  let endCost (e : N.Edge) := recordCost expanded (N.width e)
  let eqCount (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then 1 else 0
  let ends (e : N.Edge) (j : Fin (routes.interior e)) :=
    if test (.inr ⟨e,j⟩) then endCost e else 0
  have hs (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) =
      (if test (.inl (N.src e)) then endCost e else 0) + ∑ j, ends e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hd (e : N.Edge) : (∑ j : Fin (routes.interior e+1),
      if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) =
      (∑ j, ends e j) + (if test (.inl (N.dst e)) then endCost e else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp [Network.subdivide,ends]
  have hbox :
      testedWidth (fun v : (N.subdivide routes).Site =>
        boxCost expanded (Sum.elim prior (fun _ => 0) v) (Sum.elim payload (fun _ => 0) v)) test =
      testedWidth (fun v : N.Site => boxCost expanded (prior v) (payload v)) (fun v => test (.inl v)) +
        ∑ e, ∑ j, eqCount e j := by
    unfold testedWidth
    erw [Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma]
    simp [eqCount,boxCost,recordCost]
  have hsrc : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).src f)) =
      testedWidth (fun e => endCost e) (fun e => test (.inl (N.src e))) + ∑ e, ∑ j, ends e j := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).src ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hs]; rw [sum_add_distrib]
  have hdst : testedWidth (fun f => recordCost expanded ((N.subdivide routes).width f))
      (fun f => test ((N.subdivide routes).dst f)) =
      (∑ e, ∑ j, ends e j) + testedWidth (fun e => endCost e) (fun e => test (.inl (N.dst e))) := by
    unfold testedWidth
    erw [Fintype.sum_sigma]
    change (∑ e, ∑ j, if test ((N.subdivide routes).dst ⟨e,j⟩) then endCost e else 0) = _
    simp_rw [hd]; rw [sum_add_distrib]
  have hlocal (e : N.Edge) (j : Fin (routes.interior e)) :
      (if test (.inr ⟨e,j⟩) then 1+2*recordCost expanded (N.width e) else 0) =
      eqCount e j + (ends e j + ends e j) := by
    by_cases h : test (.inr ⟨e,j⟩) <;> simp [eqCount,ends,endCost,h,two_mul]
  unfold localRecords
  rw [hbox,hsrc,hdst]
  simp_rw [hlocal,sum_add_distrib]
  change _ = _ + _
  dsimp only [endCost,Network.subdivide]
  omega

/-- The distinguished center is itself the selected representative of its base-tile address. -/
theorem baseTile_origin : Frame.toBaseTile UpperHalfPlane.I = 1 := by
  let o := UpperHalfPlane.I
  have hd : o ∈ dirichlet 1 := fun u => (dist_self o).le.trans dist_nonneg
  have hm : o ∈ planeTile 0 := by
    refine ⟨hd,?_⟩
    intro u hu
    have hh := hu u
    rw [dist_self] at hh
    have h := dist_eq_zero.mp (le_antisymm hh dist_nonneg)
    rw [h]
  have h1 : gammaSL 1 1 • o ∈ planeTile 0 := by simpa using hm
  exact (existsUnique_mem_planeTile 0 o).unique (Frame.toBaseTile_mem _) h1

variable {I : Type*} [Fintype I] {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

namespace SiteRoutes

omit [Fintype P] in
/-- Site representatives reconstruct the original deck address, including at the base site. -/
theorem address_site (r : SiteRoutes p I d L) (v : p.layout.Site) :
    productAddress d (r.site v) = reduceMove d (r.origin v) := by
  rw [site,productAddress_translate]
  have h1 : productAddress d (productProjection (d+1) (productOrigin I)) = 1 := by
    funext i
    change (↑(Frame.toBaseTile UpperHalfPlane.I)⁻¹ : Deck (d+1)) = 1
    simp [baseTile_origin]
  rw [h1,mul_one]

omit [Fintype P] in
/-- Each inserted equality site is the end of its preceding charged hop. -/
theorem physical_equality (r : SiteRoutes p I d L) {e : p.layout.Edge} (he : r.active e)
    (j : Fin ((r.routes h).interior e)) :
    r.physical h (.inr ⟨e,j⟩) =
      productProjection (d+1) (translatePoint (r.origin (p.layout.src e))
        (hopPosition (r.step e he,⟨j.val,r.hop_index he j.castSucc⟩) 1)) := by
  simp only [physical,Sum.elim_inr,he,reduceDIte,hopPosition]

end SiteRoutes
end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

omit [Fintype P] in
/-- Each real equality box and its two ends are charged at a true endpoint of the preceding
hop. The terminal hop in the upper bound may contribute an additional record. -/
private theorem equality_load (r : SiteRoutes p I d L) (expanded : Bool) (b : I → Deck (d+1))
    (e : p.layout.Edge) :
    (∑ j : Fin ((r.routes h).interior e), if productAddress d (r.physical h (.inr ⟨e,j⟩)) = b then
      1+2*recordCost expanded (p.layout.width e) else 0) ≤
    3 * ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      recordCost expanded (p.layout.width e) else 0 := by
  by_cases he : r.active e
  · let n := (r.routes h).interior e
    have hn : n+1 = hopCount L h := by simp [n,routes,he,hopCount]
    let F (i : Fin (hopCount L h)) :=
      if r.sourceAddress e * endCarry d (r.moveCode e,i) = b then recordCost expanded (p.layout.width e) else 0
    have hf (j : Fin n) : productAddress d (r.physical h (.inr ⟨e,j⟩)) =
        r.sourceAddress e * endCarry d (r.moveCode e,(finCongr hn) j.castSucc) := by
      rw [r.physical_equality he,hopAddress]
      simp [moveCode,he,endCarry,sourceAddress]
      rfl
    calc
      _ ≤ ∑ j : Fin n, 3*F (finCongr hn j.castSucc) := by
        apply sum_le_sum
        intro j _
        rw [hf j]
        dsimp only [F]
        split_ifs
        · unfold recordCost; omega
        · simp
      _ ≤ ∑ i : Fin (n+1), 3*F (finCongr hn i) := by rw [Fin.sum_univ_castSucc]; omega
      _ = ∑ i : Fin (hopCount L h), 3*F i := Equiv.sum_comp (finCongr hn) (fun i => 3*F i)
      _ = _ := (mul_sum _ _ _).symm
  · have : IsEmpty (Fin ((r.routes h).interior e)) := by
      have hz : (r.routes h).interior e = 0 := by simp [routes,he]
      rw [hz]
      infer_instance
    rw [Finset.sum_of_isEmpty]
    exact Nat.zero_le _

/-- The actual `localRecords` for both modes of §6, retaining all old payloads and
histories, satisfies a bound independent of level and pack size. -/
theorem localRecords_subdivided_le (r : SiteRoutes p I d L) (expanded : Bool)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (old : ∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (r.origin v) = a) ≤ M) (b : I → Deck (d+1)) :
    localRecords (p.layout.subdivide (r.routes h)) expanded (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun _ => 0)) (fun v => productAddress d (r.physical h v) = b) ≤
      (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*M := by
  classical
  let w (e : p.layout.Edge) := recordCost expanded (p.layout.width e)
  let rows := sourceRows r.sourceAddress r.moveCode (fun e => (w e : ℝ))
  have hpos := sourceRows_nonneg r.sourceAddress r.moveCode (fun e => Nat.cast_nonneg (w e))
  have hrow (a : I → Deck (d+1)) : sourceMass rows a ≤ (M:ℝ) := by
    rw [show rows = _ by rfl,sourceMass_rows]
    have he : testedWidth w (fun e => r.sourceAddress e = a) ≤ M := by
      apply le_trans _ (old a)
      unfold localRecords
      change testedWidth w (fun e => r.sourceAddress e = a) ≤
        _ + testedWidth w (fun e => r.sourceAddress e = a) + _ + _
      omega
    unfold testedWidth at he
    have he' : (∑ e, if r.sourceAddress e = a then w e else 0) ≤ M := by
      convert! he using 2 with e
      split_ifs <;> rfl
    exact_mod_cast he'
  have hz := slotMass_le_max rows (endCarry (h := h) d) hpos hrow b
  change slotMass (sourceRows r.sourceAddress r.moveCode (fun e => (w e:ℝ))) _ b ≤ _ at hz
  rw [slotMass_rows] at hz
  have hZ : (∑ e, ∑ j : Fin (hopCount L h), if r.sourceAddress e * endCarry d (r.moveCode e,j) = b then
      w e else 0) ≤ Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h))*M := by
    exact_mod_cast hz
  rw [subdivision_records_eq]
  have horig : (fun v => productAddress d (r.physical h (.inl v)) = b) =
      fun v => reduceMove d (r.origin v) = b := by
    funext v
    change (productAddress d (r.site v) = b) = _
    rw [r.address_site]
  rw [horig]
  have hadd := sum_le_sum (s := (univ : Finset p.layout.Edge)) (fun e _ => r.equality_load (h := h) expanded b e)
  rw [← mul_sum] at hadd
  rw [add_mul,one_mul,mul_assoc]
  have final := Nat.add_le_add (old b) (hadd.trans (Nat.mul_le_mul_left 3 hZ))
  convert! final using 2
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Crossing Catalog Epoch Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

omit [Fintype I] in
/-- Recovering a lifted point uses the carry of its own tile, including on seams. -/
theorem carry_smul_normalize (x : HyperbolicHost I) (i : I) :
    gammaSL 1 (carry x i) • normalize x i = x i := by
  change gammaSL 1 (toTile x i)⁻¹ • (gammaSL 1 (toTile x i) • x i) = x i
  rw [map_inv,inv_smul_smul]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- Cover depth is bounded by the binary logarithm of the actual product tile count. -/
theorem depth_le_clog_tiles (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (l : ℕ) :
    l ≤ Nat.clog 2 (Fintype.card (I → Deck l)) + 2 := by
  cases l with
  | zero => omega
  | succ l =>
    cases l with
    | zero => omega
    | succ l =>
      have hp : 2^l ≤ Fintype.card (Deck (l+2)) := by
        rw [← Nat.card_eq_fintype_card,deck_card,tileCount_eq]
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 7^3) _).trans
          (Nat.le_mul_of_pos_right _ tileCount_two_bounds.1)
      have hs : Fintype.card (Deck (l+2)) ≤ Fintype.card (I → Deck (l+2)) :=
        Fintype.card_le_of_injective (Function.const I) Function.const_injective
      have h := Nat.clog_mono_right 2 (hp.trans hs)
      rw [Nat.clog_pow _ _ (by decide)] at h
      exact Nat.add_le_add_right h 2

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInitial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Epoch Finset
open scoped Classical

variable {D : ℕ} {P R I : Type*} [Fintype I] {bits : P → ℕ} {d : ℕ} {L h : ℝ}
  {p : Pack D P bits R} (s : SiteRoutes p I d L)

/-- Subdivision preserves the exact tensor and bounds both modes of the physical record count
with one catalog-dependent constant. -/
theorem initial_tensor_records [Fintype P] [CommSemiring R] (prior payload : p.layout.Site → ℕ) :
    (s.subdivided h).tensor = p.tensor ∧
    ∀ (expanded : Bool) (M : ℕ), (∀ a : I → Deck (d+1), localRecords p.layout expanded prior payload
      (fun v => reduceMove d (s.origin v) = a) ≤ M) →
      ∀ b, 1 + localRecords (s.subdivided h).layout expanded
        (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => productAddress d (s.physical h v) = b) ≤
        (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L h)))*(1+M) := by
  refine ⟨s.tensor_subdivided h,?_⟩
  intro ex M hold b
  have hr := s.localRecords_subdivided_le (h := h) ex prior payload M hold b
  apply (Nat.add_le_add_left hr 1).trans
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundInputGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- The exact image of the public count encoder is the predicate tested by the physical
bank circuit after the disjoint input cable rows are sorted. -/
theorem word_image (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool) :
    (∃ q, g = (F.codec room).word i.val i.isLt c q) ↔
      Accepted e (F.stage i c).matched (fields (e := e) w i g) := by
  let E := F.indices room i c
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (F.stage i c).matched (f (f.symm (E.symm q).val))
    rw [f.apply_symm_apply]
    exact (E.symm q).property
  · intro h
    let u : {v // Accepted e (F.stage i c).matched v} := ⟨f g,h⟩
    refine ⟨E u,?_⟩
    change g = f.symm (E.symm (E u)).val
    rw [E.symm_apply_apply]
    exact (f.symm_apply_apply g).symm

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicRelativeSerializer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSiteProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Round Catalog Packing
open scoped Classical

variable {I P : Type} [Fintype I] {D m b k : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {h H ν L : ℝ}
    (path : StagePath b e I h H ν)

omit [NeZero D] [Field K] in
/-- Reindexing does not alter the underlying actual routes or sites. -/
theorem reindexRoutes_heq {a z : ℕ} (he : a = z) {p : Pack D P bits K} (routes : SiteRoutes p I a L) :
    HEq (reindexRoutes he routes) routes := by cases he; rfl

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundFlatSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D k b d : ℕ} {L : ℝ} {bits : P → ℕ} {R : Type*}
variable {p : Pack D (Port k P b) (width bits k b) R} (s : SiteRoutes p I d L)

/-- All descriptor and expanded record counts agree, even for an arbitrary set of sites. -/
theorem flatten_records [Fintype P] [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (ex : Bool) (prior payload : p.layout.Site → ℕ) (test : p.layout.Site → Prop) :
    localRecords (flattenPack b p).layout ex prior payload test = localRecords p.layout ex prior payload test := by
  classical
  unfold localRecords testedWidth
  apply congrArg₂ Nat.add rfl
  rw [← Equiv.sum_comp (portEquiv k P b) (fun z => if test ((flattenPack b p).layout.attach z)
    then recordCost ex (bits z.2) else 0)]
  apply sum_congr rfl
  intro z _
  change (if test (p.layout.attach ((portEquiv k P b).symm ((portEquiv k P b) z))) then
      recordCost ex (bits ((portEquiv k P b z).2)) else 0) = _
  rw [Equiv.symm_apply_apply,← width_portEquiv bits k b z]

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- Summed expanded records pay for every bit of every old cable, including
cables which are presently uncharged. -/
theorem totalWidth_le_records {D : ℕ} {P T : Type*} [Fintype P] [Fintype T]
    {bits : P → ℕ} (N : Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ)
    (cap : ℕ) (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap) :
    (∑ e, N.width e) ≤ Fintype.card T * cap := by
  have all := localRecords_near N true prior payload tile Finset.univ
  simp only [Finset.mem_univ] at all
  have widths : (∑ e, N.width e) ≤ localRecords N true prior payload (fun _ => True) := by
    simp only [localRecords,testedWidth,recordCost,↓reduceIte]
    have here := Finset.sum_le_sum (s := Finset.univ) fun e _ => Nat.le_add_left (N.width e) 1
    omega
  exact widths.trans (all.le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hc t))

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenDenseTemplates
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

omit [NeZero D] [Field K] in
/-- Reindexing all cables at their public stored row preserves the geometric
input predicate, including every distinct charged midpoint and the common cap. -/
theorem placedAt_dense {S : Finset (HyperbolicHost I)} (hp : PlacedAt S hCap p)
    {rows : ℕ} (slot : p.pack.layout.Edge ↪ Fin rows) : PlacedAt S hCap (p.dense slot) := by
  let f := Names.denseSlot p.pack.layout slot
  refine ⟨hp.sites,?_,?_⟩
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := (p.dense_marks slot x).1
    rw [hs.1,hs.2]
    exact hp.short x (ha ▸ he)
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := p.dense_marks slot x
    obtain ⟨hc,hne⟩ := ((p.dense slot).active_iff _).mp he
    rw [hs.1,hs.2] at hne
    rw [ha.2,hs.1,hs.2]
    exact hp.midpoint x ((p.active_iff x).mpr ⟨ha.1 ▸ hc,hne⟩)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRouteRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- The product address joined from the source (or target) of a physical cable. -/
theorem endpoints_origin {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w) (e : p.layout.Edge) (side : Bool) (j : ProductSlots q (d+1)) :
    (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x (.inr ((row.edge e,side),j)) =
      productWires (d+1) (fun i => (r.origin (if side then p.layout.src e else p.layout.dst e) (enum i) : Deck (d+1))) j := by
  let vals := fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w => x (.inr (.inr v))
  have hx : (Frame.initial fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w =>
      (.inr (.inr v) : Pins (allowedMoves I L) q (d+1) s.sites s.edges w)).eval x = vals := funext fun _ => by simp [vals]
  have he := PublicEndpoints.join_occupied p.layout row.site row.edge dummy fit ready.names e
  simp only [endpoints,Frame.withInput_eval_inr,Frame.subst_eval,Frame.select_eval,hx]
  cases side
  · exact (he.2.1 j).trans (ready.origins _ j)
  · exact (he.1 j).trans (ready.origins _ j)

/-- Only the single sparse batched join is charged for the dynamic endpoint addresses. -/
theorem endpoints_size (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    (endpoints q d V E w Move fit).size ≤
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q d)+1)^3 := by
  simpa [endpoints] using PublicEndpoints.join_size (cables := E) (ProductSlots q d) w fit

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicWordRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- Every actual physical histogram of the named program fits the supplied word widths. -/
theorem fits : (program e stage room kernel names extra closed).Fits w := room

/-- Once the actual occupied reconstruction kernel checks the profile counts on these
named admissible inputs, its successor semantics on the full assigned state is exact by
construction. In particular this does not require deterministic motion selection on any
other representative of the same physical pack. -/
theorem correct (guards : ∀ (i : Fin b) (c : Fin k → Admissible good i.val)
    (g : Pin (Cube D) B lev e.count w i.val → Bool),
    ((kernel i.val i.isLt).eval (Sum.elim (fun p : Fin k × W i.val => (c p.1).val.words p.2) g) (.inr ()) = true
      ↔ BankCircuit.Accepted e (stage i c).matched (fields (e := e) w i g))) :
    let F := program e stage room kernel names extra closed
    LocalCorrect (F.codec (fits e stage room kernel names extra closed)) (represents (good := good)) kernel := by
  let F := program e stage room kernel names extra closed
  let hF : F.Fits w := room
  constructor
  · intro j hj c y g hy
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    exact (guards ⟨j,hj⟩ c g).trans (F.word_image hF ⟨j,hj⟩ c g).symm
  · intro j hj c y g q hy hq
    have he : y = fun a => (c a).val.words := funext hy
    subst y
    subst g
    rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoundaryPoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.Catalog Shortening.PublicRelative Crossing Cover Cover.AddressCircuit Epoch
open StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem productMul_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (ProductSlots q l ⊕ ProductSlots q l) (ProductSlots q l),
      f.size ≤ 1 + q*C*(l+1)^e ∧ ∀ a b : Fin q → Deck l,
        f.eval (Sum.elim (productWires l a) (productWires l b)) = productWires l (a*b) := by
  obtain ⟨C,e,hm⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨f,hf,ev⟩ := hm l
  let wires (i : Fin q) : Slots (width l) ⊕ Slots (width l) → ProductSlots q l ⊕ ProductSlots q l :=
    Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))
  let row (i : Fin q) := f.subst (Frame.initial (wires i))
  obtain ⟨out,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) row
  refine ⟨out.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [row,Nat.mul_assoc] using hs.trans (Nat.add_le_add_left (Finset.sum_le_sum
      (fun (i : Fin q) _ => show (row i).size ≤ C*(l+1)^e by simpa [row] using hf)) 1)
  · intro a b
    let x := Sum.elim (productWires l a) (productWires l b)
    have hw (i : Fin q) : (Frame.initial (wires i)).eval x = Sum.elim (deckWires l (a i)) (deckWires l (b i)) := by
      funext j
      cases j <;> simp [wires,x,productWires]
    funext j
    rw [Frame.select_eval]
    change out.eval x ⟨j.1,j.2⟩ = _
    rw [he]
    exact (Frame.subst_eval f (Frame.initial (wires j.1)) x j.2).trans
      (by rw [hw,ev]; rfl)

variable {I M : Type*} [Fintype I] [Fintype M] {q : ℕ} (enum : Fin q ≃ I)

/-- A single lookup of a relative template provides its canonical chart index and its
tile carry. Right multiplication by that carry gives the true tile of the translated
point, including boundary points. The polynomial bound is uniform over the point table. -/
theorem translatedPoint_frames (S : Finset (HyperbolicHost I)) :
    ∃ C e : ℕ, ∀ (d : ℕ) (point : M → HyperbolicHost I),
      ∃ f : Frame (M ⊕ ProductSlots q (d+1)) (ProductSlots q (d+1) ⊕ ↥S),
        f.size ≤ C*(d+2)^e ∧ ∀ m (a : I → gamma 1),
          f.eval (Sum.elim (fun s => decide (s=m)) (productWires _ (fun i => (a (enum i) : Deck (d+1))))) =
            quotientRow enum S d rfl (productProjection (d+1) (translatePoint a (point m))) := by
  obtain ⟨U,u,hm⟩ := productMul_frames
  let B : TimeBound := 1 + .const (q*U)*TimeBound.variable^u +
    .const (Fintype.card M*(3*Fintype.card M+2)) +
    (.const (90*q)*TimeBound.variable + .const (Fintype.card ↥S)) * .const (2*Fintype.card M+1)
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d point
  let l := d+1
  let one (m : M) := fun t => decide (t=m)
  have hinj : Function.Injective one := by
    intro a b h
    have h' := congrFun h a
    simpa [one] using h'
  let tab (m : M) : ProductSlots q l ⊕ ↥S → Bool := Sum.elim
    (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i)))
    (fun t => decide (t.val=normalize (point m)))
  obtain ⟨table,ht,et⟩ := lookupFrame one hinj tab
  obtain ⟨mul,hs,em⟩ := hm q l
  let source := (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).withInput
  let pair : ProductSlots q l ⊕ ProductSlots q l → (M ⊕ ProductSlots q l) ⊕ (ProductSlots q l ⊕ ↥S) :=
    Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (.inl i))
  let suffix := parallelFrame (mul.subst (Frame.initial pair)) (Frame.initial (fun i : ↥S => .inr (.inr i)))
  refine ⟨suffix.subst source,?_,?_⟩
  · have hc : Fintype.card (ProductSlots q l ⊕ ↥S) = 90*q*(d+2)+Fintype.card ↥S := by
      simp [ProductSlots,Slots,Cover.AddressCircuit.width,l]; ring
    rw [hc] at ht
    have hsize : (suffix.subst source).size = table.size + mul.size := by simp [suffix,source]
    rw [hsize]
    have h := hb (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const,TimeBound.eval_numeral] at h
    change mul.size ≤ 1 + q*U*(d+2)^u at hs
    omega
  · intro m a
    let x := Sum.elim (one m) (productWires l (fun i => (a (enum i) : Deck l)))
    have ht : (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).eval x = tab m := by
      have hi : (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l)).eval x = one m := funext fun _ => by simp [x]
      funext j
      rw [Frame.subst_eval,hi,et]
    have hp : (Frame.initial pair).eval (source.eval x) = Sum.elim
        (productWires l (fun i => (a (enum i) : Deck l)))
        (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i))) := by
      funext j
      cases j with
      | inl j => simp [pair,source,x]
      | inr j => simp only [pair,Frame.initial_eval,Sum.elim_inr,source,Frame.withInput_eval_inr,ht,tab,Sum.elim_inl]
    funext j
    cases j with
    | inl j =>
      change (suffix.subst source).eval x (.inl j) = _
      simp only [Frame.subst_eval,suffix,parallelFrame_eval_inl,hp,em,quotientRow,Sum.elim_inl,
        productAddress_translate]
      rfl
    | inr j =>
      change (suffix.subst source).eval x (.inr j) = _
      rw [Frame.subst_eval]
      simp only [suffix,parallelFrame_eval_inr,Frame.initial_eval,source,Frame.withInput_eval_inr,ht,
        tab,Sum.elim_inr,quotientRow,relative_projection,normalize_translate]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionPointers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open ParseBatchSort BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {M : Type*} [Fintype M] {q l V E w extra : ℕ}

omit [Fintype M] in
private theorem ptr_size (e : Fin E) (j : Fin w) (p : Pointer) :
    (ptrExpr (M := M) (q := q) (l := l) (V := V) e j p).size = 1 := by cases p <;> rfl

/-- Constant gates per bit suffice: the equality-site ID is a static literal. -/
theorem cableFrame_size (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    (cableFrame M q l V E w extra).size ≤ (extra+1)*E*(2+3*w)*8 := by
  have h (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
      (bitExpr (M := M) (q := q) (l := l) (V := V) e j b).size ≤ 8 := by
    rcases b with (b | b | ⟨side,bit⟩)
    · cases b <;> simp [bitExpr,Expr.size]
      split <;> simp [Expr.size]
    · simp only [bitExpr]; split <;> simp [Expr.size]
    · simp [bitExpr,mux,Expr.size,ptr_size]
  have b := Frame.step_size_le (Frame.initial (id : Pins M q l V E w → _))
    (fun a : Fin ((extra+1)*E) × CableBit w => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)
    8 (fun a => h _ _ _)
  simpa [cableFrame,CableBit,Nat.mul_comm 8,show w + 2*w=3*w by omega] using b

private theorem bit_eval (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),b) = (bitExpr e j b).eval x := by
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simp [cableFrame,hx]

theorem cableFrame_present (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl true) =
      if j.val=0 then x (.inl (e,.inl ())) else x (.inr (.inl e)) := by rw [bit_eval]; simp [bitExpr]; split <;> rfl

theorem cableFrame_charge (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl false) = x (.inr (.inl e)) := by
  rw [bit_eval]; rfl

theorem cableFrame_width (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inl b))) =
      if j.val=0 ∨ x (.inr (.inl e))=true then value (fun b => x (.inr (.inr (.inr (e,.inl b))))) else 0 := by
  simp_rw [bit_eval]
  by_cases hj : j.val=0
  · simp [bitExpr,hj,Expr.eval]
  · have hz : value (fun _ : Fin w => false) = 0 := by
      induction w with
      | zero => rfl
      | succ k ih => simpa [value] using ih
    cases he : x (.inr (.inl e)) <;> simp [bitExpr,hj,he,Expr.eval,hz]

theorem cableFrame_pointer (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (side : Bool) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inr (side,b)))) =
      (pointer V extra e.val j.val (x (.inr (.inl e))) side).value x e := by
  have hp (p : Pointer) : value (fun b => (ptrExpr e b p).eval x) = p.value x e := by
    cases p with
    | old side => rfl
    | equality n => exact ParseRecords.bigValue_testBit w n
  simp_rw [bit_eval,bitExpr,mux_eval,Expr.eval]
  by_cases he : x (.inr (.inl e)) = true
  · simp [he,hp]
  · have hf := Bool.eq_false_iff.mpr he
    simp [hf,hp]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalMoveFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Epoch Crossing Shortening StackFrame RationalHitting
open ParseBatchVerifier
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

private theorem bitEqual_eval {X : Type*} (a b : X) (x : X → Bool) :
    (bitEqual a b).eval x = true ↔ x a = x b := by
  cases ha : x a <;> cases hb : x b <;> simp [bitEqual,Expr.eval,ha,hb]

private theorem equalWords_size (q l : ℕ) :
    (equalWords q l).size ≤ 900*q*(l+1)+1 := by
  have h := Frame.step_size_le (Frame.initial (id : ProductSlots q l ⊕ ProductSlots q l → _))
    (fun _ : Unit => every fun i : Fin (Fintype.card (ProductSlots q l)) =>
      let t := (Fintype.equivFin (ProductSlots q l)).symm i
      bitEqual (.inl t) (.inr t)) (10*Fintype.card (ProductSlots q l)+1)
    (fun _ => every_size _ 9 (fun _ => le_rfl))
  simpa [equalWords,ProductSlots,Slots,Cover.AddressCircuit.width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem equalWords_eval (q l : ℕ) (x y : Fin q → Deck l) :
    (equalWords q l).eval (Sum.elim (productWires l x) (productWires l y)) () = true ↔ x=y := by
  let z := Sum.elim (productWires l x) (productWires l y)
  have hi : (Frame.initial id).eval z = z := funext (Frame.initial_eval id z)
  change (equalWords q l).eval z () = true ↔ _
  simp only [equalWords,Frame.step_eval,hi,every_eval,bitEqual_eval,z,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h
    funext i
    apply deckWires_injective l
    funext j
    simpa only [Equiv.symm_apply_apply,productWires] using h (Fintype.equivFin _ (i,j))
  · rintro rfl; exact fun _ => rfl

/-- Test a single right multiplication against the other end. The cost is
uniform over all fixed displacements in the current quotient. -/
theorem aligned_frames (q : ℕ) : ∃ C k : ℕ, ∀ l (step : Fin q → Deck l),
    ∃ f : Frame (CableIn q l) Unit, f.size ≤ C*(l+1)^k ∧ ∀ charge src dst,
      f.eval (cableInput charge src dst) () = true ↔ dst = src*step := by
  obtain ⟨M,m,hM⟩ := deckMul_frames
  let B : TimeBound := 2 + .const q * (.const 180 * TimeBound.variable + .const M*TimeBound.variable^m) +
    .const (900*q)*TimeBound.variable
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro l step
  obtain ⟨mul,hs,hmul⟩ := hM l
  let src (i : Fin q) := (Frame.initial (id : CableIn q l → _)).step
    (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
      (fun j => Expr.const (deckWires l (step i) j)))
  let lane (i : Fin q) := mul.subst (src i)
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) lane
  let pair := parallelFrame (bank.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩))
    (Frame.initial fun j : ProductSlots q l => (.inr (false,j) : CableIn q l))
  refine ⟨(equalWords q l).subst pair,?_,?_⟩
  · have hsrc (i : Fin q) : (src i).size ≤ 180*(l+1) := by
      have h := Frame.step_size_le (Frame.initial (id : CableIn q l → _))
        (Sum.elim (fun j : Slots (width l) => Expr.input (.inr (true,i,j)))
          (fun j => Expr.const (deckWires l (step i) j))) 1 (by rintro (j|j) <;> rfl)
      apply h.trans
      simp [Slots,Cover.AddressCircuit.width]
      ring_nf
      rfl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show (lane i).size ≤ 180*(l+1)+M*(l+1)^m by rw [show lane i = _ from rfl,Frame.subst_size]; exact Nat.add_le_add (hsrc i) hs)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hout := equalWords_size q l
    simp only [Frame.subst_size,pair,parallelFrame_size,Frame.select_size,Frame.initial_size,add_zero]
    apply le_trans (b := B.eval (l+1)) _ (hc (l+1) (by omega))
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable]
    omega
  · intro ch x y
    let z := cableInput ch x y
    have hr (i : Fin q) : (src i).eval z = Sum.elim (deckWires l (x i)) (deckWires l (step i)) := by
      funext j
      cases j <;> simp [src,z,cableInput,Expr.eval,productWires]
    have hp : pair.eval z = Sum.elim (productWires l (x*step)) (productWires l y) := by
      funext j
      cases j with
      | inl j =>
        simp only [pair,parallelFrame_eval_inl,Frame.select_eval,he,lane,Frame.subst_eval,hr,hmul,Sum.elim_inl]
        rfl
      | inr j => simp [pair,z,cableInput,Frame.initial_eval]
    change ((equalWords q l).subst pair).eval z () = true ↔ _
    rw [Frame.subst_eval,hp,equalWords_eval,eq_comm]

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) (L : ℝ)

set_option maxHeartbeats 1000000 in
/-- Scan the fixed move list once, including the identity used by the charge mask. -/
theorem move_frames : ∃ C k : ℕ, ∀ d, ∃ f, MoveSemantics enum L d f ∧ f.size ≤ C*(d+2)^k := by
  obtain ⟨M,m,hM⟩ := aligned_frames q
  let Move := ↥(allowedMoves I L)
  let n := Fintype.card Move
  let B : TimeBound := 1 + .const (n+1)*(.const M*TimeBound.variable^m) + .const ((n+1)*(3*n+4))
  obtain ⟨C,k,_,_,hc⟩ := B.growth
  refine ⟨C,k,?_⟩
  intro d
  let disp : Option Move → I → gamma 1 := Option.elim' 1 Subtype.val
  choose test ht he using fun s => hM (d+1) (reduceMove d (disp s) ∘ enum)
  obtain ⟨bank,hbank,hb⟩ := exists_parallelFrames (out := fun _ : Option Move => Unit) test
  let finish : Unit ⊕ Move → Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move, Unit)) := Sum.elim
    (fun _ => .and (.input (.inl (.inl ()))) (.not (.input (.inr ⟨none,()⟩))))
    (fun t => .and (.input (.inr ⟨some t,()⟩))
      (every fun j : Fin n => if j < Fintype.equivFin Move t
        then .not (.input (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) else .const true))
  let f := bank.withInput.step finish
  have hit (b) (x y : I → Deck (d+1)) (s : Option Move) :
      bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨s,()⟩) = true ↔
        y = x * reduceMove d (disp s) := by
    rw [Frame.withInput_eval_inr,hb,he]
    constructor
    · intro h; funext i; simpa [Function.comp_def] using congrFun h (enum.symm i)
    · intro h; subst y; rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro b x y
    apply Bool.eq_iff_iff.mpr
    simp only [f,Frame.step_eval,finish,Sum.elim_inl,Expr.eval,Bool.and_eq_true,Frame.withInput_eval_inl,
      Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
    change (b = true ∧ ¬ bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum)) (.inr ⟨none,()⟩) = true) ↔ _
    rw [hit]
    have h : reduceMove d (disp none) = 1 := funext fun _ => rfl
    rw [h,mul_one]; exact and_congr_right fun _ => ne_comm
  · intro b x y t
    simp only [f,Frame.step_eval,finish,Sum.elim_inr,Expr.eval,Bool.and_eq_true,every_eval,hit]
    apply and_congr_right
    intro _
    constructor
    · intro h j hj
      apply le_of_not_gt
      intro hlt
      have hl : j < Fintype.equivFin Move t := hlt
      have hno := h j
      rw [ite_eq_left hl] at hno
      change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
        (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true at hno
      have hy := (hit b x y (some ((Fintype.equivFin Move).symm j))).mpr (Finset.mem_filter.mp hj).2
      rw [hy] at hno; contradiction
    · intro h j
      by_cases hj : j < Fintype.equivFin Move t
      · rw [ite_eq_left hj]
        change (! bank.withInput.eval (cableInput b (x ∘ enum) (y ∘ enum))
          (.inr ⟨some ((Fintype.equivFin Move).symm j),()⟩)) = true
        rw [Bool.not_eq_true',Bool.eq_false_iff]
        intro heq
        let t' : Move := (Fintype.equivFin Move).symm j
        have hs : y = x * reduceMove d t'.val := (hit b x y (some t')).mp heq
        have hm : j ∈ SiteRoutes.alignedIndices L d x y := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hs⟩
        exact hj.not_ge (h j hm)
      · simp [hj,Expr.eval]
  · have hn : Fintype.card (Unit ⊕ Move) = n+1 := by simp [n,Nat.add_comm]
    have hbnd := Frame.step_size_le bank.withInput finish (3*n+4) (by
      rintro (u|t)
      · change 4 ≤ _; omega
      · change 1 + _ + 1 ≤ _
        have h := every_size (fun j : Fin n => if j < Fintype.equivFin Move t
          then Expr.not (Expr.input (Sum.inr (⟨some ((Fintype.equivFin Move).symm j),()⟩ : Σ _ : Option Move,Unit)))
          else (Expr.const true : Expr (CableIn q (d+1) ⊕ (Σ _ : Option Move,Unit)))) 2
          (fun j => by split <;> simp [Expr.size])
        omega)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_option,nsmul_eq_mul] at hsum
    rw [Frame.withInput_size,hn] at hbnd
    have h := hc (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_const,TimeBound.eval_numeral,
      TimeBound.eval_pow,TimeBound.eval_variable] at h
    change (bank.withInput.step finish).size ≤ _
    apply hbnd.trans
    have hs' : bank.size ≤ 1+(n+1)*(M*(d+2)^m) := hbank.trans (Nat.add_le_add_left hsum 1)
    omega

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSiteFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Shortening.Catalog Shortening.PublicRelative Epoch
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {I : Type} [Fintype I] {q a : ℕ} (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I))

private theorem deep_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ f, MovesSite (a := a) enum S (g := g) (d+2*a) f ∧
      f.size ≤ C*(d+1)^k := by
  let rel (t : ↥S) (i : Fin q) := (t.val (enum i)).toSL2R
  obtain ⟨C,k,h⟩ := geometricPackRow_frames (T := ↥S) (I := Empty) (fun i : Fin q => hg (enum i))
  refine ⟨C+90*q*(6*a+2)+S.card, max 1 k,?_⟩
  intro d hd
  let l := d+2*a
  let X := ↥S ⊕ ProductSlots q (l+2*a)
  obtain ⟨f,hsize,he⟩ := h d hd (Equiv.refl _) rel (fun _ _ j => j.elim)
  let pins : ↥S ⊕ (ProductSlots q l ⊕ ProductSlots q (l+2*a)) → Expr X := Sum.elim
    (fun t => .input (.inl t)) (Sum.elim (fun s => .const (productWires l (fun _ : Fin q => 1) s))
      (fun s => .input (.inr s)))
  let read := (Frame.initial id).step pins
  refine ⟨(f.select Sum.inl).subst read,?_,?_⟩
  · intro x hx
    let t : ↥S := ⟨normalize x,hx⟩
    let one (i : Fin q) : gamma 1 := 1
    let old i := carry x (enum i)
    have hr : read.eval (liftRow enum S _ x hx) =
        rowInput t (fun i => (one i : Deck l)) (fun i => (old i : Deck (l+2*a))) := by
      funext j
      rcases j with u | s | s <;> simp [read,pins,liftRow,rowInput,Expr.eval,one,old,t,tileWord]
    funext j
    rw [Frame.subst_eval,hr,Frame.select_eval,he t one old]
    change deckWires l (Cover.Frame.frameCarry (gammaSL 1 1 * (g (enum j.1) *
      (gammaSL 1 (carry x (enum j.1)) * (normalize x (enum j.1)).toSL2R))) : Deck l) j.2 = _
    rw [map_one,one_mul]
    unfold Cover.Frame.frameCarry
    rw [mul_smul,mul_smul,UpperHalfPlane.toSL2R_smul_I,carry_smul_normalize]
    rfl
  · have hr := Frame.step_size_le (Frame.initial (id : X → X)) pins 1 (by
        rintro (t | s | s) <;> rfl)
    have hout : read.size ≤ S.card + 90*q*(l+1)+90*q*(l+2*a+1) := by
      simpa [read,ProductSlots,StackFrame.Slots,width,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,
        Nat.mul_assoc,Nat.add_assoc] using hr
    have hu : (d+1)^k ≤ (d+1)^max 1 k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hlin : d+1 ≤ (d+1)^max 1 k := (pow_one (d+1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    rw [Frame.subst_size,Frame.select_size]
    -- Wiring the fixed unit shift uses one gate per field.
    have h1 : S.card ≤ S.card*(d+1)^max 1 k := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hl : (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1)^max 1 k :=
      (show (l+1)+(l+2*a+1) ≤ (6*a+2)*(d+1) by dsimp [l]; nlinarith).trans
        (Nat.mul_le_mul_left _ hlin)
    have h₂ := Nat.mul_le_mul_left (90*q) hl
    have h₃ := Nat.mul_le_mul_left C hu
    rw [Nat.mul_add] at h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

private theorem small_frame {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) (d : ℕ) :
    ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f := by
  let l := d+2
  let z := l+2*a
  let A := ↥S × (Fin q → Deck z)
  let enc (v : A) : ↥S ⊕ ProductSlots q z → Bool :=
    Sum.elim (fun t => decide (t=v.1)) (productWires z v.2)
  let point (v : A) : SurfaceHost I z :=
    WithLp.toLp 2 fun i => pointFromTile z (v.1.val i) (v.2 (enum.symm i))
  let table (v : A) := productWires l fun i => productAddress (d+1)
    (productMotion l (Equiv.refl _) hg (point v)) (enum i)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Prod.ext
    · have hh := congrFun eqn (.inl x.1)
      simpa [enc] using hh
    · funext i
      apply deckWires_injective z
      exact funext fun j => congrFun eqn (.inr (i,j))
  obtain ⟨f,_,hf⟩ := lookupFrame enc inj table
  refine ⟨f,?_⟩
  intro x hx
  let key : A := (⟨normalize x,hx⟩,fun i => (carry x (enum i) : Deck z))
  have hp : point key = productProjection z x := by
    ext1 i
    change pointFromTile z (normalize x i) (carry x (enum (enum.symm i)) : Deck z) = _
    rw [Equiv.apply_symm_apply]
    change projectPoint z (gammaSL 1 (carry x i) • normalize x i) = _
    rw [carry_smul_normalize]; rfl
  have he : liftRow enum S z x hx = enc key := rfl
  rw [he,hf]
  change productWires l (fun i => productAddress (d+1) (productMotion l (Equiv.refl _) hg (point key)) (enum i)) = _
  rw [hp]; rfl

/-- For every output level at least two the actual rounded site address is
read by a polynomial-size shared circuit. The constants depend only on the
fixed motion and catalog. -/
theorem site_frames {g : I → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C k : ℕ, ∀ d, ∃ f, MovesSite (a := a) enum S (g := g) (d+2) f ∧ f.size ≤ C*(d+3)^k := by
  obtain ⟨C,k,hdeep⟩ := deep_frames enum S hg
  choose f hf using fun i : Fin (2*a) => small_frame enum S hg i.val
  let M := Finset.univ.sup (fun i => (f i).size)
  refine ⟨C+M,k,?_⟩
  intro d
  by_cases hd : d+1 < 2*a
  · let i : Fin (2*a) := ⟨d,by omega⟩
    refine ⟨f i,hf i,(Finset.le_sup (f := fun i => (f i).size) (Finset.mem_univ i)).trans ?_⟩
    exact (Nat.le_add_left M C).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*a ≤ d+1 by omega)
    have hz : d+2 = (u+1)+2*a := by omega
    obtain ⟨y,hy,hs⟩ := hdeep (u+1) (by omega)
    rw [hz]
    refine ⟨y,hy,hs.trans ?_⟩
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) _)

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalCandidate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Catalog PublicRelative PublicSegments PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q lev V E w a : ℕ} {Data P : Type} [Fintype Data] {R : Type*} {bits : P → ℕ}
  (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))

private theorem fromField_projection {l : ℕ} (hl : lev+1=l) (u : HyperbolicHost (Cube D))
    (h : relative lev (productProjection (lev+1) u) ∈ S) :
    siteBits (productProjection (lev+1) u) h ∘ fromField enum S hl = liftRow enum S l u h := by
  subst l
  funext j
  cases j <;> rfl

private theorem projection_cast {I : Type} {n l : ℕ} (h : n=l) (u : HyperbolicHost I) :
    levelCast h (productProjection n u) = productProjection l u := by cases h; rfl

variable {d : ℕ} (hl : lev+1=d+2+2*a)
  (field : FieldBit (↥S) (Cube D) (lev+1) → Data) {g : Cube D → Cover.Frame.SL}
  (hg : ∀ i, Cover.Frame.Clears (g i) a)

variable {p : PlacedPack D P bits R (Cube D) lev} (dir : Normalized.Directory p V E)

/-- Exact low coordinates on each occupied site in its original row. -/
theorem movedSiteBank (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one) :
    ∃ f : Frame (Input Data V E w) (Fin V × ProductSlots q (d+2)), f.size ≤ 1+V*one.size ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        ∀ v j, f.eval x (dir.sites v,j) = productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
  let pin (i : Fin V) j : Input Data V E w := .inr (.inr (.inl (i,field (fromField enum S hl j))))
  let lane i := one.subst (Frame.initial (pin i))
  obtain ⟨bank,hb,he⟩ := exists_parallelFrames (out := fun _ : Fin V => ProductSlots q (d+2)) lane
  refine ⟨bank.select (fun j => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [lane] using hb
  · intro P R bits p dir x h v j
    obtain ⟨u,hu⟩ := Framed.exists_site_lift (lev+1) (p.site v)
    have hc := h.geometry.valid v
    rw [← hu] at hc
    have hr : (Frame.initial (pin (dir.sites v))).eval x = liftRow enum S (d+2+2*a) u hc := by
      rw [← fromField_projection enum S hl u hc]
      funext t
      rw [Frame.initial_eval]
      change x (.inr (.inr (.inl (dir.sites v,field (fromField enum S hl t))))) = _
      have hz := h.geometry.payload v (fromField enum S hl t)
      simpa only [Function.comp_apply,← hu] using hz
    rw [Frame.select_eval,he,show lane (dir.sites v) = one.subst (Frame.initial (pin (dir.sites v))) from rfl,
      Frame.subst_eval,hr,ho u hc]
    rw [addressAfter,← hu,projection_cast]; rfl

set_option maxHeartbeats 1800000 in
/-- One sparse join of the candidate's moved site coordinates handles all
endpoint queries. Its two remaining gate terms are one site frame per site
and one move test per cable. -/
theorem candidate_frames (L : ℝ) (fit : V ≤ 2^w)
    (one : Frame (↥S ⊕ ProductSlots q (d+2+2*a)) (ProductSlots q (d+2)))
    (ho : MovesSite enum S (g := g) (d+2) one)
    (move : Frame (CableIn q (d+2)) (Unit ⊕ ↥(allowedMoves (Cube D) L)))
    (hm : MoveSemantics enum L (d+1) move) :
    ∃ f : Frame (Input Data V E w) (RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w),
      f.size ≤ (1+V*one.size) + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q (d+2))+1)^3 +
        (1+E*move.size) ∧
      ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
        (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        CandidateRows enum hl hg dir L (f.eval x) := by
  let T := ProductSlots q (d+2)
  let X := Input Data V E w
  obtain ⟨sites,hsites,horigin⟩ := movedSiteBank (V := V) (E := E) (w := w) enum S hl field hg one ho
  let old := Frame.initial (fun j : Fin E × (Fin w ⊕ Bool × Fin w) => (.inr (.inr (.inr j)) : X))
  let place := parallelFrame sites old
  let join := PublicEndpoints.join T w fit (cables := E)
  let both := (join.subst place).withInput
  let Aug := X ⊕ PublicEndpoints.Outputs T V E w w
  let read (e : Fin E) : CableIn q (d+2) → Aug :=
    Sum.elim (fun _ => .inl (.inr (.inl e))) (fun j => .inr (.inr ((e,j.1),j.2)))
  let lane (i : Fin E) := move.subst (Frame.initial (read i))
  obtain ⟨bank,hbank,heval⟩ := exists_parallelFrames (out := fun _ : Fin E => Unit ⊕ ↥(allowedMoves (Cube D) L)) lane
  let pin : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Aug ⊕ (Σ _ : Fin E, Unit ⊕ ↥(allowedMoves (Cube D) L)) :=
    Sum.elim (fun j => j.2.elim (fun _ => .inl (.inl (.inl j.1))) (fun t => .inr ⟨j.1,.inr t⟩))
      (Sum.elim (fun e => .inr ⟨e,.inl ()⟩) (fun j => .inl (.inr (.inl j))))
  let f := (bank.withInput.subst both).select pin
  refine ⟨f,?_,?_⟩
  · have hj := PublicEndpoints.join_size (cables := E) T w fit
    have hb : bank.size ≤ 1+E*move.size := by simpa [lane] using hbank
    have htotal : f.size = (sites.size+join.size)+bank.size := by
      change (bank.withInput.subst both).size = _
      rw [Frame.subst_size]
      change (join.subst place).size+bank.size = _
      rw [Frame.subst_size]
      change (parallelFrame sites old).size+join.size+bank.size = _
      rw [parallelFrame_size,show old.size = 0 from rfl,add_zero]
    rw [htotal]
    exact Nat.add_le_add (Nat.add_le_add hsites hj) hb
  · intro P R bits p dir x hx
    have names : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (place.eval x) := by
      constructor
      · intro i side
        simpa [address,place,old] using hx.geometry.names.addresses i side
      · intro i
        simpa [place,old] using hx.geometry.names.widths i
    have copied (j : PublicEndpoints.Inputs T V E w w) : f.eval x (.inr (.inr j)) = place.eval x j := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inr,Frame.subst_eval,Frame.withInput_eval_inl]
      change (join.subst place).withInput.eval x (.inr (.inl j)) = _
      rw [Frame.withInput_eval_inr,Frame.subst_eval]
      exact join_input fit _ _
    have org (v : p.pack.layout.Site) (j : T) : place.eval x (.inl (dir.sites v,j)) =
        productWires (d+2) (addressAfter hl hg (p.site v) ∘ enum) j := by
      rw [show place = parallelFrame sites old from rfl,parallelFrame_eval_inl]
      exact horigin dir x hx v j
    have present (i : Fin E) : f.eval x (.inl (i,.inl ())) = x (.inl i) := by
      simp only [f,pin,Frame.select_eval,Sum.elim_inl,Frame.subst_eval,Frame.withInput_eval_inl]
      exact Frame.withInput_eval_inl _ _ _
    have test (i : Fin E) (j : Unit ⊕ ↥(allowedMoves (Cube D) L)) :
        f.eval x (j.elim (fun _ => .inr (.inl i)) (fun t => .inl (i,.inr t))) =
          move.eval ((Frame.initial (read i)).eval (both.eval x)) j := by
      cases j with
      | inl u => cases u; simp [f,pin,Frame.subst_eval,heval,lane]
      | inr t => simp [f,pin,Frame.subst_eval,heval,lane]
    have read_pair (i : Fin E) (v u : p.pack.layout.Site) (z : ℕ)
        (hj : JoinedRow fit (place.eval x) i (dir.sites v) (dir.sites u) z) :
        (Frame.initial (read i)).eval (both.eval x) = cableInput (x (.inr (.inl i)))
          (addressAfter hl hg (p.site v) ∘ enum) (addressAfter hl hg (p.site u) ∘ enum) := by
      funext j
      rcases j with t | ⟨b,j⟩
      · simp [read,both,cableInput]
      · cases b
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.2.1 j).trans (org u j)
        · simp only [Frame.initial_eval,read,Sum.elim_inr,both,Frame.withInput_eval_inr,Frame.subst_eval]
          exact (hj.1 j).trans (org v j)
    have pair (e : p.pack.layout.Edge) := read_pair (dir.cables e) (p.pack.layout.src e) (p.pack.layout.dst e)
      (p.pack.layout.width e) (join_occupied p.pack.layout dir.sites dir.cables dir.dummy fit names e)
    refine ⟨?_,fun v j => (copied _).trans (org v j),fun i => (present i).symm ▸ hx.present i,?_,?_,?_⟩
    · have h := funext copied
      exact h.symm ▸ names
    · intro e
      apply (test (dir.cables e) (.inl ())).trans
      rw [pair,hm.charge]
      exact congrArg (fun b => b && _) (hx.geometry.charge e)
    · intro i hi
      let v := dir.dummy (Packing.Names.rowSlot i)
      have h := read_pair i v v 0 (join_unused p.pack.layout dir.sites dir.cables dir.dummy fit names i hi)
      apply (test i (.inl ())).trans
      rw [h,hm.charge]
      simp
    · intro e t
      have ht := test (dir.cables e) (.inr t)
      change f.eval x (.inl (dir.cables e,.inr t)) = _ at ht
      rw [ht,pair]
      exact hm.first _ _ _ _

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalArgmin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalArgmin

open RouteRows PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Move : Type*} {q d V E w m : ℕ}

/-- Masking and summation count each active width once, including for an empty directory. -/
theorem scoreFrame_value [Fintype Move] (x : Pins Move q d V E w → Bool) :
    value ((scoreFrame Move q d V E w).eval x) = score x := by
  let mask := (Frame.initial id).step (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
  have he : (scoreFrame Move q d V E w).eval x = (sumFrame (Fin E) w).eval (mask.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [he,sumFrame_value,score]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x (.inr (.inl i)) <;>
    simp [mask,masked,StatementCircuit.Expr.eval,h,OAI.Computability.BorderVNP.PackedDeckScore.zeros]

theorem scoreFrame_size (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    (scoreFrame Move q d V E w).size ≤ scoreCost E w := by
  let b := Nat.clog 2 (E+1)
  have mask := Frame.step_size_le (Frame.initial id) (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
    3 (fun _ => le_rfl)
  have pad : 2^b ≤ 2*(E+1) := (TeamSorting.padding_lt_twice (by omega : 0 < E+1)).le
  have hs := (sumFrame_size (Fin E) w).trans (queryCost_le ..)
  simp only [batchBits,sumBits,Fintype.card_fin,Fintype.card_unit,Nat.add_zero] at hs
  change (sumFrame (Fin E) w).size ≤ 2^b * (150*(b+(w+b)+1)^3) at hs
  have hs' : (sumFrame (Fin E) w).size ≤ 300*(E+1)*(2*b+w+1)^3 := by
    apply (hs.trans (Nat.mul_le_mul_right _ pad)).trans_eq
    ring
  simpa only [scoreFrame,Frame.subst_size,scoreCost,Frame.initial_size,zero_add,
    Fintype.card_prod,Fintype.card_fin,b] using Nat.add_le_add mask hs'

/-- All output bits, including vacant rows and stable endpoint pointers, are dispatched. -/
theorem pins_card (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Fintype.card (Pins Move q d V E w) =
      E*(1+Fintype.card Move) + E + V*q*(90*(d+1)) + E*(3*w) := by
  simp [RouteRows.Pins,Shortening.PublicSegments.Raw,Shortening.PublicEndpoints.Inputs,
    Cover.AddressCircuit.ProductSlots,Cover.AddressCircuit.width,StackFrame.Slots]
  ring

/-- The selector flags are exactly the first minimizing ordinal. The returned
directory is that same candidate on every wire. -/
theorem exists_frame (Move : Type*) [Fintype Move] (m q d V E w : ℕ) :
    ∃ f : Frame (Fin m × Pins Move q d V E w) (Fin m ⊕ Pins Move q d V E w),
      f.size ≤ cost Move m q d V E w ∧
      ∀ (x : Fin m × Pins Move q d V E w → Bool),
        let best := (List.finRange m).argmin (fun i => score (fun j => x (i,j)))
        (∀ i, f.eval x (.inl i) = true ↔ best = some i) ∧
        ∀ i, best = some i → ∀ j, f.eval x (.inr j) = x (i,j) := by
  let R := Pins Move q d V E w
  let W := sumBits (Fin E) w
  let lane (i : Fin m) : Frame (Fin m × R) (Fin W) :=
    (scoreFrame Move q d V E w).subst (Frame.initial (fun j => (i,j)))
  obtain ⟨p,hsize,heval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin W) lane
  let scores := p.select (fun ij : Fin m × Fin W => ⟨ij.1,ij.2⟩)
  let chosen := (PackedDeckChoice.firstMin m W).subst scores
  let emit : Fin m ⊕ R → Expr ((Fin m × R) ⊕ Fin m) := Sum.elim
    (fun i => .input (.inr i)) (fun j => PackedChoiceMux.read Sum.inr (fun i => .inl (i,j)))
  refine ⟨chosen.withInput.step emit,?_,?_⟩
  · have hl (i : Fin m) : (lane i).size ≤ scoreCost E w := by
      simpa [lane] using scoreFrame_size Move q d V E w
    have hp : p.size ≤ 1 + m*scoreCost E w := hsize.trans (Nat.add_le_add_left
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) _)
    have hc := Nat.add_le_add hp (PackedDeckChoice.firstMin_size m W)
    have hout := Frame.step_size_le chosen.withInput emit (4*m+1) (fun j => by
      cases j with
      | inl i => simp [emit,StatementCircuit.Expr.size]
      | inr j => exact PackedChoiceMux.read_size ..)
    simp only [Frame.withInput_size,chosen,Frame.subst_size,scores,Frame.select_size,
      Fintype.card_sum,Fintype.card_fin] at hout
    exact hout.trans (Nat.add_le_add_right hc _)
  · intro x best
    have hscore (i : Fin m) : value (fun j => scores.eval x (i,j)) = score (fun j => x (i,j)) := by
      have h := scoreFrame_value (fun j => x (i,j))
      apply Eq.trans _ h
      apply congrArg value
      funext j
      simp only [scores,Frame.select_eval,heval,lane,Frame.subst_eval]
      congr 1
      funext k
      exact Frame.initial_eval _ _ _
    have hchoice (i : Fin m) : chosen.eval x i = true ↔ best = some i := by
      simp only [chosen,Frame.subst_eval,PackedDeckChoice.firstMin_eval,funext hscore,best]
    refine ⟨fun i => by simpa [emit,StatementCircuit.Expr.eval] using hchoice i,?_⟩
    intro i hi j
    have unique (a : Fin m) : chosen.withInput.eval x (.inr a) = true ↔ a=i := by
      simp only [Frame.withInput_eval_inr,hchoice,hi,Option.some.injEq,eq_comm]
    simpa [emit] using PackedChoiceMux.read_eval Sum.inr (fun a : Fin m => Sum.inl (a,j))
      (chosen.withInput.eval x) i unique

/-- A positive candidate count always supplies a minimizing candidate and its
score is bounded by that of each competing directory. -/
theorem exists_minimum (hm : 0 < m) (x : Fin m × Pins Move q d V E w → Bool) :
    ∃ i : Fin m, (List.finRange m).argmin (fun a => score (fun j => x (a,j))) = some i ∧
      ∀ a, score (fun j => x (i,j)) ≤ score (fun j => x (a,j)) := by
  cases h : (List.finRange m).argmin (fun a => score (fun j => x (a,j))) with
  | none =>
    have z := congrArg List.length (List.argmin_eq_none.mp h)
    simp at z
    omega
  | some i =>
    exact ⟨i,rfl,fun a => (List.argmin_eq_some_iff.mp h).2.1 a (List.mem_finRange a)⟩

/-- Including the generation of every candidate's site, endpoint and move
rows, terminal rounding has linear gate count in the physical rows times a
fixed polynomial in the cover level, word width and row address width. -/
theorem whole_cost_le (Move : Type*) [Fintype Move] (N q Cs ks Cm km : ℕ) :
    ∃ G k : ℕ, ∀ d V E w : ℕ,
      1 + N*(1+V*Cs*(d+3)^ks +
        300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
        (1+E*Cm*(d+3)^km)) + cost Move N q (d+2) V E w ≤
      (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  let A := 2+Cs+600*(90*q+1)^3+Cm
  let H := 1+N*2403+N*(18*N+1)+(N+(1+Fintype.card Move)+1+90*q+3)*(4*N+1)
  let k := max 3 (max ks km)
  refine ⟨1+N*A+H,k,?_⟩
  intro d V E w
  let S := V+E+1
  let W := d+w+Nat.clog 2 (V+2*E+1)+3
  let B := W^k
  let U := S*B
  have hp : 0 < W := by dsimp [W]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hB : 0 < B := Nat.pow_pos hp
  have hu : 1 ≤ U := Nat.mul_pos hS hB
  have su : S ≤ U := Nat.le_mul_of_pos_right _ hB
  have bu : B ≤ U := Nat.le_mul_of_pos_left _ hS
  have wb : W ≤ B := Nat.le_self_pow (by dsimp [k]; omega) _
  have leB {a h : ℕ} (ha : a ≤ W) (hh : h ≤ k) : a^h ≤ B :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hp hh)
  have hd : d+3 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hv : V ≤ S := by dsimp [S]; omega
  have he : E ≤ S := by dsimp [S]; omega
  have he1 : E+1 ≤ S := by dsimp [S]; omega
  have hrect : V+2*E+1 ≤ 2*S := by dsimp [S]; omega
  have logV := Nat.clog_mono_right 2 (show V+2*E ≤ V+2*E+1 by omega)
  have logE := Nat.clog_mono_right 2 (show E+1 ≤ V+2*E+1 by omega)
  have cubic {z c : ℕ} (h : z ≤ c*W) : z^3 ≤ c^3*B :=
    (Nat.pow_le_pow_left h 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (leB le_rfl (le_max_left ..)))
  have large : Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1 ≤ (90*q+1)*W := by
    have hz : Nat.clog 2 (V+2*E)+w+1 ≤ W := by dsimp [W]; omega
    have hq := Nat.mul_le_mul_left (90*q) hd
    rw [Nat.add_mul,one_mul]
    omega
  have candidate : 1+V*Cs*(d+3)^ks +
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km) ≤ U*A := by
    have hs := leB hd ((le_max_left ks km).trans (le_max_right ..))
    have hm := leB hd ((le_max_right ks km).trans (le_max_right ..))
    calc
      _ ≤ U+S*Cs*B + 300*(2*S)*((90*q+1)^3*B) + (U+S*Cm*B) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) hs))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hrect) (cubic large)))
          (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hm))
      _ = _ := by dsimp [U,A]; ring
  have small : 2*Nat.clog 2 (E+1)+w+1 ≤ 2*W := by dsimp [W]; omega
  have sc : scoreCost E w ≤ U*2403 := by
    calc
      _ ≤ U*3 + 300*S*(2^3*B) := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ he1) (cubic small))
      _ = _ := by dsimp [U]; ring
  have word : sumBits (Fin E) w ≤ U := by
    apply (le_trans _ (wb.trans bu))
    simp only [sumBits,Fintype.card_fin,W]
    omega
  have pick : N*((15*sumBits (Fin E) w+3)*N+1) ≤ U*(N*(18*N+1)) := by
    calc
      _ ≤ N*((15*U+3*U)*N+U) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ word) (Nat.le_mul_of_pos_right _ hu))) hu)
      _ = _ := by ring
  have cardBound : N + Fintype.card (Pins Move q (d+2) V E w) ≤
      U*(N+(1+Fintype.card Move)+1+90*q+3) := by
    rw [pins_card]
    have sites : V*q*(90*(d+2+1)) ≤ U*(90*q) := by
      calc
        _ = V*(d+3)*(90*q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hv (hd.trans wb))
    have widths : E*(3*w) ≤ U*3 := by
      calc
        _ = E*w*3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb))
    calc
      _ ≤ N*U + (U*(1+Fintype.card Move)+U+U*(90*q)+U*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (he.trans su)) (he.trans su)) sites) widths)
      _ = _ := by ring
  have chosen : cost Move N q (d+2) V E w ≤ U*H := by
    calc
      _ ≤ U + N*(U*2403) + U*(N*(18*N+1)) + (U*(N+(1+Fintype.card Move)+1+90*q+3))*(4*N+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ sc)) pick)
          (Nat.mul_le_mul_right _ cardBound)
      _ = _ := by dsimp [H]; ring
  calc
    _ ≤ U+N*(U*A)+U*H := Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ candidate)) chosen
    _ = _ := by change S*B+N*(S*B*A)+S*B*H = S*(1+N*A+H)*B; ring

end PackedHistoryCircuit.TerminalArgmin

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWidthBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedResourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRectangles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- The entire realized rectangular epoch traversal, including its actual guess bank,
fits below exponent 0.92. The only size assumptions refer to individual public frames
and fields on the actual rectangles. The factor for reserved seeds and bands follows
from the concrete allocation recurrence. -/
theorem eventually_rectangular_history_92 {α τ : ℝ} (extra bins C exp Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ<α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α)
    (growth : τ*Real.logb 2 (Shortening.PublicCapacity.epochFactor paid k b extra bins) ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape),
        (∀ t j, seeds t j ≤ V*bins) → (init.volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        RectangleWork paid extra V (logWidth r n) C exp seeds init f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let g := Shortening.PublicCapacity.epochFactor paid k b extra bins
  have hg : 1≤g := epochFactor_pos paid hk b extra bins
  obtain ⟨ω,hω,work⟩ := eventually_nested_history_92 b exp Q hα hτ hτ' hk hteams
    (by exact_mod_cast hg : 1≤(g:ℝ)) growth
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work (C*A) (by positivity), eventually_ge_atTop 1] with n hwork hn
  intro r hr hr' T V seeds init hseeds hinit σ _ O W G _ _ _ f inner pre post measured
  let L := logWidth r n
  let vol := g^T * init.volume V
  let M := C*vol*L^exp
  have hboundary (t : ℕ) (ht : t≤T) : (epochRows paid k b extra seeds init t).volume V ≤ vol :=
    (epochRows_le paid hk b extra V bins seeds hseeds init t).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht))
  have hrow {s : Shape} (cap : s.volume V ≤ vol) : rowWork C V L exp s ≤ M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  have hw : (1:ℝ) ≤ width n α := by
    have hα0 : 0≤α := by linarith
    have hnat : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) hα0)
    exact_mod_cast hnat
  have cap : (M:ℝ) ≤ C*A*(r*(n:ℝ)^(9/10:ℝ))*((g:ℝ)^T*width n α)*(logWidth r n:ℝ)^exp := by
    dsimp [M,vol,L]
    push_cast
    calc
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(logWidth r n:ℝ)^exp := by gcongr
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(width n α:ℝ)*(logWidth r n:ℝ)^exp := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
      _ = _ := by ring
  apply hwork r hr hr' M cap σ O W G f inner pre post
  · exact measured.leaf.trans (hrow (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<g))))
  · intro t ht
    exact ⟨(measured.start t ht).trans (hrow (hboundary t ht.le)),
      (measured.finish t ht).trans (hrow (hboundary (t+1) ht))⟩
  · intro t ht j hj
    exact (measured.round t ht j hj).1.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))
  · intro t ht j hj
    exact (measured.round t ht j hj).2.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecordTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

/-- Reindexing the input level and the underlying pack transports a site-cap hypothesis
through the exact heterogeneous equality of the original integral route records. -/
theorem RecordData.transfer_site_cap {D d₁ d₂ : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {K : Type*} {bits : P → ℕ} {L : ℝ} {p y : Pack D P bits K} {r₁ : SiteRoutes p I d₁ L}
    {r₂ : SiteRoutes y I d₂ L} (hd : d₁ = d₂) (hp : p = y) (hr : HEq r₁ r₂)
    (data : RecordData y.layout) (ex : Bool) (M : ℕ)
    (hm : ∀ t, localRecords y.layout ex data.prior data.payload (fun v => reduceMove d₂ (r₂.origin v) = t) ≤ M) :
    let stored := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) hp.symm) data
    ∀ t, localRecords p.layout ex stored.prior stored.payload (fun v => reduceMove d₁ (r₁.origin v) = t) ≤ M := by
  subst d₂; subst y
  obtain rfl := eq_of_heq hr
  exact hm

namespace InitialSites

variable {D d : ℕ} {P I : Type} [Fintype I] {R : Type*} [CommSemiring R] {bits : P → ℕ}
  {p : PlacedPack D P bits R I d} {L δ : ℝ} {hδ : 0 < δ}

/-- Every retained input record remains controlled after the actual site subdivision. -/
theorem installedData_within [Fintype P] (s : InitialSites p L hδ) (data : RecordData s.pack.layout) (ex : Bool)
    (M : ℕ) (hM : ∀ t, localRecords s.pack.layout ex data.prior data.payload
      (fun v => reduceMove d (s.routes.origin v) = t) ≤ M) :
    RecordsWithin p (s.installedData data) ex
      ((1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)) := by
  rcases s with ⟨input,r,rfl⟩
  exact (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex M hM

end InitialSites

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

omit [NeZero D] [Field K] in
/-- The same physical output, flattened to ordinary row-major free ports, satisfies the
per-tile bound after the final motion. This estimate works for every public or expanded
record field carried by the terminal tree. -/
theorem flat_output_record_bound {l d : ℕ} {L A Cout : ℝ} {H T : ℕ}
    (p : PlacedPack D (Port k P b) (width bits k b) K I l)
    (out : SiteOutput p d L A Cout H) (data : RecordData p.pack.layout) (ex : Bool)
    (hT : 0 < T) (cap : RecordsWithin p data ex T) :
    ∀ t, 1+localRecords (flattenPack b p.pack).layout ex data.prior data.payload
      (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ (1+H)*T := by
  intro t
  have hflat := SiteRoutes.flatten_records p.pack ex data.prior data.payload
    (fun v => reduceMove d (out.routes.origin v) = t)
  have hb := out.records_le ex data.prior data.payload T (fun u => (Nat.le_add_left _ _).trans (cap u)) t
  calc
    _ = 1+localRecords p.pack.layout ex data.prior data.payload
        (fun v => reduceMove d (out.routes.origin v) = t) := by
      convert! congrArg (1+·) hflat using 1
    _ ≤ (1+H)*T := (Nat.add_le_add (show 1 ≤ T from hT) hb).trans_eq (by ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundTrackedRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectorWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints PublicCapacity Crossing
open scoped Classical

variable {D q d lev V E w a : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
  {enum : Fin q ≃ Cube D} {hl : lev+1=d+2+2*a}
  {g : Cube D → Cover.Frame.SL} {hg : ∀ i, Cover.Frame.Clears (g i) a}
  {p : PlacedPack D P bits R (Cube D) lev} {dir : Normalized.Directory p V E} {L : ℝ}
  {y : RouteRows.Pins (allowedMoves (Cube D) L) q (d+2) V E w → Bool}

/-- Rounding a coincident pair never separates its addresses. Consequently
the old charge field gives the same test as the positive-length mask. -/
private theorem charge_iff (e : p.pack.layout.Edge) :
    (p.charged e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) ↔
    (p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) := by
  rw [p.active_iff]
  constructor
  · rintro ⟨hc,hn⟩; exact ⟨⟨hc,fun h => hn (congrArg (addressAfter hl hg) h)⟩,hn⟩
  · exact fun h => ⟨h.1.1,h.2⟩

/-- Exact physical integer width represented by the word-sum of this candidate. -/
theorem CandidateRows.score (h : CandidateRows enum hl hg dir L y) :
    (∑ i, if y (.inr (.inl i)) then ParseBatchSort.value (fun j => y (.inr (.inr (.inr (i,.inl j))))) else 0) =
      terminalScore p.pack (fun v => productMotion (d+2) (Equiv.refl _) hg (levelCast hl (p.site v))) p.active := by
  unfold terminalScore
  symm
  apply Fintype.sum_of_injective dir.cables dir.cables.injective
  · intro i hi
    simp [h.hole i hi]
  · intro e
    rw [h.active,h.names.widths]
    change (if p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e)) then p.pack.layout.width e else 0) =
      if p.charged e && decide _ then storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) else 0
    have hw := Packing.Names.width_slot p.pack.layout dir.cables dir.dummy e
    change storedWidth p.pack.layout dir.cables dir.dummy (dir.cables e) = p.pack.layout.width e at hw
    rw [hw]
    simp only [Bool.and_eq_true,decide_eq_true_eq,charge_iff (hl := hl) (hg := hg)]

set_option maxHeartbeats 1200000 in
/-- The returned data form the next subdivision's public route-row input. -/
theorem CandidateRows.ready (h : CandidateRows enum hl hg dir L y) (r : SiteRoutes p.pack (Cube D) (d+1) L)
    (hs : ∀ v, reduceMove (d+1) (r.origin v) = addressAfter hl hg (p.site v))
    (ha : ∀ e, r.active e ↔ p.active e ∧ addressAfter hl hg (p.site (p.pack.layout.src e)) ≠
      addressAfter hl hg (p.site (p.pack.layout.dst e))) (hm : r.FirstAligned) :
    RouteRows.Ready enum p.pack r (boundaryRows dir) dir.dummy y := by
  refine ⟨h.names,?_,h.present,?_,h.hole,?_⟩
  · intro v j
    change y (.inr (.inr (.inl (dir.sites v,j)))) = _
    rw [h.origins v j,← hs]
    rfl
  · intro e
    change y (.inr (.inl (dir.cables e))) = _
    rw [h.active]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact (charge_iff e).trans (ha e).symm
  · intro e he t
    apply Bool.eq_iff_iff.mpr
    let src := addressAfter hl hg (p.site (p.pack.layout.src e))
    let dst := addressAfter hl hg (p.site (p.pack.layout.dst e))
    have hx := h.moves e t
    change y (.inl (dir.cables e,.inr t)) = true ↔ dst = src * reduceMove (d+1) t.val ∧ _ at hx
    change y (.inl (dir.cables e,.inr t)) = true ↔ decide _ = true
    rw [hx,decide_eq_true_eq]
    let τ := r.step e he
    let ord := Fintype.equivFin ↥(allowedMoves (Cube D) L)
    have hit : dst = src * reduceMove (d+1) τ.val := by
      change addressAfter hl hg (p.site (p.pack.layout.dst e)) =
        addressAfter hl hg (p.site (p.pack.layout.src e)) * _
      rw [← hs,← hs]; exact r.aligned e he
    have min (j : Fin (Fintype.card ↥(allowedMoves (Cube D) L))) (hj : j ∈ SiteRoutes.alignedIndices L (d+1) src dst) :
        ord τ ≤ j := hm e he j (by rw [hs,hs]; exact hj)
    have mem (v : ↥(allowedMoves (Cube D) L)) (hv : dst = src*reduceMove (d+1) v.val) :
        ord v ∈ SiteRoutes.alignedIndices L (d+1) src dst := by
      simpa only [SiteRoutes.alignedIndices,Finset.mem_filter,Finset.mem_univ,true_and,ord,Equiv.symm_apply_apply] using hv
    constructor
    · rintro ⟨ht,hmin⟩
      exact ord.injective (le_antisymm (hmin (ord τ) (mem τ hit)) (min (ord t) (mem t ht)))
    · rintro rfl; exact ⟨hit,min⟩

end PackedHistoryCircuit.Terminal

namespace PackedHistoryCircuit.RouteRows

open Cover Cover.AddressCircuit Shortening Shortening.Adaptive Shortening.PublicCapacity
open scoped Classical

/-- Relabelling the external ports at an epoch boundary keeps the exact stored
site and cable rows. Each flattened port is still attached to its original site. -/
theorem Ready.flatten {I P : Type} [Fintype I] {K : Type*} {q d D k b w : ℕ} {L : ℝ}
    {enum : Fin q ≃ I} {bits : P → ℕ} {p : Pack D (Port k P b) (width bits k b) K}
    {r : SiteRoutes p I d L} {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site}
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (h : Ready enum p r rows dummy x) :
    Ready enum (flattenPack b p) r.flatten rows.flatten dummy x :=
  ⟨⟨h.names.addresses,h.names.widths⟩,h.origins,h.present,h.active,h.hole,h.move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q a m : ℕ} (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
  (L : ℝ) {u : Fin m → Cover.Frame.SL} (hu : ∀ i, Cover.Frame.Clears (u i) a)

include hu in
private theorem uniformSiteFrames :
    ∃ C k : ℕ, ∀ d (σ : Cube D → Fin m), ∃ f, MovesSite (a := a) enum S (g := u ∘ σ) (d+2) f ∧
      f.size ≤ C*(d+3)^k := by
  choose M b h using fun σ : Cube D → Fin m => site_frames enum S (fun i => hu (σ i))
  refine ⟨Finset.univ.sup M,Finset.univ.sup b,?_⟩
  intro d σ
  obtain ⟨f,hf,hs⟩ := h σ d
  exact ⟨f,hf,hs.trans (Nat.mul_le_mul (Finset.le_sup (Finset.mem_univ σ))
    (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ σ))))⟩

set_option maxHeartbeats 1800000 in
/-- The terminal pass chooses and executes a common minimizing physical motion
using only the prior public descriptor rows. It also returns a readable one-hot
choice for the geometric history, uniformly over all packs and fields. -/
theorem selected_frames (hn : Nonempty (Cube D → Fin m)) :
    ∃ Cs ks Cm km : ℕ, ∀ {Data : Type} [Fintype Data] (d lev : ℕ) (hl : lev+1=d+2+2*a)
      (field : FieldBit (↥S) (Cube D) (lev+1) → Data) (V E w : ℕ), V ≤ 2^w →
      ∃ f : Frame (Input Data V E w) (Selected D m ↥(allowedMoves (Cube D) L) q (d+2) V E w),
        f.size ≤ selectionCost ↥(allowedMoves (Cube D) L) (Fintype.card (Cube D → Fin m)) q Cs ks Cm km d V E w ∧
        ∀ {P : Type} {R : Type*} {bits : P → ℕ} {p : PlacedPack D P bits R (Cube D) lev}
          (dir : Normalized.Directory p V E) (x : Input Data V E w → Bool), dir.Reads S field x →
        let moved (σ : Cube D → Fin m) (v : p.pack.layout.Site) :=
          productMotion (d+2) (Equiv.refl _) (fun i => hu (σ i)) (levelCast hl (p.site v))
        ∃ σ, (∀ τ, terminalScore p.pack (moved σ) p.active ≤ terminalScore p.pack (moved τ) p.active) ∧
          (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
          CandidateRows enum hl (fun i => hu (σ i)) dir L (f.eval x ∘ Sum.inr) := by
  let Choice := Cube D → Fin m
  let n := Fintype.card Choice
  let order := Fintype.equivFin Choice
  let Move := ↥(allowedMoves (Cube D) L)
  obtain ⟨Cs,ks,hsite⟩ := uniformSiteFrames enum S hu
  obtain ⟨Cm,km,hmove⟩ := move_frames enum L
  refine ⟨Cs,ks,Cm,km,?_⟩
  intro Data _ d lev hl field V E w fit
  let Y := RouteRows.Pins Move q (d+2) V E w
  choose site hsem hsize using fun i : Fin n => hsite d (order.symm i)
  obtain ⟨move,hm,hms⟩ := hmove (d+1)
  choose lane hs hrow using fun i : Fin n =>
    candidate_frames (E := E) enum S hl field (fun k => hu (order.symm i k)) L fit (site i) (hsem i) move hm
  obtain ⟨bank,hbank,he⟩ := exists_parallelFrames (out := fun _ : Fin n => Y) lane
  let table := bank.select (fun j : Fin n × Y => ⟨j.1,j.2⟩)
  obtain ⟨pick,hpick,hbest⟩ := TerminalArgmin.exists_frame Move n q (d+2) V E w
  let f := (pick.subst table).select (Sum.map order id)
  refine ⟨f,?_,?_⟩
  · let M := 1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km)
    have hc : Fintype.card (ProductSlots q (d+2)) = 90*q*(d+3) := by
      simp [ProductSlots,StackFrame.Slots,Cover.AddressCircuit.width]
      ring
    have hLane (i : Fin n) : (lane i).size ≤ M := by
      apply (hs i).trans
      rw [hc]
      have h₁ := Nat.mul_le_mul_left V (hsize i)
      have h₂ := Nat.mul_le_mul_left E hms
      dsimp only [M]
      rw [Nat.mul_assoc V,Nat.mul_assoc E]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left h₁ 1) _) (Nat.add_le_add_left h₂ 1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLane i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    change (pick.subst table).size ≤ _
    rw [Frame.subst_size,show table.size=bank.size from rfl]
    exact Nat.add_le_add (hbank.trans (Nat.add_le_add_left hsum 1)) hpick
  · intro P R bits p dir x hx moved
    let b := table.eval x
    have hr (i : Fin n) : (fun j => b (i,j)) = (lane i).eval x := by
      funext j; exact (Frame.select_eval _ _ _ _).trans (he _ _ _)
    have hz (i : Fin n) : CandidateRows enum hl (fun j => hu (order.symm i j)) dir L (fun j => b (i,j)) :=
      (hr i).symm ▸ hrow i dir x hx
    have hscore (i : Fin n) : TerminalArgmin.score (fun j => b (i,j)) =
        terminalScore p.pack (moved (order.symm i)) p.active := (hz i).score
    have hN : 0 < n := Fintype.card_pos_iff.mpr hn
    obtain ⟨i,hi,hmin⟩ := TerminalArgmin.exists_minimum hN b
    obtain ⟨hflag,hemit⟩ := hbest b
    have row : f.eval x ∘ Sum.inr = fun j => b (i,j) := by
      funext j
      change f.eval x (.inr j) = _
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inr,Frame.subst_eval]
      exact hemit i hi j
    refine ⟨order.symm i,?_,?_,row.symm ▸ hz i⟩
    · intro τ
      have h := hmin (order τ)
      simpa only [hscore,Equiv.symm_apply_apply] using h
    · intro τ
      apply Bool.eq_iff_iff.mpr
      rw [show f = (pick.subst table).select (Sum.map order id) from rfl,Frame.select_eval,Sum.map_inl,Frame.subst_eval]
      change pick.eval b (.inl (order τ)) = true ↔ _
      rw [hflag,hi]
      simp [Equiv.eq_symm_apply,eq_comm]

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Epoch Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] BorderVNP.Epoch.Round.portFintype

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) (enum : Fin q ≃ Cube D)

/-- A single nearly linear gate bound covers all terminal packs in all epochs
of the fixed schedule, including the full occupied and move rows. -/
theorem terminal_frames : ∃ G k : ℕ, ∀ {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data), V ≤ 2^w →
    ∃ f, S.TerminalFrame enum d V E w field f ∧ f.size ≤ (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  obtain ⟨Cs,ks,Cm,km,h⟩ := selected_frames enum (S.source.catalog S.rounds) S.budget S.clears S.hasMotion
  obtain ⟨G,k,hbound⟩ := TerminalArgmin.whole_cost_le ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D → Fin S.motions)) q Cs ks Cm km
  refine ⟨G,k,?_⟩
  intro Data _ d V E w field fit
  obtain ⟨f,hf,hr⟩ := h d (S.level d S.rounds) (S.finish_level d) field V E w fit
  exact ⟨f,fun dir x hx => hr dir x hx,hf.trans (hbound d V E w)⟩

variable {S enum} {d V E w : ℕ} {Data : Type} [Fintype Data]
  {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
  {f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
  {P : Type} [Fintype P] {bits : P → ℕ} {M : SiteMachine S d P bits}

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRectangleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- At a physical cover of depth z the true level and the sort addresses fit the
same logarithmic bound at both ends of each epoch. The fixed offset accounts
for a bounded number of extra congruence levels in a relative motion table. -/
theorem boundary_width (I : Type*) [Fintype I] [Nonempty I] {r n z d w : ℕ}
    (s : Shape) (extra factor : ℕ) (hr : 1≤r) (hn : 1≤n)
    (hvol : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (hd : d ≤ z+extra)
    (hw : w ≤ factor*logWidth r n) :
    d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+extra+7)*logWidth r n := by
  let L := logWidth r n
  have hl : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  change s.sites+s.edges+Fintype.card (I → Deck z)+1 ≤ r*n at hvol
  have hsort : Nat.clog 2 (s.sites+2*s.edges+1) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have htile : Nat.clog 2 (Fintype.card (I → Deck z)) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have hz := depth_le_clog_tiles I z
  have he := Nat.le_mul_of_pos_right extra hl
  change w ≤ factor*L at hw
  change _ ≤ (factor+extra+7)*L
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The true maximal rectangle volume (including the final rounded boundary)
lies within the processor address range uniformly in r. -/
theorem eventually_rectangle_range {α τ : ℝ} {g : ℕ} (hα : α<1/1000) (hτ : 0≤τ)
    (hg : 1≤g) (hsmall : τ*Real.logb 2 g ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r initial : ℕ), (initial:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      g^(epochs τ n)*initial ≤ r*n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A]
    with n hn hA
  intro r initial hi
  change A ≤ (n:ℝ)^(1/20:ℝ) at hA
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := epoch_growth_le (by exact_mod_cast hg : 1≤(g:ℝ)) hn hτ hsmall
  have hpow := h.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10≤1/20 by linarith))
  have hc : ((g:ℝ)^epochs τ n)*(initial:ℝ) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (n:ℝ)^(1/20:ℝ)*(A*(r*(n:ℝ)^(9/10:ℝ))) := mul_le_mul hpow hi (by positivity) (by positivity)
      _ ≤ (n:ℝ)^(1/20:ℝ)*((n:ℝ)^(1/20:ℝ)*(r*(n:ℝ)^(9/10:ℝ))) := by gcongr
      _ = r*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'),← Real.rpow_add (zero_lt_one.trans_le hn')]
        norm_num
  exact_mod_cast hc

/-- The original repeated-width grid uses one physical site per cover tile.
The number of children appears in the tree; widening the repeated bottom
channels does not allocate extra grid sites or extra grid cables. -/
theorem eventually_grid_volume (I : Type*) [Fintype I] [Nonempty I] (dirs : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let V := Fintype.card (I → Deck (CoverScale.initialDepth I r n+1))
      ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*(r*(n:ℝ)^(9/10:ℝ)) := by
  have large := ((tendsto_rpow_atTop (show 0<(9/10:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites I 1 : ℝ)
  filter_upwards [large] with n hbase
  intro r hr V
  change (CoverScale.sites I 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at hbase
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have scale := (CoverScale.initial_sites I (r := r) (n := n)
    (hbase.trans (le_mul_of_one_le_left (by positivity) hr'))).2
  have hV : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by simpa [CoverScale.sites,V,Fintype.card_fun] using scale
  have hn : 1 ≤ V := Fintype.card_pos
  have hshape : ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*V := by exact_mod_cast grid_volume hn dirs
  exact hshape.trans (mul_le_mul_of_nonneg_left hV (by positivity))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionSiteInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

theorem originFrame_size (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    (originFrame (I := I) (q := q) (d := d) (w := w) site).size ≤
      Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) := by
  apply (Frame.step_size_le _ _ 1 ?_).trans (by simp)
  intro i
  rcases site with v | ⟨e,j⟩ <;> cases i with
  | inr i => rfl
  | inl t =>
    cases t with
    | none => rfl
    | some z =>
      cases z with
      | mk m i =>
        simp only [originBit,Sum.elim_inl]
        first | rfl | split <;> rfl

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

/-- Every retained site reads its own original integral tile, even if its name has holes before it. -/
theorem originFrame_old (v : p.layout.Site) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    (originFrame (h := h) (.inl (row.site v))).eval z = Sum.elim (fun t => @decide (t=none) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))) := by
  intro z
  funext j
  cases j with
  | inl j => simp [originFrame,originBit,Expr.eval]
  | inr j => simpa [originFrame,originBit,Expr.eval,z,endpoints] using ready.origins v j

/-- An inserted equality site reads the precise preceding hop and the common source origin
of that physical wire. No representative or deck rank is searched for. -/
theorem originFrame_inner {e : p.layout.Edge} (he : r.active e) (j : Fin ⌈L/h⌉₊) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    let t : Hop I L h := (r.step e he,⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (originFrame (.inr (row.edge e,j))).eval z = Sum.elim (fun u => @decide (u=some t) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin (p.layout.src e) (enum i) : Deck (d+1)))) := by
  intro z t
  funext u
  cases u with
  | inr bit =>
    simpa [originFrame,originBit,Expr.eval,z] using endpoints_origin enum p r row dummy ready fit e true bit
  | inl v =>
    cases v with
    | none => simp [originFrame,originBit,Expr.eval]
    | some v =>
      rcases v with ⟨m,i⟩
      by_cases hi : i.val=j.val
      · have hj : i=t.2 := Fin.ext hi
        simpa [originFrame,originBit,Expr.eval,hi,z,endpoints,t,hj] using ready.move e he m
      · have hj : i≠t.2 := fun eq => hi (congrArg Fin.val eq)
        simp [originFrame,originBit,Expr.eval,hi,t,Prod.ext_iff,hj]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.Catalog
open Crossing Cover Cover.AddressCircuit Epoch StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type} [Fintype I] {q : ℕ} (enum : Fin q ≃ I) {L h : ℝ}

set_option maxHeartbeats 1200000 in
/-- The entire next geometric site table comes from one shared lookup of the
source origins, followed by the finite move-template translation per reserved site.
Both the tile and the relative type are the canonical descriptors of the exact
placed pack used by the analytic shortening argument. -/
theorem subdivision_sites (hh : 0 < h) :
    let S := SiteRoutes.startingSites I L h
    let extra := ⌈L/h⌉₊
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ) (fit : s.sites ≤ 2^w),
      ∃ f : Frame (Pins (allowedMoves I L) q (d+1) s.sites s.edges w)
        (Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S)),
        f.size ≤ (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).size + 1 +
          (s.subdivide extra).sites*C*(d+2)^e ∧
        ∀ {D : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p I d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy x → ∀ v,
            (fun j => f.eval x ((row.siteRoutes r h).site v,j)) =
              quotientRow enum S d rfl ((r.initialPlacedPack hh).site v) := by
  intro S extra
  obtain ⟨U,u,points⟩ := translatedPoint_frames (M := Option (Hop I L h)) enum S
  let B : TimeBound := .const (Fintype.card (Option (Hop I L h))) + .const (90*q)*TimeBound.variable +
    .const U*TimeBound.variable^u
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d s w fit
  let key := siteIndex s.sites s.edges extra
  obtain ⟨geo,hg,ev⟩ := points d template
  let geom (i : Fin (s.subdivide extra).sites) :=
    geo.subst (originFrame (w := w) (key.symm i))
  let endFrame := endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit
  obtain ⟨all,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin (s.subdivide extra).sites => ProductSlots q (d+1) ⊕ ↥S) geom
  let f := (all.select fun ij : Fin (s.subdivide extra).sites × (ProductSlots q (d+1) ⊕ ↥S) => ⟨ij.1,ij.2⟩).subst endFrame
  refine ⟨f,?_,?_⟩
  · have hrow (i : Fin (s.subdivide extra).sites) : (geom i).size ≤ C*(d+2)^e := by
      have hw := originFrame_size (I := I) (q := q) (d := d) (w := w) (key.symm i)
      have hcard : Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) =
          Fintype.card (Option (Hop I L h)) + 90*q*(d+2) := by
        rw [Fintype.card_sum]; simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring
      rw [hcard] at hw
      have h := hb (d+2) (by omega)
      simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,TimeBound.eval_const] at h
      simpa only [geom,Frame.subst_size] using (Nat.add_le_add hw hg).trans h
    have htotal := hs.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hrow i)) 1)
    simp only [f,Frame.subst_size,Frame.select_size]
    simpa [endFrame,Nat.mul_assoc,Nat.add_assoc] using Nat.add_le_add_left htotal endFrame.size
  · intro D P K _ bits p r row dummy x ready v
    have cell (i : Fin (s.subdivide extra).sites) (j : ProductSlots q (d+1) ⊕ ↥S) :
        f.eval x (i,j) = geo.eval ((originFrame (key.symm i)).eval (endFrame.eval x)) j := by
      simp only [f,Frame.subst_eval,Frame.select_eval,he,geom]
    rcases v with v | ⟨edge,j⟩
    · have hi : key.symm ((row.siteRoutes r h).site (.inl v)) = .inl (row.site v) := by
        have hk : (row.siteRoutes r h).site (.inl v) = key (.inl (row.site v)) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      funext z
      rw [cell,hi,originFrame_old enum p r row dummy ready fit v]
      exact congrFun (ev none (r.origin v)) z
    · have ha : r.active edge := by
        by_contra hn
        have bound := j.isLt
        simp [SiteRoutes.routes,hn] at bound
      let j' : Fin extra := j.castLE (Rows.route_interior_le r h edge)
      have hi : key.symm ((row.siteRoutes r h).site (.inr ⟨edge,j⟩)) = .inr (row.edge edge,j') := by
        have hk : (row.siteRoutes r h).site (.inr ⟨edge,j⟩) = key (.inr (row.edge edge,j')) := Fin.ext rfl
        exact (congrArg key.symm hk).trans (key.symm_apply_apply _)
      let t : Hop I L h := (r.step edge ha,⟨j.val,r.hop_index ha j.castSucc⟩)
      funext z
      rw [cell,hi,originFrame_inner enum p r row dummy ready fit ha j']
      exact (congrFun (ev (some t) (r.origin (p.layout.src edge))) z).trans
        (congrArg (fun y => quotientRow enum S d rfl y z) (r.physical_equality ha j).symm)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

/-- Every true hop has its prescribed stripe number even when the old row is frozen. -/
theorem live_edgeIndex (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    (row.siteRoutes r h).edge ⟨e,j⟩ =
      edgeIndex s.edges ⌈L/h⌉₊ (row.edge e,j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h e))) := Fin.ext rfl

omit [CommSemiring K] in
include ready in
theorem original_pointer (e : p.layout.Edge) (side : Bool) :
    (Pointer.old side).value x (row.edge e) = (row.site (if side then p.layout.src e else p.layout.dst e)).val := by
  cases side
  · exact (ready.names.addresses (row.edge e) false).trans
      (congrArg (fun v => (row.site v).val) (dst_slot p.layout row.edge dummy e))
  · exact (ready.names.addresses (row.edge e) true).trans
      (congrArg (fun v => (row.site v).val) (src_slot p.layout row.edge dummy e))

include ready in
/-- The static equality-site offsets and dynamic original endpoints reproduce the
source and destination of the actual equality-subdivided network. -/
theorem physical_pointer (fit : (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w) (e : p.layout.Edge)
    (j : Fin ((r.routes h).interior e+1)) (side : Bool) :
    (pointer s.sites ⌈L/h⌉₊ (row.edge e).val j.val (r.active e) side).value x (row.edge e) =
      ((row.siteRoutes r h).site (if side then (r.subdivided h).layout.src ⟨e,j⟩ else (r.subdivided h).layout.dst ⟨e,j⟩)).val := by
  let extra := ⌈L/h⌉₊
  have interior (he : r.active e) : (r.routes h).interior e = extra := by simp [SiteRoutes.routes,he,extra]
  let site := (row.siteRoutes r h).site
  have old (side : Bool) : (Pointer.old side).value x (row.edge e) =
      (site (.inl (if side then p.layout.src e else p.layout.dst e))).val :=
    original_pointer enum p r row dummy ready e side
  have eqsite (i : Fin ((r.routes h).interior e)) :
      (Pointer.equality (s.sites+extra*(row.edge e).val+i.val)).value x (row.edge e) = (site (.inr ⟨e,i⟩)).val := by
    have hv : (site (.inr ⟨e,i⟩)).val = s.sites+extra*(row.edge e).val+i.val := by
      change s.sites+(i.val+extra*(row.edge e).val) = _
      omega
    change _ % 2^w = _
    rw [← hv]
    exact Nat.mod_eq_of_lt ((site (.inr ⟨e,i⟩)).isLt.trans_le fit)
  have srcFirst : (r.subdivided h).layout.src ⟨e,0⟩ = Sum.inl (p.layout.src e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have dstLast : (r.subdivided h).layout.dst ⟨e,Fin.last ((r.routes h).interior e)⟩ = Sum.inl (p.layout.dst e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have srcInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  have dstInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  by_cases he : r.active e
  · cases side with
    | true =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Fin.val_zero]
        exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
      · simp only [pointer,he,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (srcInner i).symm)
    | false =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,interior he,extra]
        exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)
      · have hi : i.val ≠ ⌈L/h⌉₊ := ne_of_lt (i.isLt.trans_eq (interior he))
        simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (dstInner i).symm)
  · have hz : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,he]
    have hj : j.val=0 := by have := j.isLt; omega
    cases side with
    | true =>
      rw [show j = 0 from Fin.ext hj]
      simp only [pointer,he,Fin.val_zero,ite_true]
      exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
    | false =>
      rw [show j = Fin.last _ from Fin.ext (hj.trans hz.symm)]
      simp only [pointer,he,Fin.val_last,hz,ite_true]
      exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)

include ready in
/-- Every real wire survives with its full width, independent of its new subdivision length. -/
theorem live_width (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    value (fun b => f.eval x ((row.siteRoutes r h).edge ⟨e,j⟩,.inr (.inl b))) = p.layout.width e := by
  intro f
  rw [live_edgeIndex,cableFrame_width,ready.active]
  have hd : j.val=0 ∨ r.active e=true := by
    by_cases he : r.active e
    · exact Or.inr he
    · have hj := j.isLt
      simp [SiteRoutes.routes,he] at hj
      exact Or.inl (congrArg Fin.val hj)
  simp only [Fin.val_castLE,ite_eq_left hd]
  exact (ready.names.widths (row.edge e)).trans (width_slot p.layout row.edge dummy e)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionHoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

include ready in
/-- A stripe slot is occupied exactly when the original wire exists and the slot
is its first hop or it carries an active site motion. -/
theorem stripe_range (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge ↔
      i ∈ Set.range row.edge ∧ (j.val=0 ∨ x (.inr (.inl i))=true) := by
  constructor
  · rintro ⟨⟨e,t⟩,ht⟩
    have he := (edgeIndex s.edges ⌈L/h⌉₊).injective ((live_edgeIndex p r row e t).symm.trans ht)
    obtain rfl : row.edge e = i := congrArg Prod.fst he
    refine ⟨⟨e,rfl⟩,?_⟩
    rw [ready.active e]
    by_cases ha : r.active e
    · exact Or.inr ha
    · have hv : t.val = j.val := congrArg (fun z => z.2.val) he
      have hi : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,ha]
      have hlt := t.isLt
      exact Or.inl (by omega)
  · rintro ⟨⟨e,rfl⟩,hj⟩
    rw [ready.active e] at hj
    have fits : j.val < (r.routes h).interior e+1 := by
      rcases hj with hz | ha
      · omega
      · simpa [SiteRoutes.routes,ha] using j.isLt
    let t : Fin ((r.routes h).interior e+1) := ⟨j.val,fits⟩
    exact ⟨⟨e,t⟩,(live_edgeIndex p r row e t).trans (congrArg (edgeIndex _ _) (Prod.ext rfl (Fin.ext rfl)))⟩

private theorem dummy_site (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))))).val =
      (storedSite p.layout row.site row.edge dummy i true).val := by
  have hi : publicName _ (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))) = edgeIndex _ _ (i,j) :=
    (publicName _).apply_symm_apply _
  simp only [stripeDummy,hi,Equiv.symm_apply_apply]
  rfl

include ready in
/-- On unused slots both endpoint pointers name the specified dummy site,
and the width and the charge are zero. -/
theorem empty_stripe (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1))
    (vacant : edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∉ Set.range (row.siteRoutes r h).edge) :
    let key := edgeIndex s.edges ⌈L/h⌉₊ (i,j)
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    (∀ side, value (fun b => f.eval x (key,.inr (.inr (side,b)))) =
      ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot key))).val) ∧
    value (fun b => f.eval x (key,.inr (.inl b))) = 0 ∧ f.eval x (key,.inl false) = false := by
  intro key f
  have miss := mt (stripe_range enum p r row dummy ready i j).mpr vacant
  have inactive : x (.inr (.inl i)) = false := by
    by_cases hi : i ∈ Set.range row.edge
    · exact Bool.eq_false_iff.mpr (fun h => miss ⟨hi,Or.inr h⟩)
    · exact ready.hole _ hi
  have zeroMiss : j.val=0 → i ∉ Set.range row.edge := fun hz hi => miss ⟨hi,Or.inl hz⟩
  constructor
  · intro side
    rw [cableFrame_pointer,inactive,dummy_site]
    by_cases hz : j.val=0
    · have unused := unused_row p.layout row.edge dummy i (zeroMiss hz)
      simp only [pointer,Bool.false_eq_true,ite_false,hz,ite_true,Pointer.value]
      rw [ready.names.addresses i side]
      cases side with
      | true => rfl
      | false => exact congrArg (fun a => (row.site a).val) (unused.2.1.trans unused.1.symm)
    · simpa [pointer,hz,Pointer.value] using ready.names.addresses i true
  · constructor
    · rw [cableFrame_width,inactive]
      by_cases hz : j.val=0
      · simpa [hz] using (ready.names.widths i).trans (unused_row p.layout row.edge dummy i (zeroMiss hz)).2.2
      · simp [hz]
    · exact (cableFrame_charge x i j).trans inactive

include ready in
/-- The Boolean occupancy flag identifies the exact range of the subdivision row embedding. -/
theorem stripe_present (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    (cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊).eval x
        (edgeIndex s.edges ⌈L/h⌉₊ (i,j),.inl true) = true ↔
      edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge := by
  rw [cableFrame_present,stripe_range enum p r row dummy ready]
  by_cases hj : j.val=0
  · simpa [hj] using ready.present i
  · simp only [hj,ite_false,false_or]
    exact ⟨fun ha => ⟨by by_contra hn; simp [ready.hole i hn] at ha,ha⟩,And.right⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

set_option maxHeartbeats 1400000 in
/-- The first physical frame of a shortening epoch reconstructs the true equality
subdivision, including every live and padded endpoint, every cable width, the charge
mask, all finite relative chart labels and the modular coordinates of each site. -/
theorem subdivision_frame (hh : 0 < h) :
    ∃ C e : ℕ, ∀ (d : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w),
        f.size ≤ 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8 ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (x : Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w → Bool),
          Ready enum p r row dummy x →
          let init := r.initialPlacedPack hh
          let placed := row.siteRoutes r h
          SegmentReady (SiteRoutes.startingSites (Cube D) L h) init.pack.layout placed.site placed.edge (stripeDummy p r row dummy) init.site
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) init.charged (f.eval x ∘ Sum.inr) ∧
          ∀ i, f.eval x (.inl i) = true ↔ i ∈ Set.range placed.edge := by
  let S := SiteRoutes.startingSites (Cube D) L h
  let extra := ⌈L/h⌉₊
  obtain ⟨C,e,sites⟩ := subdivision_sites (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d s w fit
  let next := s.subdivide extra
  let B := SiteFields D q d L h
  let move := allowedMoves (Cube D) L
  have hf : s.sites ≤ 2^w := (Nat.le_add_right s.sites (extra*s.edges)).trans fit
  obtain ⟨sf,hs,ev⟩ := sites d s w hf
  let cf := cableFrame move q (d+1) s.sites s.edges w extra
  let f := (parallelFrame sf cf).select (arrange (Y := B))
  refine ⟨f,?_,?_⟩
  · have hj := endpoints_size q (d+1) s.sites s.edges w move hf
    have hc := cableFrame_size move q (d+1) s.sites s.edges w extra
    have sz : f.size = sf.size + cf.size := by simp [f]
    exact sz.le.trans (Nat.add_le_add (hs.trans (Nat.add_le_add_right (Nat.add_le_add_right hj 1) _)) hc)
  · intro P K _ bits p r row dummy x ready init placed
    have flag (i : Fin next.edges) (side : Bool) :
        f.eval x (if side then .inl i else .inr (.inl i)) = cf.eval x (i,.inl side) := by
      cases side <;> simp [f,arrange]
    have col (i : Fin next.edges) (b : Fin w ⊕ Bool × Fin w) :
        f.eval x (.inr (.inr (.inr (i,b)))) = cf.eval x (i,.inr b) := by simp [f,arrange]
    have addr (i : Fin next.edges) (side : Bool) :
        address ((f.eval x ∘ Sum.inr) ∘ Sum.inr) i side =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b)))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inr (side,b)))
    have wt (i : Fin next.edges) :
        ParseBatchSort.value (fun b => f.eval x (.inr (.inr (.inr (i,.inl b))))) =
          ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inl b))) :=
      congrArg ParseBatchSort.value (funext fun b => col i (.inl b))
    have site (i : Fin next.sites) (b : B) : f.eval x (.inr (.inr (.inl (i,b)))) = sf.eval x (i,b) := by
      simp [f,arrange]
    constructor
    · refine ⟨r.initial_site_catalog hh,?_,?_,?_,?_⟩
      · apply represents_of_rows
        · rintro ⟨a,j⟩
          let t := j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a))
          have hi : placed.edge ⟨a,j⟩ = edgeIndex s.edges extra (row.edge a,t) := live_edgeIndex p r row a j
          constructor
          · intro side
            apply (addr (placed.edge ⟨a,j⟩) side).trans
            have hcol := cableFrame_pointer x (row.edge a) t side
            rw [ready.active a] at hcol
            exact (congrArg (fun i => ParseBatchSort.value (fun b => cf.eval x (i,.inr (.inr (side,b))))) hi).trans
              (hcol.trans (physical_pointer enum p r row dummy ready fit a j side))
          · exact (wt (placed.edge ⟨a,j⟩)).trans (live_width enum p r row dummy ready a j)
        · intro i missing
          obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
          have hempty := empty_stripe enum p r row dummy ready u j missing
          exact ⟨fun side => (addr _ side).trans (hempty.1 side),(wt _).trans hempty.2.1⟩
      · intro v j
        apply (site (placed.site v) (segmentField enum S rfl j)).trans
        exact (congrFun (ev p r row dummy x ready v) _).trans
          (congrFun (quotientRow_siteBits enum S rfl (init.site v) (r.initial_site_catalog hh v)) j)
      · rintro ⟨a,j⟩
        have hg := cableFrame_charge x (row.edge a) (j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h a)))
        exact (flag (placed.edge ⟨a,j⟩) false).trans
          ((congrArg (fun z => cf.eval x (z,.inl false)) (live_edgeIndex p r row a j)).trans (hg.trans (ready.active a)))
      · intro i missing
        obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
        exact (flag _ false).trans (empty_stripe enum p r row dummy ready u j missing).2.2
    · intro i
      obtain ⟨⟨u,j⟩,rfl⟩ := (edgeIndex s.edges extra).surjective i
      exact (Iff.of_eq (congrArg (· = true) (flag (edgeIndex s.edges extra (u,j)) true))).trans
        (stripe_present enum p r row dummy ready u j)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewResourceScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ TeamScales.width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ TeamScales.width n (1/100) ∧ 7*oldExpanded ≤ TeamScales.width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (TeamScales.width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedStages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

/-- Quantitative and geometric consequences of the very receipt returned by
the node. Eliminating the scheduled depth equality preserves the input rows,
the particular stage and all of its successor histograms. -/
theorem receiptAt_spec (src : SourceTemplate e h H ν S) {he : old = d+2*src.word}
    {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) :
    s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
    Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧ s.RecordFactor e src.record ∧
    ∀ q : s.Index e, PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  obtain ⟨r⟩ := receipt
  exact ⟨by rw [r.trace.realizes]; rfl,fun x => by rw [r.trace.realizes]; rfl,
    ⟨r.measure⟩,r.records,r.closure⟩

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Recover every geometric stage property directly from a supplied physical
receipt. The stage can be the particular one produced by the named kernel. -/
theorem installed_of_receipt (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)))
    (r : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s) :
    p.InstalledStage last high view hk i c sel dir s := by
  obtain ⟨capacity,slots,measure,records,closed⟩ := (p.pattern i).receiptAt_spec r
  refine ⟨r,capacity,slots,measure,records,?_⟩
  intro q rows slot
  rw [p.next i]
  exact placedAt_dense _ (closed q) slot

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedRecordClosure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- Both record modes preserve the stage's factor under its named dense save.
The bound holds for the specific sewn fields, including every retained prior
record and private payload charged by the selected histogram. -/
theorem namedSaveFields_within (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (data : ∀ i, RecordData (child i).pack.layout) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin ((s.result e hist).dense dir.cables) (s.namedSaveFields e hist dir data) ex (C*k*T) := by
  let out := s.result e hist
  let prior := s.resultPrior e hist (fun i => (data i).prior)
  let payload := s.resultPayload e hist (fun i => (data i).payload)
  have bounded := cert hist ex (fun i => (data i).prior) (fun i => (data i).payload) (T-1) (fun i t => by
    have ht := old i t
    change localRecords (child i).pack.layout ex _ _ (fun v => productAddress d ((child i).site v) = t) ≤ T-1
    omega)
  have hc : C*k*(1+(T-1)) = C*k*T := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have ht := old ⟨0,hk⟩ 1
      have : 1+(T-1) = T := by omega
      rw [this]
  intro t
  let test (v : out.pack.layout.Site) := productAddress d' (out.site v) = t
  have he := Names.localRecords_denseLayout out.pack.layout dir.cables ex prior payload test
  exact (congrArg (1+·) he).le.trans ((bounded t).trans_eq hc)

/-- Existence form of the local record invariant for arbitrary admissible
children and the literal destination directory selected at this histogram. -/
theorem namedSave_records (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (old : ∀ i, ∃ data, RecordsWithin (child i) data ex T) :
    ∃ data, RecordsWithin ((s.result e hist).dense dir.cables) data ex (C*k*T) := by
  choose data within using old
  exact ⟨_,s.namedSaveFields_within e hist dir cert ex T data within⟩

end Stage

/-- Expanded records over the true product tiles pay for every occupied cable
bit. This bound applies also to uncharged and zero-width cables. -/
theorem widths_of_recordsWithin {D lev cap : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K I lev) (data : RecordData p.pack.layout)
    (within : RecordsWithin p data true cap) :
    (∑ c, p.pack.layout.width c) ≤ Fintype.card (I → Deck (lev+1))*cap :=
  PublicCapacity.totalWidth_le_records p.pack.layout (fun v => productAddress lev (p.site v))
    data.prior data.payload cap fun t => (Nat.le_add_left _ 1).trans (within t)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedTapeRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedEpochRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- The corresponding initial local bounds hold at the real input cover depth. -/
theorem inputFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Both modes of the local cap use the same named histories and the same
public terminal motions, including when child sidecar fields differ. -/
theorem recordCertificate (names : F.SaveNames)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ q t, 1+localRecords (flattenPack S.rounds (F.terminal run.flat q).pack).layout ex
      (run.recordFields fields names q).prior (run.recordFields fields names q).payload
      (fun v => reduceMove (d+1) ((run.output.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun q t => F.siteRecords_bound names (fun i => (S.source.pattern i).record) cert
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.output.out q) t

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

variable {S} {start : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {w : ℕ}

variable {budget : ℕ → ℕ} {t T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t<T) (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- Actual incoming fields, at the starting level used in the inner site execution. -/
theorem inputFields :
    ∃ fields : ∀ i, RecordData (c i).val.pack.layout, ∀ i tile, localRecords (c i).val.pack.layout true
      (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high (offset S start t)) ((routes deep ht c i).origin v) = tile) ≤ budget t := by
  choose fields within using fun i => (c i).property.expanded
  refine ⟨fields,fun i => ?_⟩
  let r := (c i).val.route
  let h := (levels S deep ht).2.2.symm
  exact RecordData.transfer_site_cap h.symm rfl (reindexRoutes_heq h r) (fields i) true (budget t) (within i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEnriched
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Shortening.Catalog Epoch Epoch.Round Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

variable {D m q : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {enum : Fin q ≃ Cube D} {d V E w : ℕ} {Data : Type} [Fintype Data]
    {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
    {f : Frame (Terminal.Input Data V E w)
      (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
    {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} {F : S.EnrichedProgram d view}

/-- The public frame on the actual enriched terminal data chooses the common
motion for each complete histogram. The same enriched physical output meets
the calibrated potential and exact tensor bounds, and realizes every public
route row after flattening the exterior ports. -/
theorem RunsEnriched.withReturnedRows (runs : S.RunsEnriched.{u,v} d)
    (cert : S.TerminalFrame enum d V E w field f)
    (placed : ∀ z, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds z))
    (measure : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) (save : F.SaveNames)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (dir : ∀ i : F.Hist flat, Directory (F.terminal flat i) V E)
    (x : F.Hist flat → Terminal.Input Data V E w → Bool)
    (reads : ∀ i, (dir i).Reads (S.source.catalog S.rounds) field (x i)) :
    ∃ (σ : F.Hist flat → Cube D → Fin S.motions) (out : EnrichedOutput F flat initial σ),
      (∀ i, S.Minimizes (F.terminal flat i) (σ i)) ∧ ∀ i,
      (∀ τ, f.eval (x i) (.inl τ) = decide (τ=σ i)) ∧
      RouteRows.Ready enum (flattenPack S.rounds (F.terminal flat i).pack) (out.out i).routes.flatten
        (boundaryRows (dir i)).flatten (dir i).dummy (f.eval (x i) ∘ Sum.inr) := by
  choose σ hm flags row using fun i => cert (dir i) (x i) (reads i)
  obtain ⟨out⟩ := runs view F placed measure save flat initial σ hm
  refine ⟨σ,out,hm,fun i => ⟨flags i,?_⟩⟩
  exact ((row i).ready (out.out i).routes (out.origins i) (out.charges i) (out.first i)).flatten

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBoxRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- A static epoch input runs one copy of the concrete site-route subdivision for each child.
Every measured physical child supplies the exact charged/present directory expected by the
normalized shortening kernel. -/
theorem subdivision_batch (hh : 0<h) :
    ∃ C e : ℕ, ∀ (d copies : ℕ) (s : Shape) (w : ℕ), (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w →
      ∃ f : Frame (Fin copies × Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w)
          (Fin copies × (Fin (s.subdivide ⌈L/h⌉₊).edges ⊕
            Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges w w)),
        f.size ≤ 1 + copies*(300*(s.sites+2*s.edges+1)*
          (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
          1 + (s.subdivide ⌈L/h⌉₊).sites*C*(d+2)^e + (s.subdivide ⌈L/h⌉₊).edges*(2+3*w)*8) ∧
        ∀ {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ} (i : Fin copies) (p : Pack D P bits K)
          (r : SiteRoutes p (Cube D) d L) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) x,
          Ready enum p r row dummy (fun j => x (i,j)) →
          (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
            (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) (fun j => f.eval x (i,j)) := by
  obtain ⟨C,e,rows⟩ := subdivision_frame (L := L) enum hh
  refine ⟨C,e,?_⟩
  intro d copies s w fit
  obtain ⟨one,hs,he⟩ := rows d s w fit
  let next := s.subdivide ⌈L/h⌉₊
  let X := Pins (allowedMoves (Cube D) L) q (d+1) s.sites s.edges w
  let Y := Fin next.edges ⊕ Raw (SiteFields D q d L h) next.sites next.edges w w
  let cell (i : Fin copies) := one.subst (Frame.initial (fun j : X => (i,j)))
  obtain ⟨all,ha,ea⟩ := exists_parallelFrames (out := fun _ : Fin copies => Y) cell
  let f := all.select (fun j : Fin copies × Y => ⟨j.1,j.2⟩)
  refine ⟨f,?_,?_⟩
  · have hv := ha.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun (i : Fin copies) _ =>
        show (cell i).size ≤ _ by simpa [cell] using hs)) 1)
    simpa [f] using hv
  · intro P K _ bits i p r row dummy x ready
    have hx : (Frame.initial (fun j : X => (i,j))).eval x = fun j => x (i,j) := funext fun _ => by simp
    have ev : (fun j => f.eval x (i,j)) = one.eval (fun j => x (i,j)) := by
      funext j
      simp [f,ea,cell,hx]
    rw [ev]
    obtain ⟨geometry,present⟩ := he p r row dummy _ ready
    exact ⟨geometry,present⟩

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening.PublicCapacity Cover.AddressCircuit StackFrame

/-- The complete gate bound for all geodesic subdivisions is linear in the number
of reserved site and cable rows, with polynomial dependence on level and public
word length. Both the catalog and subdivision length are fixed before the inputs. -/
theorem subdivision_work_le (q extra A a copies : ℕ) :
    ∃ C e : ℕ, ∀ (d w : ℕ) (s : Shape),
      1+copies*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 +
        1+(s.subdivide extra).sites*A*(d+2)^a+(s.subdivide extra).edges*(2+3*w)*8) ≤
      C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e := by
  let coeff := 600*(3+90*q)^3 + 1 + (2*extra+1)*A + (2*extra+1)*5*8
  let e := max 3 a
  refine ⟨1+copies*coeff,e,?_⟩
  intro d w s
  let N := s.sites+s.edges+1
  let W := d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3
  have hW : 1≤W := by dsimp [W]; omega
  have hd : d+2 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hcl : Nat.clog 2 (s.sites+2*s.edges) ≤ W :=
    (Nat.clog_mono_right 2 (Nat.le_succ _)).trans (by dsimp [W]; omega)
  have hfield : Fintype.card (ProductSlots q (d+1)) = 90*q*(d+2) := by simp [ProductSlots,Slots,Cover.AddressCircuit.width]; ring
  have hwires : Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1 ≤ (3+90*q)*W := by
    rw [hfield,Nat.add_mul]
    have h := Nat.mul_le_mul_left (90*q) hd
    omega
  have vol := s.subdivide_volume extra 0
  have hvol : (s.subdivide extra).sites+(s.subdivide extra).edges+1 ≤ (2*extra+1)*N := by
    simpa only [Shape.volume,N,Nat.add_zero] using vol
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hsites : (s.subdivide extra).sites ≤ (2*extra+1)*N := by omega
  have hedges : (s.subdivide extra).edges ≤ (2*extra+1)*N := by omega
  have haddr : s.sites+2*s.edges+1 ≤ 2*N := by dsimp [N]; omega
  have hpow : W^3 ≤ W^e := Nat.pow_le_pow_right hW (le_max_left ..)
  have hpowa : (d+2)^a ≤ W^e := (Nat.pow_le_pow_left hd a).trans (Nat.pow_le_pow_right hW (le_max_right ..))
  have hlinear : W ≤ W^e := (Nat.le_self_pow (by dsimp [e]; omega) W)
  have hcost : 2+3*w ≤ 5*W^e := by omega
  have hrow : 1 ≤ N*W^e := Nat.mul_pos hn (Nat.pow_pos hW)
  have hjoin : 300*(s.sites+2*s.edges+1)*(Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots q (d+1))+1)^3 ≤
      600*(3+90*q)^3*N*W^e := by
    calc
      _ ≤ 300*(2*N)*(((3+90*q)*W)^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _ haddr) (Nat.pow_le_pow_left hwires 3)
      _ = 600*(3+90*q)^3*N*W^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hsites' := Nat.mul_le_mul (Nat.mul_le_mul_right A hsites) hpowa
  have hedges' := Nat.mul_le_mul_right 8 (Nat.mul_le_mul hedges hcost)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hjoin hrow) hsites') hedges'
  calc
    _ ≤ N*W^e+copies*(600*(3+90*q)^3*N*W^e + N*W^e + ((2*extra+1)*N)*A*W^e + ((2*extra+1)*N)*(5*W^e)*8) :=
      Nat.add_le_add hrow (Nat.mul_le_mul_left copies hsum)
    _ = _ := by change _ = (1+copies*coeff)*N*W^e; dsimp [coeff]; ring

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoundaryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.PublicCapacity Crossing Cover Packing TeamScales
open scoped Classical

/-- The logarithmic factors in both boundary compilers are bounded in the same
processor range. The constant includes the fixed multiplier of the machine word. -/
theorem boundary_rowWork (I : Type*) [Fintype I] [Nonempty I] {n r z d w : ℕ}
    (s : Shape) (factor C e : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (volume : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (depth : d≤z)
    (word : w≤factor*logWidth r n) :
    C*(s.sites+s.edges+1)*(d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3)^e ≤
      rowWork (C*(factor+7)^e) (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  have h := boundary_width I (r:=r) (n:=n) (z:=z) (d:=d) (w:=w) s 0 factor hr hn volume (by simpa using depth) word
  have h' : d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+7)*logWidth r n := by simpa using h
  have hx : s.sites+s.edges+1 ≤ s.volume (Fintype.card (I → Deck z)) := by dsimp [Shape.volume]; omega
  calc
    _ ≤ C*s.volume (Fintype.card (I → Deck z))*((factor+7)*logWidth r n)^e :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hx) (Nat.pow_le_pow_left h' e)
    _ = _ := by unfold rowWork; rw [mul_pow]; ring

/-- Uniform rate for the exact bounds of the two compiled boundary gate lists. -/
theorem boundary_costs (I : Type*) [Fintype I] [Nonempty I] (factor q interiors A a B b copies : ℕ) :
    ∃ C e, ∀ {n r z d w : ℕ} (s : Shape), 1 ≤ r → 1 ≤ n →
      s.volume (Fintype.card (I → Deck z)) ≤ r*n → d≤z → w≤factor*logWidth r n →
      startCost q interiors A a copies d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s ∧
      finishCost B b d w s ≤ rowWork C (Fintype.card (I → Deck z)) (logWidth r n) e s := by
  obtain ⟨J,j,pre⟩ := RouteRows.subdivision_work_le q interiors A a copies
  refine ⟨J*(factor+7)^j+B*(factor+7)^b,max j b,?_⟩
  intro n r z d w s hr hn vol hd hw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r)).trans' (by decide)
  have lift {u U C' C : ℕ} (hu : u≤U) (hC : C'≤C) : rowWork C' (Fintype.card (I → Deck z)) (logWidth r n) u s ≤
      rowWork C (Fintype.card (I → Deck z)) (logWidth r n) U s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.pow_le_pow_right hL hu)
  refine ⟨(pre d w s).trans ?_,?_⟩
  · exact (boundary_rowWork I s factor J j hr hn vol hd hw).trans (lift (le_max_left ..) (Nat.le_add_right ..))
  · unfold finishCost
    rw [Nat.mul_comm (s.sites+s.edges+1) B]
    exact (boundary_rowWork I s factor B b hr hn vol hd hw).trans (lift (le_max_right ..) (Nat.le_add_left ..))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q d j : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Transport the computed subdivision directory to the exact leaf state of the geometric
execution. The underlying sparse row numbering, dummy sites, and bit assignment agree. -/
theorem initial_reads (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) {w : ℕ}
    (x : Fin (s.subdivide ⌈L/h⌉₊).edges ⊕ Raw (SiteFields D q d L h) (s.subdivide ⌈L/h⌉₊).sites
      (s.subdivide ⌈L/h⌉₊).edges w w → Bool)
    (read : (initialDirectory p r row dummy hh).Reads (SiteRoutes.startingSites (Cube D) L h)
      (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (lev := d) rfl) x) :
    ∃ a : Directory z (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges,
      HEq a (initialDirectory p r row dummy hh) ∧ a.Reads (SiteRoutes.startingSites (Cube D) L h)
        (segmentField enum (SiteRoutes.startingSites (Cube D) L h) (congrArg (·+1) level)) x := by
  subst d
  have h := eq_of_heq (actual_initial hh z init p r rfl hp hr)
  subst z
  exact ⟨_,HEq.rfl,read⟩

end PackedHistoryCircuit.RouteRows

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q d : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (enum : Fin q ≃ Cube D) (levels : S.FitsLevels d) (leaves : S.HasLeaves d)
    {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) {s : Shape}
    (rows : ∀ i, Rows s (input i).layout) (dummy : ∀ i, Fin s.edges → (input i).layout.Site)
    {w : ℕ} {Aux : Type*} (aux : Fin (S.fanIn^S.rounds) → Aux)

include leaves in
/-- The initial named states of the genuine enriched traversal hold exactly the computed
Boolean row vectors, their actual physical directories, and the supplied retained metadata.
The original input tensor, integral route, and potential witnesses are the ones used
by the uniform site calibration. -/
theorem named_leaves
    (words : Fin (S.fanIn^S.rounds) → Fin (s.subdivide ⌈S.budget/S.radius⌉₊).edges ⊕
      Raw (RouteRows.SiteFields D q (S.high d) S.budget S.radius) (s.subdivide ⌈S.budget/S.radius⌉₊).sites
        (s.subdivide ⌈S.budget/S.radius⌉₊).edges w w → Bool)
    (reads : ∀ i, (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos).Reads
      (SiteRoutes.startingSites (Cube D) S.budget S.radius)
      (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius) (lev := S.high d) rfl) (words i)) :
    let sites := s.subdivide ⌈S.budget/S.radius⌉₊
    let data := RouteRows.SiteFields D q (S.high d) S.budget S.radius
    ∃ flat : Fin (S.fanIn^S.rounds) → NamedState D P bits K (S.level d 0) sites.sites sites.edges
        (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux,
    ∃ init : ∀ i, InitialSites (flat i).placed S.budget S.radius_pos,
      ∀ i, (init i).pack=input i ∧ (init i).routes.potential S.weight=(route i).potential S.weight ∧
        HEq (init i).routes (route i) ∧ (flat i).words = words i ∧ (flat i).payload = aux i ∧
        Catalog.PlacedAt (S.source.catalog 0) S.radius (flat i).placed ∧
        HEq (flat i).names (RouteRows.initialDirectory (input i) (route i) (rows i) (dummy i) S.radius_pos) ∧
        (flat i).names.Reads (SiteRoutes.startingSites (Cube D) S.budget S.radius)
          (segmentField enum (SiteRoutes.startingSites (Cube D) S.budget S.radius)
            (congrArg (·+1) levels.1)) (words i) := by
  intro sites data
  obtain ⟨states,init,hp,hcost,hr⟩ := leaves input route
  choose dirs he hrds using fun i => RouteRows.initial_reads enum S.radius_pos (states i).val (init i)
    (input i) (route i) levels.1 (hp i) (hr i) (rows i) (dummy i) (words i) (reads i)
  let flat (i : Fin (S.fanIn^S.rounds)) : NamedState D P bits K (S.level d 0) sites.sites sites.edges
      (Fin sites.edges ⊕ Raw data sites.sites sites.edges w w) Aux :=
    ⟨(states i).val,dirs i,words i,aux i⟩
  exact ⟨flat,init,fun i => ⟨hp i,hcost i,hr i,rfl,rfl,(states i).property,he i,hrds i⟩⟩

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedSewnCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ TeamScales.width n (1/100) ∧ 7*(C^T*BE) ≤ TeamScales.width n (1/5) ∧ BE ≤ TeamScales.width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBaseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedBaseDeckEq
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ) (V E : ℕ → ℕ) (w : ℕ)

variable [Fintype P] {Extra : ℕ → Type v} (cap : ℕ → ℕ)

omit [Fintype P] in
/-- Reindexing a physical node to the public history preserves its entire gate count. -/
theorem namedKernels_size (nodes : ∀ i : Fin b, p.Node last high V E w k i) (i : Fin b) :
    (p.namedKernels last high V E w nodes i.val i.isLt).size = (nodes i).size := scheduled_size ..

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive PublicCapacity

variable {q w a b : ℕ} {inner outer : Shape}

variable {D : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ}

/-- The transported wires encode exactly the transported integral routes and
row directory, including dummy endpoints and the winning motion. -/
theorem returnedReady (enum : Fin q ≃ I) {route : SiteRoutes p I a L}
    {rows : Rows inner p.layout} {dummy : Fin inner.edges → p.layout.Site}
    {z : RouteRows.Pins (allowedMoves I L) q (a+1) inner.sites inner.edges w → Bool}
    (hlev : a = b) (hshape : outer = inner) (ready : RouteRows.Ready enum p route rows dummy z) :
    RouteRows.Ready enum p (reindexRoutes hlev route) (returnedRows hshape rows)
      (returnedDummy hshape dummy) (z ∘ returnedPin hlev hshape) := by
  subst b; subst outer; exact ready

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

/-- Reindexing the output and retaining the terminal inputs adds no gates. -/
theorem terminalPost_size : (terminalPost (X := X) hlev hshape f).size = f.size := by
  simp [terminalPost]

/-- Every computed outer wire is the corresponding wire of the selected terminal frame. -/
theorem terminalPost_eval (x : X → Bool) (y : Y → Bool) :
    (terminalPost hlev hshape f).eval (Sum.elim x y) = f.eval y ∘ Sum.inr ∘ returnedPin hlev hshape := by
  have stored : (Frame.initial (Sum.inr : Y → X ⊕ Y)).eval (Sum.elim x y) = y := funext fun j => by simp
  funext i
  simp [terminalPost,stored]

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

set_option maxHeartbeats 1500000 in
/-- Execute the calibrated terminal motion on the stored named words. Both the physical row
certificate and the expanded record budget refer to the output of this very histogram. -/
theorem returned_execution (hshape : shape (t+1) = ⟨V,E⟩)
    (f : TerminalCircuit S Data (offset S start t) V E w)
    (runs : S.RunsEnriched.{u,v} (offset S start t))
    (cert : S.TerminalFrame (factorEnum D) (offset S start t) V E w field f)
    (placed : ∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a))
    (measure : ∀ i a, Nonempty (Stage.Measurements (F.stage i a) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion))
    (save : F.SaveNames) (records : ∀ i a, (F.stage i a).RecordFactor e (S.source.pattern i).record)
    (dir : ∀ a, Directory (view S.rounds a) V E)
    (reads : ∀ a, (dir a).Reads (S.source.catalog S.rounds) field (words a))
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (originalPack : ∀ i, (initial i).pack = (c i).val.pack)
    (originalRoutes : ∀ i, HEq (initial i).routes (routes deep ht c i))
    (originalPotential : ∀ i, (initial i).routes.potential S.weight = (routes deep ht c i).potential S.weight)
    (nextCap : S.recordFactor*(1+budget t) ≤ 1+budget (t+1)) :
    ∃ R : Returned (F := F) deep ht c flat words (terminalPost (levels S deep ht).2.1 hshape f) dir hshape,
      ∀ q τ, f.eval (words (R.run.root q)) (.inl τ) = decide (τ = R.run.selected q) := by
  let root := (flatChoice F.system flat).term
  obtain ⟨motion,out,minimum,returned⟩ := runs.withReturnedRows cert placed measure save flat initial
    (fun q => dir (root q)) (fun q => words (root q)) (fun q => reads (root q))
  let run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c) :=
    ⟨flat,initial,originalPack,originalRoutes,originalPotential,motion,minimum,out⟩
  let nativeRows (q : F.Hist flat) := (Terminal.boundaryRows (dir (root q))).flatten
  let nativeDummy (q : F.Hist flat) := (dir (root q)).dummy
  refine ⟨⟨run,rfl,fun q => returnedRows hshape (nativeRows q),
    fun q => returnedDummy (p := flattenPack S.rounds (F.terminal flat q).pack) hshape (nativeDummy q),
    fun _ => rfl,fun _ => rfl,?_⟩,fun q => (returned q).1⟩
  intro q
  refine ⟨?_,?_⟩
  · have ready := returnedReady (factorEnum D) (levels S deep ht).2.1 hshape (returned q).2
    rw [terminalPost_eval]
    exact ready
  · obtain ⟨fields,within⟩ := inputFields deep ht c
    let data := run.recordFields fields save q
    refine ⟨data,?_⟩
    have hcap := run.recordCertificate fields save records true (budget t) within q
    let route := (run.output.out q).routes.flatten
    change ∀ tile, @localRecords D _ (portFintype (k := fan S) (P := P) (b := t+1)) _
      (flattenPack S.rounds (F.terminal run.flat q).pack).layout true data.prior data.payload
      (fun v => reduceMove (depth S start (t+1)) ((reindexRoutes (levels S deep ht).2.1 route).origin v) = tile) ≤ budget (t+1)
    rw [show portFintype (k := fan S) (P := P) (b := t+1) = instFintypeProd (Fin (fan S)) (Port (fan S) P t)
      from Subsingleton.elim _ _]
    apply RecordData.transfer_site_cap (levels S deep ht).2.1.symm rfl
      (reindexRoutes_heq (levels S deep ht).2.1 route) data true (budget (t+1))
    intro tile
    have h := (hcap tile).trans nextCap
    exact Nat.le_of_add_le_add_left h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedEpochOffset
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual rounded initial depth permits all outer enriched epochs and
bounds the bottom grid volume uniformly in r. -/
theorem eventually_offsets {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      S.floor+1+S.drop*epochs s.τ n ≤ start ∧
        (CoverScale.sites (Cube D) start:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have rate : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  filter_upwards [CoverScale.eventually_depths (Cube D) S.drop S.floor τ rate (by linarith [s.alpha_small])]
    with n room
  intro r hr start
  obtain ⟨floor,eq,_,vol,_⟩ := room r hr
  exact ⟨(Nat.add_le_add_right floor _).trans_eq eq,vol⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedRecordRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Packing Shortening Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The outer budget counts the preceding local cap with the epoch factor. -/
theorem boundary_add (base t : ℕ) : 1+boundaryBudget S base t = S.recordFactor^t*(1+base) := by
  have pos : 0 < S.recordFactor^t*(1+base) := Nat.mul_pos (Nat.one_le_pow _ _ (record_pos S)) (by omega)
  unfold boundaryBudget
  omega

/-- The same outer budget supplies the terminal motion's record factor. -/
theorem boundary_next (base t : ℕ) :
    S.recordFactor*(1+boundaryBudget S base t) = 1+boundaryBudget S base (t+1) := by
  rw [boundary_add,boundary_add,pow_succ']; ring

/-- The input subdivision starts the combining recurrence on the actual prior budget. -/
theorem inner_zero (base t : ℕ) : innerCap S base t 0 = subdivisionRecords S*(1+boundaryBudget S base t) := by
  simp [innerCap]

/-- The expanded child record bound is closed under every actual prepared-stage factor. -/
theorem inner_next (base t : ℕ) (i : Fin S.rounds) :
    (S.source.pattern i).record*S.fanIn*innerCap S base t i.val ≤ innerCap S base t (i.val+1) := by
  have stage := Finset.single_le_sum (f := fun j => (S.source.pattern j).record*S.fanIn)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have cap : (S.source.pattern i).record*S.fanIn ≤ combiningRecords S :=
    stage.trans (Nat.le_add_left _ 1)
  apply (Nat.mul_le_mul_right _ cap).trans_eq
  unfold innerCap
  rw [pow_succ']; ring

/-- Even the final inner table remains within the next outer capacity with its unit included. -/
theorem inner_le_boundary (base t j : ℕ) (hj : j ≤ S.rounds) :
    innerCap S base t j ≤ 1+boundaryBudget S base (t+1) := by
  rw [←boundary_next]
  have pos : 1 ≤ combiningRecords S := by unfold combiningRecords; omega
  have cap : combiningRecords S^j * subdivisionRecords S ≤ S.recordFactor := by
    calc
      _ ≤ combiningRecords S^S.rounds * subdivisionRecords S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos hj)
      _ ≤ (1+S.finalCap)*(combiningRecords S^S.rounds*subdivisionRecords S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by
        unfold SiteSchedule.recordFactor Epoch.Round.epochRecordFactor combiningRecords subdivisionRecords
        ring
  exact Nat.mul_le_mul_right _ cap

/-- Every inner expanded record capacity fits one processor word scale once
the one-copy bundle plus all its initial private payload fits the square-root scale. -/
theorem caps_le_length {a x : ℕ} (s : EpochScales S a x) {base n : ℕ} (hn : 1 ≤ n)
    (hb : 1+base ≤ TeamScales.width n (1/2:ℝ)) :
    (∀ t ≤ epochs s.τ n, 1+boundaryBudget S base t ≤ n) ∧
    ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, innerCap S base t j ≤ n := by
  have rate := s.rate (record_pos S) (epochGrowth_bounds S x).2.2.2.1
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have hg := epoch_growth_le (by exact_mod_cast record_pos S : 1 ≤ (S.recordFactor:ℝ)) hn τ rate
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb' : ((1+base:ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) :=
    (by exact_mod_cast hb : ((1+base:ℕ):ℝ) ≤ (TeamScales.width n (1/2:ℝ):ℝ)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have bound (t : ℕ) (ht : t ≤ epochs s.τ n) : 1+boundaryBudget S base t ≤ n := by
    rw [boundary_add]
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_pow]
    have power := Nat.pow_le_pow_right (record_pos S) ht
    have hpow : (S.recordFactor:ℝ)^t ≤ (n:ℝ)^((s.α:ℝ)/10) :=
      (by exact_mod_cast power : (S.recordFactor:ℝ)^t ≤ (S.recordFactor:ℝ)^epochs s.τ n).trans hg
    calc
      _ ≤ (n:ℝ)^((s.α:ℝ)/10)*(n:ℝ)^(1/2:ℝ) := mul_le_mul hpow hb' (Nat.cast_nonneg _) (by positivity)
      _ = (n:ℝ)^((s.α:ℝ)/10+1/2) := (Real.rpow_add (zero_lt_one.trans_le hn') _ _).symm
      _ ≤ (n:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.alpha_small])
      _ = n := Real.rpow_one _
  exact ⟨bound,fun t ht j hj => (inner_le_boundary S base t j hj).trans (bound (t+1) ht)⟩

/-- The geometric product tile count and the calibrated capacity bound the
actual total cable width presented to each selected kernel's comparator. -/
theorem eventually_record_words {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < T, ∀ j ≤ S.rounds,
        Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1))*innerCap S base t j ≤ (2*n*r)^2 := by
  filter_upwards [eventually_offsets S s,eventually_ge_atTop 1] with n offsets hn
  intro r hr base hb T start t ht j hj
  let d := EnrichedOuter.offset S start t
  obtain ⟨deep,vol⟩ := offsets r hr
  have old := EnrichedOuter.levels S deep ht
  let word := fun i => (S.source.pattern i).word
  have high := Adaptive.Levels.le_start word (S.high d-S.drop) S.last j
  change S.level d j ≤ S.level d 0 at high
  rw [S.start_level,old.2.2] at high
  have shallow : S.level d j ≤ start := high.trans (Nat.sub_le ..)
  have tile := PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ shallow)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1)
  have vnat : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast vol.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg r))
  have vsize : Fintype.card (Cube D → Deck (S.level d j+1)) ≤ 2*n*r :=
    tile.trans (vnat.trans (by nlinarith))
  have count := (caps_le_length S s hn hb).2 t ht j hj
  have nfit : n ≤ 2*n*r := by nlinarith [Nat.mul_le_mul_left n hr]
  exact (Nat.mul_le_mul vsize (count.trans nfit)).trans_eq (sq _).symm

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryScheduleBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Both boundaries and every input subdivision fit the processor address range. -/
theorem eventually_boundaries {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs s.τ n
      (∀ t ≤ T, (boundary S start t).volume V ≤ r*n) ∧
      ∀ t < T, ((boundary S start t).subdivide (interiors S)).volume V ≤ r*n := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let g := PublicCapacity.epochFactor e S.fanIn S.rounds (interiors S) (bins S)
  have hg : 1 ≤ g := epochFactor_pos e S.positiveFanIn _ _ _
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have gr : (s.τ:ℝ)*Real.logb 2 g ≤ (s.α:ℝ)/10 := s.rate hg (epochGrowth_bounds S x).2.2.2.2.1
  have all := eventually_rectangle_range s.alpha_small hτ.le hg gr (dirs+3)
  filter_upwards [all, eventually_grid_volume (Cube D) dirs, eventually_ranges S s (fun _ => 0) (fun _ => 0)]
    with n hmax hbottom hrange
  intro r hr start V T
  have hs := (hrange r hr).1
  have cap : g^T*(bottom (D := D) start).volume V ≤ r*n := hmax r _ (hbottom r hr)
  constructor
  · intro t ht
    exact (epochRows_le e S.positiveFanIn _ _ V _ _ hs (bottom (D := D) start) t).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht)).trans cap)
  · intro t ht
    let sub := (boundary S start t).subdivide (interiors S)
    have bound : (sub.parallel S.fanIn).volume V ≤ g^T*(bottom (D:=D) start).volume V :=
      joinedRows_le e S.positiveFanIn _ _ V _ _ hs _ ht S.rounds_pos
    have hsite := Nat.le_mul_of_pos_left sub.sites S.positiveFanIn
    have hedge := Nat.le_mul_of_pos_left sub.edges S.positiveFanIn
    have mono : sub.volume V ≤ (sub.parallel S.fanIn).volume V := by
      dsimp only [Shape.volume,Shape.parallel]
      omega
    exact mono.trans (bound.trans cap)

/-- On the fixed site schedule the actual calibrated copy and rectangular
growth rates pay for the entire accepted-word circuit and all of its count
pins, including every boundary pass and every repeated bottom input. -/
theorem eventually_schedule_history {a x : ℕ} (s : EpochScales S a x) (C exponent Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps S.fanIn S.rounds (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (S.fanIn^S.rounds) × O t) (Fin (S.fanIn^S.rounds) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (S.fanIn^S.rounds) × O t) ⊕ W t S.rounds) (O (t+1))),
        RectangleWork e (interiors S) V (logWidth r n) C exponent (seedCount S start) (bottom (D:=D) start) f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (S.fanIn^S.rounds) f T)).size +
          Fintype.card (Slot (S.fanIn^S.rounds) (fun t => Slot S.fanIn (G t) S.rounds) T) : ℕ) : ℝ) <
          r*(n:ℝ)^(92/100:ℝ) := by
  have hτ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have growth := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  have ht : (s.τ:ℝ)*Real.logb 2 (S.fanIn^S.rounds : ℕ) ≤ (s.α:ℝ) :=
    copies.trans (by linarith [show 0 < (s.α:ℝ) by exact_mod_cast s.alpha_pos])
  obtain ⟨ω,hω,work⟩ := eventually_rectangular_history_92 e (interiors S) (bins S) C exponent Q
    s.alpha_small hτ s.tau_small S.positiveFanIn ht growth
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  refine ⟨ω,hω,?_⟩
  filter_upwards [work (dirs+3) (by positivity),eventually_grid_volume (Cube D) dirs,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n bound bottomBound ranges
  intro r hr hr' T start V
  exact bound r hr hr' V (seedCount S start) (bottom (D:=D) start) (ranges r hr).1 (bottomBound r hr)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryMeasuredMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {O : ℕ → Type} [∀ t, Fintype (O t)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
    {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop}

variable (S) (A a B b J j Q : ℕ)

set_option maxHeartbeats 900000 in
/-- The same compiled enriched circuit used in the acceptance and tensor
theorems and its whole public guess bank jointly satisfy the strict 0.92
bound. Its inputs are the raw cost receipts of the actual row compilers. -/
theorem eventually_machine_history {p x : ℕ} (scale : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scale.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) (P : Type) [Fintype P] (bits : P → ℕ)
        (O : ℕ → Type) [∀ t, Fintype (O t)] (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)]
        (good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop)
        (M : Machine deep good V (fun _ _ => 60*logWidth r n)),
        LocalSizes (r:=r) (n:=n) A a B b J j M →
        ∀ {σ : Type} [Fintype σ] (f : Frame σ (O 0)), f.size≤2 →
          ((Q*(compile M.steps T le_rfl (repeatLeaf (fan S) f T)).size+
            Fintype.card (Slot (fan S) (Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
            r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,hboundary⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (SelectedSchedule.interiors S)
    A a B b (fan S)
  let C := 3+H+J
  let exp := max h j
  obtain ⟨ω,hω,work⟩ := SelectedSchedule.eventually_schedule_history S scale C exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [work,SelectedSchedule.eventually_boundaries S scale,eventually_ge_atTop 1] with n bounds rows hn
  intro r hr hr' T start deep P _ bits O _ V _ good M cost σ _ f hf
  let L := logWidth r n
  let tiles := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have promote {X k : ℕ} (s : Shape) (hX : X≤C) (hk : k≤exp) :
      rowWork X tiles L k s ≤ rowWork C tiles L exp s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) (Nat.pow_le_pow_right hL hk)
  apply bounds r hr hr' σ O V (fun t => Count S start t (fun _ => 60*L)) f
    (fun t ht => (M t ht).step) (fun t ht => (M t ht).pre) (fun t ht => (M t ht).post)
  constructor
  · have hn' : 1 ≤ (SelectedSchedule.bottom (D:=D) start).volume tiles := by dsimp [Shape.volume]; omega
    have hc := Nat.le_mul_of_pos_right C hn'
    exact (show f.size+1≤C by dsimp [C]; omega).trans (hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)))
  · intro t ht
    have depth : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    let s := SelectedSchedule.boundary S start t
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 t ht.le) depth le_rfl).1
    exact (cost.subdivision t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht
    have depth : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    let s := SelectedSchedule.boundary S start (t+1)
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 (t+1) ht) depth le_rfl).2
    exact (cost.terminal t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht i hi
    have up := promote ((SelectedSchedule.before S start t i).parallel S.fanIn)
      (show J≤C by dsimp [C]; omega) (le_max_right h j)
    exact ⟨(cost.round t ht i hi).trans up,(cost.counts t ht i hi).trans up⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

private theorem readyAt {D a b q w : ℕ} {P : Type} {K : Type*} {bits : P → ℕ}
    {L : ℝ} {enum : Fin q ≃ Cube D} {p : Pack D P bits K} {r : SiteRoutes p (Cube D) a L}
    {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site} {x}
    (h : a=b) (ready : RouteRows.Ready enum p r rows dummy (w := w) x) :
    RouteRows.Ready enum p (reindexRoutes h r) rows dummy (x ∘ routePin h) := by
  cases h
  exact ready

private theorem directoryAt_heq {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory p V E) :
    HEq (directoryAt hv he dir) dir := by cases hv; cases he; rfl

private theorem directoryAt_reads_initial {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {p : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory p V E)
    (y : NamedKernel.Pins S l V E w → Bool) (reads : dir.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).Reads S' (segmentField (factorEnum D) S' rfl) (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact reads

set_option maxHeartbeats 2400000 in
/-- One pair of subdivision constants works at all outer levels. The frame transports its
inputs and outputs along the prescribed depth and rectangle equalities. At every admissible
child tuple the computed row assignment is stored verbatim on the geometric subdivision. -/
theorem subdivision_inputs (S : SiteSchedule e) :
    ∃ C exponent : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      ∀ (_level : S.FitsLevels d) (_leaves : S.HasLeaves d) (shape : ℕ → Shape)
        (budget V E cap : ℕ → ℕ) (w : ℕ),
      let s := shape t
      let next := s.subdivide ⌈S.budget/S.radius⌉₊
      V 0 = next.sites → E 0 = next.edges → next.sites ≤ 2^w →
      (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
        (1+budget t) ≤ cap 0 →
      ∃ pre : Frame (Fin (fan S) × Pins S start shape w t)
        (Fin (fan S) × S.source.StatePins S.last (S.high d) V E w 0),
      pre.size ≤ 1 + fan S*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots (Fintype.card (Cube D)) (S.high d+1))+1)^3 +
        1 + next.sites*C*(S.high d+2)^exponent + next.edges*(2+3*w)*8) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ}
        (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t),
        Nonempty (Inputs deep ht budget V E cap w pre c) := by
  obtain ⟨C,exponent,batch⟩ := RouteRows.subdivision_batch (L := S.budget) (factorEnum D) S.radius_pos
  refine ⟨C,exponent,?_⟩
  intro start T t deep ht d level leaves shape budget V E cap w s next hv he fit initialCap
  obtain ⟨batchFrame,gateBound,read⟩ := batch (S.high d) (fan S) s w fit
  let ha : depth S start t = S.high d := (levels S deep ht).2.2.symm
  let hl := congrArg (·+1) level.1
  let incoming := Prod.map (id : Fin (fan S) → _) (routePin (M := allowedMoves (Cube D) S.budget)
    (q := Fintype.card (Cube D)) (V := s.sites) (E := s.edges) (w := w) ha)
  let out := outputPin (D := D) (w := w) hl S.initial_catalog hv he
  let pre := (batchFrame.subst (Frame.initial incoming)).select (Prod.map (id : Fin (fan S) → _) out)
  have size : pre.size = batchFrame.size := (Frame.select_size _ _).trans
    ((Frame.subst_size _ _).trans (Nat.zero_add _))
  refine ⟨pre,size.le.trans gateBound,?_⟩
  intro P inst bits c
  let words := childWords (S := S) (start := start) (W := Pins S start shape w) (t := t) c
  let x := words ∘ incoming
  have assigned : (Frame.initial incoming).eval words = x := funext fun j => Frame.initial_eval incoming words j
  let y (i : Fin (fan S)) := fun j => batchFrame.eval x (i,j)
  have reads := fun i => read i (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy x
    (readyAt ha (c i).property.ready)
  obtain ⟨named,init,original⟩ := S.named_leaves (factorEnum D) level leaves (fun i => (c i).val.pack)
    (routes deep ht c) (fun i => (c i).val.rows) (fun i => (c i).val.dummy) (fun _ => ()) y reads
  let namedAt (i : Fin (fan S)) : S.source.NamedAt S.last (S.high d) V E w (Port (fan S) P t)
      (width bits (fan S) t) S.fanIn (fun _ => Unit) 0 :=
    ⟨(named i).placed,directoryAt hv he (named i).names,y i ∘ out,()⟩
  obtain ⟨fields,within⟩ := inputFields deep ht c
  have good (i : Fin (fan S)) : S.source.NamedGood S.last (S.high d) V E w cap (fun _ _ => True) 0 (namedAt i) := by
    obtain ⟨hp,_,hr,_,_,placed,_,hreads⟩ := original i
    refine ⟨placed,directoryAt_reads_initial hl S.initial_catalog hv he (named i).names (y i) hreads,?_,trivial⟩
    let data := cast (congrArg (fun z : Pack D (Port (fan S) P t) (width bits (fan S) t) K => RecordData z.layout)
      hp.symm) (fields i)
    have transported := RecordData.transfer_site_cap level.1 hp hr (fields i) true (budget t) (within i)
    have installed := (init i).installedData_within data true (budget t) transported
    refine ⟨(init i).installedData data,fun tile => ?_⟩
    have hi : (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0) : Fintype (Port (fan S) P t)) =
        portFintype (P := P) (k := fan S) (b := t) := Subsingleton.elim _ _
    change 1 + @localRecords D _ (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) _
      (named i).placed.pack.layout true _ _ _ ≤ _
    rw [hi]
    exact (installed tile).trans initialCap
  refine ⟨⟨hv,he,fun i => ⟨namedAt i,good i⟩,init,fun i => (original i).1,fun i => (original i).2.2.1,
    fun i => (original i).2.1,fun i => (directoryAt_heq hv he (named i).names).trans
      (original i).2.2.2.2.2.2.1,?_⟩⟩
  intro i
  funext j
  exact (Frame.select_eval (batchFrame.subst (Frame.initial incoming))
    (Prod.map (id : Fin (fan S) → _) out) words (i,j)).trans
    ((Frame.subst_eval batchFrame (Frame.initial incoming) words (i,out j)).trans
      (congrArg (fun z => batchFrame.eval z (i,out j)) assigned))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

/-- No further payload invariant is required for the physical geometric
state and its actual words. -/
theorem retains_unit : p.RetainsNamed (P := P) (bits := bits) (Extra := fun _ => Unit) last high V E w cap
    (fun _ _ => True) hk := fun _ _ _ _ _ _ _ _ _ => ⟨(),trivial⟩

set_option maxHeartbeats 800000 in
/-- Assemble the very node frames selected by the source path into an actual
named adaptive program. Choices can depend on all child bits, and the
stage, guard, saved directory and geometry continue to share one witness. -/
theorem namedRun_of_nodes (nodes : ∀ i : Fin b, p.Node last high V E w k i) (widthCap : Fin b → ℕ)
    (run : ∀ i : Fin b, SourceTemplate.NodeRun.{u,v} (P := Port k P i.val) (bits := width bits k i.val)
      (p.pattern i) (p.stepDepth last high i) hk (p.catalog (i.val+1)) (widthCap i) (nodes i))
    (widths : ∀ i : Fin b, Fintype.card (Cube D → Deck (p.asPath.depth last high i.val+1))*cap i.val ≤ widthCap i)
    (growth : ∀ i : Fin b, (p.pattern i).record*k*cap i.val ≤ cap (i.val+1))
    (retain : p.RetainsNamed last high V E w cap keep hk) :
    Nonempty (p.NamedRun last high V E w cap keep hk nodes) := by
  let inputs := fun (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) => fun j => (c j).val
  choose seedCounts seedCodes operand keySize operandCost applyNode using run
  have execute (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) := applyNode i (inputs i c)
    (fun j => (c j).property.placed) (fun j => (c j).property.reads) (fun j => by
      obtain ⟨data,within⟩ := (c j).property.expanded
      exact (widths_of_recordsWithin _ data within).trans (widths i))
  choose select stage names receipt siteIDs cableIDs operandRead room guard output using execute
  let kernel := p.namedKernels last high V E w nodes
  let oldWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    fun z : Fin k × p.StatePins last high V E w i.val => (c z.1).val.words z.2
  let savedWords (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :=
    (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) (NamedState.guess (w := fun _ => w) e stage room i c q)) ∘ Sum.inl
  have installed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) :=
    p.installed_of_receipt last high (p.namedView last high V E w cap keep) hk i c (select i c) (p.childSlots last high V E w cap keep i c) (stage i c) (receipt i c)
  have readback (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      (names i c q).dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl)
        (savedWords i c q) := by
    let g := NamedState.guess (w := fun _ => w) e stage room i c q
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hword : g ∘ pin = NamedReceipt.word (stage i c) (room i c) q := word_at_pin (B := fun i => (p.pattern i).bins.Bin) (lev := p.asPath.depth last high) (w := fun _ => w) i (stage i c) (room i c) q
    have heval := scheduled_eval (nodes i) pin id (oldWords i c) g
    rw [hword] at heval
    have hbits : savedWords i c q = (nodes i).eval (Sum.elim (oldWords i c) (NamedReceipt.word (stage i c) (room i c) q)) ∘ Sum.inl :=
      funext fun j => congrFun heval (.inl j)
    rw [hbits]
    exact output i c q
  have payloadChoice (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) := retain i c (select i c) (stage i c)
    (installed i c) q (names i c q) (savedWords i c q) (readback i c q)
  choose extra metadata using payloadChoice
  have closed (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) (q : (stage i c).Index e) :
      p.NamedGood last high V E w cap keep (i.val+1) (NamedState.save e stage room kernel names extra i c q) := by
    obtain ⟨data,hr⟩ := (stage i c).namedSave_records e q (names i c q) (installed i c).records true (cap i.val)
      (fun j => (c j).property.expanded)
    refine ⟨(installed i c).saved q _ (names i c q).cables,readback i c q,⟨data,?_⟩,metadata i c q⟩
    intro t
    have hi : portFintype (k := k) (P := P) (b := i.val+1) = instFintypeProd (Fin k) (Port k P i.val) :=
      Subsingleton.elim _ _
    change 1 + @localRecords D _ portFintype _ _ _ _ _ _ ≤ _
    rw [hi]
    exact (hr t).trans (growth i)
  let F := NamedState.program e stage room kernel names extra closed
  have guards (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
      (g : Pin (Cube D) (fun i => (p.pattern i).bins.Bin) (p.asPath.depth last high) e.count (fun _ => w) i.val → Bool) :
      (kernel i.val i.isLt).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔
        BankCircuit.Accepted e (stage i c).matched (fields (e := e) (fun _ => w) i g) := by
    let pin := pinEquiv (I := Cube D) (B := fun i => (p.pattern i).bins.Bin)
      (depth := p.asPath.depth last high) (e := e) (fun _ => w) i
    have hflag := congrFun (scheduled_eval (nodes i) pin id (oldWords i c) g) (.inr ())
    change (scheduled (nodes i) pin id).eval (Sum.elim (oldWords i c) g) (.inr ()) = true ↔ _
    rw [hflag]
    exact guard i c (g ∘ pin)
  exact ⟨⟨F,NamedState.fits e stage room kernel names extra closed,
    NamedState.correct e stage room kernel names extra closed guards,select,installed,names,seedCounts,seedCodes,operand,keySize,operandCost,operandRead,(fun i c q => ⟨siteIDs i c q,cableIDs i c q⟩),fun _ _ _ => rfl,fun _ _ _ => HEq.rfl⟩⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedCompilation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PreparedBins Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩)

local notation "high" => S.high (offset S start t)
local notation "stagePins" => S.source.StatePins S.last high V E w
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)
local notation "named" => Inner S start t V E cap w P bits

variable {deep ht budget V E cap w endShape}

open scoped BorderVNP.Epoch.Cube in
set_option maxHeartbeats 800000 in
/-- Scheduling the inner histogram coordinates retains the actual node gate count. -/
theorem Compilation.step_size
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes) (i : Fin S.rounds) : (A.epoch.step i.val i.isLt).size = (nodes i).size :=
  S.source.namedKernels_size S.last high V E w nodes i

private theorem count_le {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f * n ≤ m) : @Fintype.card X g * n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1200000 in
/-- A calibrated schedule and measured physical node family yield an actual
outer site epoch on all admissible child rows. Both boundary costs and the
full source receipts refer to the literal compiled frames. -/
theorem epoch_of_nodes (S : SiteSchedule e) :
    ∃ A a B b : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      S.FitsLevels d → S.HasLeaves d → S.RunsEnriched.{max 1 u,u} d →
      ∀ (shape : ℕ → Shape) (budget V E cap : ℕ → ℕ) (w : ℕ)
        (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩),
        let initial := (shape t).subdivide ⌈S.budget/S.radius⌉₊
        V 0 = initial.sites → E 0 = initial.edges → initial.sites ≤ 2^w → V S.rounds ≤ 2^w →
        (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
          (1+budget t) ≤ cap 0 →
        S.recordFactor*(1+budget t) ≤ 1+budget (t+1) →
        ∀ (P : Type) [Fintype P] (bits : P → ℕ)
          (nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high d) V E w S.fanIn i)
          (widthCap : Fin S.rounds → ℕ),
          (∀ i : Fin S.rounds, SourceTemplate.NodeRun.{u,0} (P := Port S.fanIn (Port (fan S) P t) i.val)
            (bits := width (width bits (fan S) t) S.fanIn i.val) (S.source.pattern i)
            (S.source.stepDepth S.last (S.high d) i) S.positiveFanIn (S.source.catalog (i.val+1)) (widthCap i) (nodes i)) →
          (∀ i : Fin S.rounds, Fintype.card (Cube D → Deck (S.level d i.val+1))*cap i.val ≤ widthCap i) →
          (∀ i : Fin S.rounds, (S.source.pattern i).record*S.fanIn*cap i.val ≤ cap (i.val+1)) →
          ∃ C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes,
            C.pre.size ≤ startCost (Fintype.card (Cube D)) ⌈S.budget/S.radius⌉₊ A a (fan S) (S.high d) w (shape t) ∧
            C.post.size ≤ finishCost B b d w (shape (t+1)) := by
  obtain ⟨A,a,subdivide⟩ := subdivision_inputs S
  obtain ⟨B,b,terminal⟩ := S.terminal_frames (factorEnum D)
  refine ⟨A,a,B,b,?_⟩
  intro start T t deep ht d level leaves runs shape budget V E cap w endShape initial hv he fit0 fitb
    cap0 capb P fp bits nodes widthCap nodeRun widths growth
  obtain ⟨pre,preCost,prepare⟩ := subdivide deep ht level leaves shape budget V E cap w hv he fit0 cap0
  let inputs (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape)
      (w := w) budget) t) := (prepare c).some
  obtain ⟨r⟩ := S.source.namedRun_of_nodes (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (Extra := fun _ => Unit) S.last (S.high d) V E w cap (fun _ _ => True) S.positiveFanIn nodes widthCap
    nodeRun (fun i => count_le (X := Cube D → Deck (S.level d i.val+1)) (widths i)) growth (S.source.retains_unit S.last (S.high d) V E w cap S.positiveFanIn)
  let field := segmentField (factorEnum D) (S.source.catalog S.rounds) (lev := S.level d S.rounds) rfl
  obtain ⟨f,cert,postCost⟩ := terminal d (V S.rounds) (E S.rounds) w field fitb
  let returns (c) := (returned_execution (F := r.program) deep ht c (inputs c).flat
    (fun a => a.val.words) endShape f runs cert (fun a => a.property.placed)
    (fun i child => (r.installed i child).measure) r.saveNames (fun i child => (r.installed i child).records)
    (fun a => a.val.names) (fun a => a.property.reads) (inputs c).initialSites (inputs c).originalPack
    (inputs c).originalRoutes (inputs c).originalPotential capb)
  let C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes :=
    ⟨r,pre,f,_,terminalPost_size _ endShape f,inputs,fun c => (returns c).choose,fun c => (returns c).choose_spec⟩
  refine ⟨C,preCost,?_⟩
  rw [C.post_size,endShape]
  exact postCost

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The two boundary rectangles both fit the chosen processor word width.
The first and last actual inner stages witness these two inequalities. -/
theorem boundary_fits {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (range : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    ((boundaryShape S start t).subdivide (interiors S)).sites ≤ 2^(60*logWidth r n) ∧
      (boundaryShape S start (t+1)).sites ≤ 2^(60*logWidth r n) := by
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let last : Fin S.rounds := ⟨S.rounds-1,by have := S.rounds_pos; omega⟩
  have hfirst := (range first).words.2.2.2.1
  have hlast := (range last).words.2.2.2.2.2.2.1
  constructor
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans hfirst
  · have h : last.val+1 = S.rounds := by change S.rounds-1+1 = S.rounds; have := S.rounds_pos; omega
    change (before S start t (last.val+1)).sites ≤ _ at hlast
    rw [h] at hlast
    exact hlast

variable {S} {P : Type} [Fintype P] (bits : P → ℕ) {start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (w : ℕ)

local notation "height" => fun t => S.high (offset S start t)
local notation "siteSlots" => fun t j => Shape.sites (before S start t j)
local notation "edgeSlots" => fun t j => Shape.edges (before S start t j)
local notation "outerRows" => boundaryShape S start

variable {bits deep budget cap w} (C : Compiled bits deep budget cap w)

/-- The inner guard and pin allocation of the actual selected outer machine
use exactly the gates of the measured native source node. -/
theorem Compiled.node_size (t : ℕ) (ht : t<T) (i : Fin S.rounds) :
    ((C.machine t ht).step i.val i.isLt).size = (C.nodes t ht i).size :=
  (C.atLevel t ht).step_size i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedSelected
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}

private theorem transfer_width {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f*n ≤ m) : @Fintype.card X g*n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1500000 in
/-- On the physical processor ranges, every epoch is compiled from its actual
receipts. The global record, word and row bounds are discharged at the
calibrated cover depths, uniformly for every processor count and free port list. -/
theorem eventually_compiled (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) :
    ∃ A a₀ B b C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        let w := 60*logWidth r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w, ∀ t (ht : t<T),
          let d := offset S start t
          (R.machine t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (interiors S) A a₀ (fan S)
            (S.high d) w (boundaryShape S start t) ∧
          (R.machine t ht).post.size ≤ finishCost B b d w (boundaryShape S start (t+1)) ∧
          ∀ i : Fin S.rounds, ((R.machine t ht).step i.val i.isLt).size+(2*S.fanIn+4)+
            Fintype.card (Shortening.PublicDenseReceipt.Words
              (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level d (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) := by
  obtain ⟨A,a₀,B,b,assemble⟩ := Boundary.epoch_of_nodes S
  obtain ⟨C,p,make⟩ := eventually_epoch_nodes.{u,0} S hm scales
  refine ⟨A,a₀,B,b,C,p,?_⟩
  filter_upwards [make,eventually_offsets S scales,eventually_record_words S scales,
    eventually_ranges S scales (fun _ => 0) (fun _ => 0)] with n compile room records ranges
  intro r hr base hbase P fp bits T start w
  have deep : S.floor+1+S.drop*T ≤ start := (room r hr).1
  choose node nodeRun nodeCost using fun (t : ℕ) (ht : t<T) =>
    compile r hr t ht (P := Port (fan S) P t) (bits := Adaptive.width bits (fan S) t)
  have build (t : ℕ) (ht : t<T) := by
    let d := offset S start t
    let v := fun j => (before S start t j).sites
    let edges := fun j => (before S start t j).edges
    obtain ⟨level,leaves,runs⟩ := physical d (levels S deep ht).1
    obtain ⟨startFits,endFits⟩ := boundary_fits S ((ranges r hr).2 t ht)
    exact assemble deep ht level leaves runs (boundaryShape S start) (boundaryBudget S base)
      v edges (innerCap S base t) w rfl rfl rfl startFits endFits (inner_zero S base t).symm.le
      (boundary_next S base t).le P bits (node t ht) (fun _ => (2*n*r)^2) (nodeRun t ht)
      (fun i => transfer_width (X := Cube D → Deck (S.level d i.val+1))
        (records r hr base hbase t ht i.val i.isLt.le)) (inner_next S base t)
  choose atLevel costs using build
  let R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w := ⟨node,atLevel⟩
  refine ⟨deep,R,fun t ht => ⟨(costs t ht).1,(costs t ht).2,?_⟩⟩
  intro i
  rw [R.node_size]
  exact nodeCost t ht i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRealizedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

set_option maxHeartbeats 1100000 in
/-- Every sufficiently large admissible processor obtains a concrete machine.
Its gate estimate uses the actual measured boundary and source frames supplied
by compilation, and every count pin is charged once at its own node. -/
theorem eventually_realized_sizes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine ∧
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,source⟩ := eventually_compiled S hm scales physical
  obtain ⟨ω,hω,work⟩ := Machine.eventually_machine_history S A a₀ B b J j Q scales
  refine ⟨A,a₀,B,b,J,j,ω,hω,?_⟩
  filter_upwards [source,work] with n comp bound
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base small P bits
  refine ⟨deep,R,?_⟩
  let w := 60*logWidth r n
  have localSize : Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine := by
    constructor
    · exact fun t ht => (raw t ht).1
    · exact fun t ht => (raw t ht).2.1
    · intro t ht i hi
      exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
    · intro t ht i hi
      let z : Fin S.rounds := ⟨i,hi⟩
      have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
        (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
        (fun _ => w) z)).symm
      exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 z))
  refine ⟨localSize,?_⟩
  intro σ inst f hf
  exact bound r hr room deep P bits (Boundary.Pins S start (boundaryShape S start) w)
    (fun t => S.source.StatePins S.last (S.high (offset S start t))
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges) w)
    (Boundary.Good (S:=S) (start:=start) (shape:=boundaryShape S start) (bits:=bits) (w:=w) (boundaryBudget S base))
    R.machine localSize f hf

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedSeedRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

omit [NeZero D] in
/-- The coordinate enumeration used by the seed's wired grid chooses exactly the
same rounded starting level as the physical cube-valued program. -/
theorem initialDepth_fin (n r : ℕ) :
    CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r n = CoverScale.initialDepth (Cube D) r n := by
  simp only [CoverScale.initialDepth,CoverScale.sites,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]

/-- A one-unit shift in the expanded seed budget fits within the larger
square-root allowance of the selector recurrence. -/
theorem eventually_shifted_fifth :
    ∀ᶠ n : ℕ in atTop, ∀ base : ℕ, base ≤ TeamScales.width n (1/5:ℝ) → 1+base ≤ TeamScales.width n (1/2:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,eventually_rpow_gap (by norm_num : (1/5:ℝ)<1/2) 2] with n hn gap
  intro base hbase
  apply Nat.le_floor
  have one := Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (0:ℝ)≤1/5)
  have small : (base:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (by exact_mod_cast hbase : (base:ℝ) ≤ (TeamScales.width n (1/5:ℝ):ℝ)).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  push_cast
  linarith

/-- All calibrated count words fit starting from the concrete one-copy
channel and immutable padded descriptor. The fixed coefficient covers the
finite-direction catalog and the source's native record counts. -/
theorem eventually_seed_record_words {a x : ℕ} (s : EpochScales S a x) (headerFactor A : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let q := Fintype.card (Cube D)
      let degree := Fintype.card (DeckGrid.Direction q)
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let H := DeckGrid.seedChannelWidth n r q depth
      let dB := DeckGrid.seedDescriptionWidth n r q depth (headerFactor*logWidth r n)
        (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r q depth degree))
      ∀ base : ℕ, base ≤ A*width n (s.α:ℝ)*(1+H+dB) →
        1+base ≤ TeamScales.width n (1/2:ℝ) ∧
        ∀ t < epochs s.τ n, ∀ j ≤ S.rounds, Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) j+1)) *
          innerCap S base t j ≤ (2*n*r)^2 := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α : 0<(s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ : 0<(s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have copies := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have one : (s.τ:ℝ)*Real.logb 2 (1:ℕ) ≤ (s.α:ℝ)/10 := by simp; positivity
  obtain ⟨ω,hω,seed⟩ := DeckGrid.eventually_seed_sewn_caps α s.alpha_small τ s.tau_small
    (epochCopies_pos S) (C := 1) (by decide) (copies.trans (by linarith)) one q
    (Fintype.card (DeckGrid.Direction q)) headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [seed,eventually_shifted_fifth,eventually_record_words S s] with n caps room words
  intro r hr hrmax q' degree start depth H dB base hbase
  have hstart : 1 ≤ start := Nat.succ_pos _
  have level : depth+1 = CoverScale.initialDepth (Fin q) r n := by
    rw [initialDepth_fin (D := D)]
    change start-1+1=start
    omega
  have baseFit := (caps r hr hrmax depth level 0 base (Nat.zero_le _) hbase).2.2
  exact ⟨room base baseFit,words r hr base (room base baseFit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySeedWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

set_option maxHeartbeats 800000 in
/-- The chosen one-copy descriptor, repeated width and all tile addresses fit
before the verifier's private witness is supplied. -/
theorem eventually_initial_words {a x : ℕ} (scales : EpochScales S a x) (headerFactor : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n scales.α
      1+initialMass (D:=D) n r d copies headerFactor ≤ TeamScales.width n (1/2:ℝ) ∧
      GridHosts.tileCount axes d ≤ 2^(60*logWidth r n) ∧
      copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n) := by
  let A := DeckGrid.seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  obtain ⟨v,hv,record⟩ := eventually_seed_record_words S scales headerFactor A
  refine ⟨v,hv,?_⟩
  filter_upwards [record,eventually_offsets S scales,eventually_ge_atTop 1] with n haveBase offset hn
  intro r hr room gridDepth count
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  let H := DeckGrid.seedChannelWidth n r axes d
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have copies_pos : 1≤copies := Nat.le_floor (by simpa using Real.one_le_rpow hn' (by exact_mod_cast scales.alpha_pos.le))
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have hmass : base ≤ A*copies*(1+H+dB) := (DeckGrid.baseMass_scale n r axes d degree copies dB copies_pos).2
  have hbase := (haveBase r hr room base hmass).1
  have ufit : 2*n*r ≤ 2^(60*logWidth r n) :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (by rw [←public_logWidth]; omega))
  have vtiles : GridHosts.tileCount axes d = CoverScale.sites (Cube D) start := by
    rw [←depth_eq]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have vr := (offset r hr).2
  have nn : (n:ℝ)^(9/10:ℝ) ≤ n := by simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ)≤1)
  have vn : CoverScale.sites (Cube D) start ≤ r*n := by exact_mod_cast vr.trans (mul_le_mul_of_nonneg_left nn (by positivity))
  have hwidth : TeamScales.width n (1/2:ℝ) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ)≤1))
  have hH : copies*H ≤ base := by
    have vH := Nat.le_mul_of_pos_left H (show 1 ≤ 2*degree+1 by omega)
    change copies*H ≤ DeckGrid.baseMass degree cap H copies dB
    unfold DeckGrid.baseMass
    exact (Nat.mul_le_mul_left copies (vH.trans (Nat.le_add_left ..))).trans (Nat.le_add_left ..)
  have nfit : n≤2*n*r := by nlinarith only [Nat.mul_le_mul_left n hr]
  exact ⟨hbase,vtiles.le.trans (vn.trans ((show r*n≤2*n*r by nlinarith only [Nat.zero_le (r*n)]).trans ufit)),
    (Nat.lt_of_le_of_lt hH (by omega : base<1+base)).trans_le (hbase.trans (hwidth.trans (nfit.trans ufit)))⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySeedPlan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem reductionHelper2d73d9fb4bc7 (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,realized⟩ := eventually_realized_sizes S hm scales physical Q
  obtain ⟨v,hv,words⟩ := eventually_initial_words S scales headerFactor
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [realized,words,eventually_ge_atTop 1] with n haveR fit hn
  intro r hr room
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let T := epochs scales.τ n
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have stretch (i : ℝ) (hi : min u v ≤ i) : (r:ℝ)≤2^((n:ℝ)^i) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) hi))
  obtain ⟨hbase,tiles,edges⟩ := fit r hr (stretch v (min_le_right ..))
  let bits := fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
  obtain ⟨deep,R,localSize,budget⟩ := haveR r hr (stretch u (min_le_left ..)) base hbase _ bits
  have machine : ∃ h : S.floor+1+S.drop*T ≤ d+1,
      ∃ C : Compiled bits h (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j C.machine ∧ WithinHistoryBudget S (r:=r) (n:=n) bits h base Q C := by
    rw [depth_eq]
    exact ⟨deep,R,localSize,budget⟩
  obtain ⟨h,C,localC,hC⟩ := machine
  exact ⟨⟨h,C,tiles,edges,hC⟩,localC⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.PackedHistoryCircuit
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized
open OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule
open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SiteSchedule e)
theorem solution (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  first
  | exact @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.reductionHelper2d73d9fb4bc7
  | apply OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.reductionHelper2d73d9fb4bc7 <;> assumption
end
