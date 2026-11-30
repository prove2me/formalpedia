-- Prove2me | solution 1 for Formalism.L2.G.Pend.integralW_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:14:16.910409+00:00
-- url     : https://prove2.me/submissions/dc8c7f19-dec0-4c93-8ab1-207e47997e33

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend

theorem aux_dvd (p : ℕ) [hp : Fact p.Prime] (x : WW p) (m : ℕ) (h : ‖wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ m) :
    (p : WW p) ^ m ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx (WittVector.irreducible (k := kb p) p)
  have hu1 : ‖wToC p (u : WW p)‖ = 1 := by
    have h1 : ‖wToC p (u : WW p)‖ ≤ 1 := norm_wFun_le p _
    have h2 : ‖wToC p ((u⁻¹ : (WW p)ˣ) : WW p)‖ ≤ 1 := norm_wFun_le p _
    have h3 : ‖wToC p (u : WW p)‖ * ‖wToC p ((u⁻¹ : (WW p)ˣ) : WW p)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    refine le_antisymm h1 ?_
    calc (1:ℝ) = _ := h3.symm
      _ ≤ ‖wToC p (u : WW p)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := mul_one _
  have hn : ‖wToC p x‖ = ((p : ℝ)⁻¹) ^ n := by
    rw [hu, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hu1, one_mul, norm_p_C]
  rw [hn] at h
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hmn : m ≤ n :=
    (pow_le_pow_iff_right_of_lt_one₀ (inv_pos.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp1)).1 h
  rw [hu]
  exact (pow_dvd_pow _ hmn).mul_left _

theorem aux_norm_dvd (p : ℕ) [hp : Fact p.Prime] (x : WW p) (m : ℕ) (h : (p : WW p) ^ m ∣ x) :
    ‖wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p_C]
  have h1 : ‖wToC p c‖ ≤ 1 := norm_wFun_le p _
  calc ((p:ℝ)⁻¹) ^ m * ‖wToC p c‖ ≤ ((p:ℝ)⁻¹) ^ m * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (r_nonneg p) _)
    _ = _ := mul_one _

theorem aux_closed (p : ℕ) [hp : Fact p.Prime] : IsClosed (Set.range (wToC p)) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hr : (0:ℝ) < (p:ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
  have : ∀ n : ℕ, ∃ x : WW p, ‖y - wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    intro n
    obtain ⟨b, ⟨x, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hy _ (pow_pos hr n)
    rw [dist_eq_norm] at hb
    exact ⟨x, hb.le⟩
  choose f hf using this
  have hc : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (Ideal.span {(p : WW p)} ^ m • ⊤ : Submodule (WW p) (WW p))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    apply aux_dvd
    have e : wToC p (f m - f n) = (y - wToC p (f n)) - (y - wToC p (f m)) := by rw [map_sub]; ring
    rw [e]
    refine nsub p ((hf n).trans ?_) (hf m)
    exact pow_le_pow_of_le_one (r_nonneg p) (r_lt_one p).le hmn
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : WW p)}) (M := WW p) inferInstance hc
  refine ⟨L, ?_⟩
  symm
  apply eq_of_close p
  intro N
  have h1 := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  have h2 := aux_norm_dvd p _ N h1
  have e : y - wToC p L = (y - wToC p (f N)) + wToC p (f N - L) := by rw [map_sub]; ring
  rw [e]
  exact nadd p (hf N) h2

theorem aux_range (p : ℕ) [hp : Fact p.Prime] :
    Set.range (wToC p) = (Formalism.MainNotions.GL3Theta.Wp p : Set ℂ_[p]) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    have teich : ∀ a : kb p, wToC p (WittVector.teichmuller p a) ∈
        Subring.closure {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ζ ^ n = 1} := by
      intro a
      by_cases ha : a = 0
      · rw [ha, WittVector.teichmuller_zero, map_zero]; exact zero_mem _
      apply Subring.subset_closure
      obtain ⟨q, hq, haq⟩ := exists_pow_eq p a
      have h1 : a ^ (q - 1) = 1 := by
        have : a ^ (q - 1) * a = 1 * a := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), haq, one_mul]
        exact mul_right_cancel₀ ha this
      have hfin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.2 ⟨q - 1, by omega, h1⟩
      refine ⟨orderOf a, hfin.orderOf_pos, ?_, ?_⟩
      · refine Nat.Coprime.symm (hp.out.coprime_iff_not_dvd.2 fun hd => ?_)
        obtain ⟨k, hk⟩ := hd
        have h2 : (a ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]
        have h3 : a ^ k = 1 := by
          apply frobenius_inj (kb p) p
          rw [map_one]; exact h2
        have h4 := orderOf_le_of_pow_eq_one (x := a) (n := k) ?_ h3
        · have := hfin.orderOf_pos
          have h5 : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp.out.two_le
          omega
        · have := hfin.orderOf_pos
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
      · rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
    have hS : ∀ n : ℕ, ∃ s : WW p, wToC p s ∈ Formalism.MainNotions.GL3Theta.Wp p ∧ (p : WW p) ^ n ∣ x - s := by
      intro n
      refine ⟨∑ i ∈ Finset.Iic n, WittVector.teichmuller p (((_root_.frobeniusEquiv (kb p) p).symm ^ i) (x.coeff i)) * (p : WW p) ^ i, ?_, ?_⟩
      · rw [map_sum]
        refine sum_mem (fun i _ => ?_)
        rw [map_mul, map_pow, map_natCast]
        refine mul_mem (Subring.le_topologicalClosure _ (teich _)) (pow_mem (natCast_mem _ _) _)
      · exact (pow_dvd_pow _ (Nat.le_succ n)).trans
          (WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n)
    have hcl : IsClosed (Formalism.MainNotions.GL3Theta.Wp p : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _
    apply hcl.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (r_lt_one p)
    obtain ⟨s, hs, hd⟩ := hS n
    refine ⟨wToC p s, hs, ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (aux_norm_dvd p _ n hd).trans_lt hn
  · have : Formalism.MainNotions.GL3Theta.Wp p ≤ (wToC p).range := by
      refine Subring.topologicalClosure_minimal _ ?_ (by rw [RingHom.coe_range]; exact aux_closed p)
      rw [Subring.closure_le]
      rintro ζ ⟨n, hn, hcop, hζ⟩
      have : NeZero n := ⟨hn.ne'⟩
      have : NeZero (n : kb p) := ⟨by
        intro h
        rw [CharP.cast_eq_zero_iff (kb p) p] at h
        exact (hp.out.coprime_iff_not_dvd.1 hcop.symm) h⟩
      obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (kb p) n
      have h1 : IsPrimitiveRoot (WittVector.teichmuller p μ) n :=
        hμ.map_of_injective (f := WittVector.teichmuller p) (fun a b hab => by
          have := congrArg (fun w : WW p => w.coeff 0) hab
          simpa [WittVector.teichmuller_coeff_zero] using this)
      have h2 : IsPrimitiveRoot (wToC p (WittVector.teichmuller p μ)) n :=
        h1.map_of_injective (wToC_injective p)
      obtain ⟨i, _, hi⟩ := h2.eq_pow_of_pow_eq_one hζ
      rw [← hi, ← map_pow]
      exact ⟨_, rfl⟩
    intro y hy
    exact this hy

theorem aux_memW (p : ℕ) [hp : Fact p.Prime] (y : ℂ_[p]) :
    y ∈ Formalism.MainNotions.GL3Theta.Wp p ↔ ∃ x : WW p, wToC p x = y := by
  have := Set.ext_iff.1 (aux_range p) y
  exact this.symm

theorem aux_inWf (p : ℕ) [hp : Fact p.Prime] (x : ℂ_[p]) :
    Formalism.MainNotions.GL3Theta.InWf x ↔ ∃ z : K0 p, k0ToC p z = x := by
  have k0a : ∀ w : WW p, k0ToC p (algebraMap (WW p) (K0 p) w) = wToC p w := fun w =>
    IsFractionRing.lift_algebraMap (wToC_injective p) w
  have hp0 : (p : ℂ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_p_C]
    exact inv_ne_zero (by exact_mod_cast hp.out.ne_zero)
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := (aux_memW p _).1 hk
    refine ⟨algebraMap (WW p) (K0 p) w / (p : K0 p) ^ k, ?_⟩
    rw [map_div₀, map_pow, map_natCast, k0a, hw, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (WW p) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 (WittVector.irreducible (k := kb p) p)
    refine ⟨n, (aux_memW p _).2 ⟨a * ((u⁻¹ : (WW p)ˣ) : WW p), ?_⟩⟩
    have key : (a * ((u⁻¹ : (WW p)ˣ) : WW p)) * b = a * (p : WW p) ^ n := by
      rw [hu]
      calc a * ((u⁻¹ : (WW p)ˣ) : WW p) * ((u : WW p) * (p : WW p) ^ n)
          = a * (((u⁻¹ : (WW p)ˣ) : WW p) * (u : WW p)) * (p : WW p) ^ n := by ring
        _ = _ := by rw [Units.inv_mul, mul_one]
    have k2 := congrArg (wToC p) key
    rw [map_mul (wToC p), map_mul (wToC p) a ((p : WW p) ^ n), map_pow, map_natCast] at k2
    have hbC : wToC p b ≠ 0 := fun h => hb0 (wToC_injective p (h.trans (map_zero _).symm))
    rw [map_div₀, k0a, k0a, mul_div_assoc', eq_div_iff hbC, k2, mul_comm]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
theorem _root_.solution {σ : Type*} (F : MvPowerSeries σ ℂ_[p]) :
    IntegralW F ↔ ∃ b : MvPowerSeries σ (WW p), map (wToC p) b = F  := by
  constructor
  · intro h
    choose z hz using fun n => (aux_memW _ _).1 (h n)
    refine ⟨fun n => z n, ?_⟩
    refine MvPowerSeries.ext (fun n => ?_)
    exact hz n
  · rintro ⟨b, rfl⟩ n
    rw [MvPowerSeries.coeff_map]
    exact (aux_memW _ _).2 ⟨_, rfl⟩

