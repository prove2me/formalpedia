-- Prove2me | solution 1 for TimePriorityAuction.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:28:11.271171+00:00
-- url     : https://prove2.me/submissions/1f39b99a-df00-47db-bcbf-e3b05732260d

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff

set_option autoImplicit false

open TimePriorityAuction Set Filter Topology

private lemma profile {N : ℕ} (hN : 3 ≤ N) (V k : ℝ) (C : ℝ → ℝ) :
    IsSymBaselineNE N V C k ↔ 0 ≤ k ∧ ∀ y : ℝ, 0 ≤ y →
      V * (y / (y + (N - 1 : ℝ) * k)) - C y ≤ V * (k / (k + (N - 1 : ℝ) * k)) - C k := by
  have dev (i : Fin N) (y : ℝ) :
      baselinePayoff N V C i (Function.update (fun _ => k) i y) =
        V * (y / (y + (N - 1 : ℝ) * k)) - C y := by
    unfold baselinePayoff
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have e : ∑ j ∈ Finset.univ.erase i, Function.update (fun _ => k) i y j =
        ∑ _j ∈ Finset.univ.erase i, k := Finset.sum_congr rfl fun j hj =>
          Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [e, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have orig (i : Fin N) : baselinePayoff N V C i (fun _ => k) =
      V * (k / (k + (N - 1 : ℝ) * k)) - C k := by
    simp [baselinePayoff, show k + (N - 1 : ℝ) * k = N * k by ring]
  let i : Fin N := ⟨0, by omega⟩
  constructor
  · intro h
    refine ⟨h.1 i, fun y hy => ?_⟩
    rw [← dev i, ← orig i]
    exact h.2 i y hy
  · rintro ⟨hk,h⟩
    refine ⟨fun _ => hk, fun j y hy => ?_⟩
    rw [dev, orig]
    exact h y hy

private lemma necessary {N : ℕ} (hN : 3 ≤ N) {V k : ℝ} (hV : 0 < V) {C D : ℝ → ℝ}
    (h0 : ContinuousWithinAt C (Ici 0) 0) (hd : ∀ x, 0 < x → HasDerivAt C (D x) x)
    (h : IsSymBaselineNE N V C k) :
    0 < k ∧ k * D k = V * (N - 1 : ℝ) / (N : ℝ)^2 := by
  obtain ⟨hk,hr⟩ := (profile hN V k C).mp h
  have hp : 0 < k := by
    rcases hk.eq_or_lt with rfl | hpos
    · have ht : Tendsto C (𝓝[>] 0) (𝓝 (C 0)) := h0.mono Ioi_subset_Ici_self
      obtain ⟨y,hy,hc⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (ht.eventually (gt_mem_nhds
        (show C 0 < V + C 0 by linarith)))).exists
      change 0 < y at hy
      have := hr y hy.le
      simp [hy.ne'] at this
      linarith
    · exact hpos
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  let a := (N - 1 : ℝ) * k
  have ha : 0 < a := mul_pos (by linarith) hp
  have hm : IsLocalMax (fun y => V * (y / (y+a)) - C y) k := by
    filter_upwards [Ici_mem_nhds hp] with y hy using hr y hy
  have he := hm.hasDerivAt_eq_zero ((((hasDerivAt_id' k).div
    ((hasDerivAt_id' k).add_const a) (add_pos hp ha).ne').const_mul V).sub (hd k hp))
  have hka : k + a = N * k := by unfold a; ring
  rw [hka, sub_eq_zero] at he
  refine ⟨hp, ?_⟩
  rw [← he]
  field_simp

private lemma sufficient {N : ℕ} (hN : 3 ≤ N) {V k d : ℝ} (hV : 0 < V) {C : ℝ → ℝ}
    (hk : 0 < k) (hd : k * d = V * (N - 1 : ℝ) / (N : ℝ)^2)
    (ht : ∀ y : ℝ, 0 ≤ y → d * (y-k) ≤ C y - C k) : IsSymBaselineNE N V C k := by
  refine (profile hN V k C).mpr ⟨hk.le, fun y hy => ?_⟩
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  let a := (N - 1 : ℝ) * k
  have ha : 0 < a := mul_pos (by linarith) hk
  have hya := add_pos_of_nonneg_of_pos hy ha
  have hka : k + a = N * k := by unfold a; ring
  have he : V * (k / (k+a)) + d * (y-k) - V * (y / (y+a)) =
      V * a * (y-k)^2 / ((N*k)^2 * (y+a)) := by
    rw [hka, show d = V * (N - 1 : ℝ) / (N : ℝ)^2 / k from
      (eq_div_iff hk.ne').mpr (by rw [mul_comm, hd])]
    field_simp
    unfold a
    ring
  have hge := he.ge.trans' (by positivity : 0 ≤ V * a * (y-k)^2 / ((N*k)^2 * (y+a)))
  change V * (y / (y+a)) - C y ≤ V * (k / (k+a)) - C k
  linarith [ht y hy]

theorem solution (N : ℕ) (hN : 3 ≤ N) (V : ℝ) (hV : 0 < V) (C : ℝ → ℝ)
    (hC : IsLatencyCost C) :
    (∃! k : ℝ, IsSymBaselineNE N V C k) ∧ ∀ k : ℝ, IsSymBaselineNE N V C k → 0 < k := by
  let D := derivWithin C (Ici 0)
  let b := V * (N - 1 : ℝ) / (N : ℝ)^2
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 0 < b := div_pos (mul_pos hV (by linarith)) (pow_pos (by linarith) _)
  obtain ⟨_,hd,hdd,hm,hcv,_⟩ := hC
  have hmono : MonotoneOn D (Ici 0) := hcv.monotoneOn_derivWithin hd
  have hdpos (x : ℝ) (hx : 0 < x) : 0 < D x := by
    apply lt_of_lt_of_le _ (hcv.slope_le_derivWithin (mem_Ici.mpr le_rfl) hx.le hx (hd x hx.le))
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr (hm (mem_Ici.mpr le_rfl) hx.le hx)) (sub_pos.mpr hx)
  have nec (k : ℝ) (h : IsSymBaselineNE N V C k) : 0 < k ∧ k * D k = b :=
    necessary hN hV (hd.continuousOn 0 (mem_Ici.mpr le_rfl))
      (fun x hx => (hd x hx.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)) h
  let z := 1 + b / D 1
  have hd1 := hdpos 1 one_pos
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hu : b ≤ z * D z := calc
    b = b / D 1 * D 1 := (div_mul_cancel₀ b hd1.ne').symm
    _ ≤ z * D z := mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (hmono (mem_Ici.mpr zero_le_one) hz0 hz) hd1.le hz0
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hz0
    (show ContinuousOn (fun x => x * D x) (Icc 0 z) from
      continuousOn_id.mul (hdd.continuousOn.mono Icc_subset_Ici_self))
    (show b ∈ Icc (0 * D 0) (z * D z) from ⟨by simpa using hb.le,hu⟩)
  change k * D k = b at he
  have hp : 0 < k := hk.1.lt_of_ne fun e => by rw [← e, zero_mul] at he; exact hb.ne he
  have hstrict : StrictMonoOn (fun x => x * D x) (Ioi 0) := by
    intro x hx y hy hxy
    exact (mul_lt_mul_of_pos_right hxy (hdpos x hx)).trans_le
      (mul_le_mul_of_nonneg_left (hmono (mem_Ici.mpr (mem_Ioi.mp hx).le)
        (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy.le) (mem_Ioi.mp hy).le)
  refine ⟨⟨k, sufficient hN hV hp he ?_, fun y hy =>
    hstrict.injOn (nec y hy).1 hp ((nec y hy).2.trans he.symm)⟩, fun y hy => (nec y hy).1⟩
  intro y hy
  rcases lt_trichotomy k y with h | rfl | h
  · have hs := hcv.derivWithin_le_slope hp.le hy h (hd k hp.le)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    exact hs
  · simp
  · have hs := hcv.slope_le_derivWithin hy hp.le h (hd k hp.le)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    unfold D
    linarith
