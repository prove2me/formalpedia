-- Prove2me | solution 1 for QuantumXY.Sampling.prefix_table
-- status  : ACCEPTED   (prove)
-- author  : @alingalatan
-- created : 2026-12-18T19:40:11.636151+00:00
-- url     : https://prove2.me/submissions/377cf81e-7429-4e41-87ba-1883020edef6

import Definitions.hex_cb.hex_b2.Def_QuantumXYSampling
open MeasureTheory QuantumXY.Sampling

namespace QuantumXY.Sampling
open scoped ENNReal
lemma fair_mass {k : ℕ} (s : Finset (Word k)) :
    (fair k).real (s : Set (Word k)) = (s.card:ℝ) / (2:ℝ)^k := by
  rw [Measure.real, fair, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma word_bounds (K : ℕ) (hK : 0 < K) :
    4*K*Fintype.card α < 2^bits α K ∧ 2^bits α K ≤ 8*K*Fintype.card α := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,?_⟩
  rw [bits,pow_succ]
  have hc : 0 < Fintype.card α := Fintype.card_pos
  have h := Nat.pow_log_le_self 2 (by positivity : 4*K*Fintype.card α ≠ 0)
  linarith

private lemma boundary_gap {N m K j : ℕ} (hK : 0 < K) (hN : 4*K*m < N)
    (f : ℕ → ℚ) (hn : 0 ≤ f j) {x y : ℝ}
    (hx : |(f j : ℝ) - x| ≤ 1/(2*N : ℝ))
    (hy : |(f (j+1) : ℝ) - y| ≤ 1/(2*N : ℝ)) (hxy : 0 ≤ y-x) :
    (prefixBoundary N m f j : ℝ) + (1-1/(K : ℝ)) * (N*(y-x)+2) <
      prefixBoundary N m f (j+1) := by
  let d := N - 4*m
  have hd : 4*m ≤ N := by nlinarith
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he {u v : ℝ} (h : |u-v| ≤ 1/(2*N : ℝ)) : |(d : ℝ)*u-d*v| ≤ 1/2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    have hl : (d : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N (4*m)
    linarith only [(le_div_iff₀ (by positivity)).mp h,
      mul_le_mul_of_nonneg_right hl (abs_nonneg (u-v))]
  have hf : (1-1/(K : ℝ)) * N ≤ d := by
    have hk : (0 : ℝ) < K := by exact_mod_cast hK
    have hs : 4 * (K : ℝ) * m < N := by exact_mod_cast hN
    rw [show d = N - 4*m from rfl, Nat.cast_sub hd]
    push_cast
    field_simp
    linarith
  have hlo := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg d : (0 : ℚ) ≤ d) hn))
  have hhi := (Rat.cast_lt (K := ℝ)).mpr (Nat.lt_floor_add_one ((d : ℚ)*f (j+1)))
  unfold prefixBoundary
  push_cast at hlo hhi ⊢
  linarith only [hlo, hhi, (abs_le.mp (he hx)).2, (abs_le.mp (he hy)).1,
    mul_le_mul_of_nonneg_right hf hxy, show 0 ≤ 1/(K : ℝ) by positivity]

end QuantumXY.Sampling

theorem solution {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) {K : ℕ} (hK : 0 < K)
    (e : Fin (Fintype.card α) ≃ α) (s : ℕ → ℝ) (f : ℕ → ℚ)
    (hs : ∀ i : Fin (Fintype.card α), s (i.val+1) - s i.val = μ.real {e i})
    (h0 : f 0 = 0) (hm : f (Fintype.card α) = 1)
    (hn : ∀ j ≤ Fintype.card α, 0 ≤ f j)
    (hf : ∀ j ≤ Fintype.card α, |(f j : ℝ) - s j| ≤ 1/(2*2^bits α K : ℝ)) :
    let B := prefixBoundary (2^bits α K) (Fintype.card α) f
    ∃ c : Word (bits α K) → α,
      (∀ w i, c w = e i ↔ B i.val ≤ w.val ∧ w.val < B (i.val+1)) ∧
      ∀ u, Covers μ K u → ∀ a,
        (request K u a : ℝ) / 2^bits α K ≤ ((fair (bits α K)).map c).real {a} := by
  let m := Fintype.card α
  let N := 2^bits α K
  let B := prefixBoundary N m f
  have hN : 4*K*m < N := (word_bounds (α := α) K hK).1
  have hB : B m = N := by
    have hd : 4*m ≤ N := by nlinarith
    simp [B, prefixBoundary, m, hm, Nat.add_sub_of_le hd]
  have hg (i : Fin m) :
      (B i.val : ℝ) + (1-1/(K : ℝ)) * (2^bits α K * μ.real {e i}+2) < B (i.val+1) := by
    have h := boundary_gap hK hN f (hn i.val i.isLt.le) (x := s i.val) (y := s (i.val+1))
      (by simpa [N] using hf i.val i.isLt.le) (by simpa [N] using hf (i.val+1) i.isLt)
      (by rw [hs i]; exact measureReal_nonneg)
    rw [hs i, show (N : ℝ) = 2^bits α K by simp [N]] at h
    exact h
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 ≤ 1 - 1/(K : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hk (by linarith))
  have mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : B i ≤ B j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h := hg ⟨j,hj⟩
      have hh : (B j : ℝ) < B (j+1) :=
        lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hq (by positivity))) h
      exact (ih (by omega)).trans (Nat.cast_lt.mp hh).le
  have hp : 0 < m := Fintype.card_pos
  have hex (w : Word (bits α K)) : ∃ j, w.val < B (j+1) :=
    ⟨m-1, by rw [Nat.sub_add_cancel hp,hB]; exact w.isLt⟩
  let index (w : Word (bits α K)) : Fin m :=
    ⟨Nat.find (hex w), (Nat.find_min' (hex w) (m := m-1)
      (by rw [Nat.sub_add_cancel hp,hB]; exact w.isLt)).trans_lt (by omega)⟩
  let c := fun w ↦ e (index w)
  have lookup (w) (i : Fin m) : c w = e i ↔ B i.val ≤ w.val ∧ w.val < B (i.val+1) := by
    rw [show c w = e (index w) from rfl, e.injective.eq_iff, Fin.ext_iff]
    change Nat.find (hex w) = i.val ↔ _
    rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨hi,hl⟩
      refine ⟨?_,hi⟩
      by_cases hz : i.val = 0
      · simp [hz,B,prefixBoundary,h0]
      have h := le_of_not_gt (hl (i.val-1) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at h
    · rintro ⟨hl,hu⟩
      exact ⟨hu,fun j hj ↦ not_lt.mpr ((mono hj i.isLt.le).trans hl)⟩
  refine ⟨c,lookup,?_⟩
  intro u hu a
  obtain ⟨i,rfl⟩ := e.surjective a
  have hle : B i.val + request K u (e i) ≤ B (i.val+1) := by
    rw [← Nat.le_sub_iff_add_le' (mono (Nat.le_succ _) i.isLt), request, Nat.ceil_le,
      Nat.cast_sub (mono (Nat.le_succ _) i.isLt)]
    linarith only [hg i, mul_le_mul_of_nonneg_left (hu (e i)).2 hq]
  have hmax : B (i.val+1) ≤ N := (mono i.isLt le_rfl).trans_eq hB
  let emb : Fin (request K u (e i)) ↪ Word (bits α K) :=
    ⟨fun j ↦ ⟨B i.val+j.val, (Nat.add_lt_add_left j.isLt _).trans_le (hle.trans hmax)⟩,
      fun j k h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  rw [measureReal_def, Measure.map_apply (measurable_of_countable c) (measurableSet_singleton _)]
  have : IsFiniteMeasure (fair (bits α K)) := by
    refine ⟨?_⟩
    rw [fair, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top _ _)
  refine le_trans ?_ (measureReal_mono (μ := fair _) (s₁ := ↑(Finset.univ.map emb)) ?_)
  · rw [fair_mass,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  intro w hw
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hw
  exact (lookup _ i).mpr ⟨Nat.le_add_right _ _, (Nat.add_lt_add_left j.isLt _).trans_le hle⟩
