-- Prove2me | solution 1 for XOSMax.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:51:51.341484+00:00
-- url     : https://prove2.me/submissions/0a024bab-67d9-4227-a531-4d8ec866d2fe

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_4d.hex_60.Def_XOSMax_OracleProg
import Definitions.hex_6f.hex_2d.Def_XOSMax_Supplement_RandomizedProg

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Theorem 2.** For every `ε > 0`, a randomized value-oracle algorithm has expected
approximation ratio `max(1, εn/log n)` and uses `O(n^(1/ε+1) log n)` oracle calls
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 2, p.2).

**Formalization Note** The distribution on programs is chosen before `f`; its expectation is the
paper's definition of randomized approximation. The query bound holds on every random program in
the support and is stated for `n ≥ 2`, where `log n > 0`. The exact small-instance branch is captured
by `max 1`; the constant depends on `ε` only. -/
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (L : List E),
        L.Nodup → L.toFinset = Finset.univ →
        ∃ A : RandomizedProg E (Finset E), ∀ f : Finset E → ℝ,
          (∃ k : ℕ, IsKXOS k f) →
          (∀ X : Finset E, (1 / max 1
              (ε * Fintype.card E / Real.log (Fintype.card E))) * f X ≤ expectedValue A f) ∧
          (2 ≤ Fintype.card E → ∀ p ∈ A.support,
            (queries f p : ℝ) ≤ C * Real.rpow (Fintype.card E) (1 / ε + 1) *
              Real.log (Fintype.card E)) := by
                intro ε hε
                refine ⟨4 / Real.log 2, by positivity, ?_⟩
                intro E _ _ _ L _ _
                obtain ⟨loop, hnil, hcons⟩ : ∃ loop : List (Finset E) → Finset E → ℝ → OracleProg E (Finset E),
                    (∀ B v, loop [] B v = OracleProg.ret B) ∧
                    (∀ Y Ys B v, loop (Y :: Ys) B v =
                      OracleProg.query Y (fun x => if v < x then loop Ys Y x else loop Ys B v)) :=
                  ⟨fun Ys => Ys.foldr (fun Y k B v => OracleProg.query Y
                    (fun x => if v < x then k Y x else k B v)) (fun B _ => OracleProg.ret B),
                    fun _ _ => rfl, fun _ _ _ _ => rfl⟩
                have hloop_q : ∀ (f : Finset E → ℝ) Ys B v, (trace f (loop Ys B v)).length = Ys.length := by
                  intro f Ys
                  induction Ys with
                  | nil => intro B v; rw [hnil]; rfl
                  | cons Y Ys ih =>
                    intro B v
                    rw [hcons]
                    simp only [trace, List.length_cons]
                    split_ifs <;> rw [ih]
                have hloop_v : ∀ (f : Finset E → ℝ) Ys B v, v ≤ f B →
                    v ≤ f (OracleProg.run f (loop Ys B v)).1 ∧
                      ∀ Y ∈ Ys, f Y ≤ f (OracleProg.run f (loop Ys B v)).1 := by
                  intro f Ys
                  induction Ys with
                  | nil => intro B v hv; rw [hnil]; simp [OracleProg.run, hv]
                  | cons Y Ys ih =>
                    intro B v hv
                    rw [hcons]
                    simp only [OracleProg.run]
                    split_ifs with h
                    · obtain ⟨h1, h2⟩ := ih Y (f Y) le_rfl
                      refine ⟨by linarith, ?_⟩
                      intro Z hZ
                      rcases List.mem_cons.1 hZ with rfl | hZ
                      · exact h1
                      · exact h2 Z hZ
                    · obtain ⟨h1, h2⟩ := ih B v hv
                      refine ⟨h1, ?_⟩
                      intro Z hZ
                      rcases List.mem_cons.1 hZ with rfl | hZ
                      · push Not at h; linarith
                      · exact h2 Z hZ
                set n := Fintype.card E with hn_def
                have hn : 0 < n := Fintype.card_pos
                have : NeZero n := ⟨hn.ne'⟩
                obtain ⟨σ⟩ : Nonempty (E ≃ Fin n) := ⟨Fintype.equivFin E⟩
                set r : ℕ := min (⌈Real.log n / ε⌉₊ + 1) n with hr_def
                have hrn : r ≤ n := min_le_right _ _
                obtain ⟨W, hW⟩ : ∃ W : Fin n → Finset E, ∀ s, W s =
                    Finset.univ.filter (fun e => ((σ e - s : Fin n) : ℕ) < r) := ⟨_, fun _ => rfl⟩
                obtain ⟨prog, hprog⟩ : ∃ prog : Fin n → OracleProg E (Finset E), ∀ s, prog s =
                    OracleProg.query ∅ (fun x => loop (W s).powerset.toList ∅ x) := ⟨_, fun _ => rfl⟩
                have hcnt0 : ∑ t : Fin n, (if (t:ℕ) < r then 1 else 0 : ℕ) = r := by
                  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then 1 else 0) n, Finset.sum_boole]
                  have : (Finset.range n).filter (· < r) = Finset.range r := by
                    ext i; simp; omega
                  simp [this]
                have hcntL : ∀ a : Fin n, ∑ s : Fin n, (if ((a - s : Fin n):ℕ) < r then 1 else 0 : ℕ) = r :=
                  fun a => (Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun s => rfl)).trans hcnt0
                have hcntR : ∀ s : Fin n, (W s).card = r := by
                  intro s
                  rw [hW, Finset.card_filter]
                  exact (Fintype.sum_equiv (σ.trans (Equiv.subRight s)) _ _ (fun e => rfl)).trans hcnt0
                let A : RandomizedProg E (Finset E) := PMF.map prog (PMF.uniformOfFintype (Fin n))
                have hE : ∀ g : OracleProg E (Finset E) → ℝ,
                    ∑' p, (A p).toReal * g p = ∑ s, (1 / n : ℝ) * g (prog s) := by
                  classical
                  intro g
                  have h1 : ∀ p, (A p).toReal = ∑ s, if p = prog s then (1 / n : ℝ) else 0 := by
                    intro p
                    simp only [A]
                    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ => by
                      split_ifs <;> simp [PMF.uniformOfFintype_apply, hn.ne'])]
                    refine Finset.sum_congr rfl (fun s _ => ?_)
                    split_ifs <;> simp [PMF.uniformOfFintype_apply, hn_def]
                  simp_rw [h1, Finset.sum_mul]
                  rw [Summable.tsum_finsetSum (fun s _ => ?_)]
                  · refine Finset.sum_congr rfl (fun s _ => ?_)
                    rw [tsum_eq_single (prog s)]
                    · simp
                    · intro p hp; simp [hp]
                  · exact (hasSum_single (prog s) (fun p hp => by simp [hp])).summable
                refine ⟨A, ?_⟩
                rintro f ⟨k, w, hw⟩
                have hf0 : f ∅ = 0 := by
                  obtain ⟨⟨i, hi⟩, _⟩ := hw ∅
                  simpa using hi.symm
                have hV : ∀ s, 0 ≤ f (OracleProg.run f (prog s)).1 ∧
                    ∀ Y ⊆ W s, f Y ≤ f (OracleProg.run f (prog s)).1 := by
                  intro s
                  rw [hprog]
                  simp only [OracleProg.run]
                  obtain ⟨h1, h2⟩ := hloop_v f (W s).powerset.toList ∅ (f ∅) le_rfl
                  exact ⟨hf0 ▸ h1, fun Y hY => h2 Y (by simpa using hY)⟩
                have hratio : 1 / max 1 (ε * n / Real.log n) ≤ (1/n:ℝ) * r := by
                  have hnR : (0:ℝ) < n := by exact_mod_cast hn
                  have hmax1 : 1 ≤ max 1 (ε * n / Real.log n) := le_max_left _ _
                  rcases min_cases (⌈Real.log n / ε⌉₊ + 1) n with ⟨hr1, hr1'⟩ | ⟨hr2, hlt⟩
                  · have hrr : r = ⌈Real.log n / ε⌉₊ + 1 := by rw [hr_def]; exact hr1
                    have hlogpos_or : Real.log n = 0 ∨ 0 < Real.log n := by
                      rcases eq_or_lt_of_le (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)) with h | h
                      · exact Or.inl h.symm
                      · exact Or.inr h
                    rcases hlogpos_or with h0 | hpos
                    · have hn1 : (n:ℝ) = 1 := by
                        rcases Real.log_eq_zero.1 h0 with h | h | h
                        · linarith
                        · exact h
                        · linarith
                      have hn1' : n = 1 := by exact_mod_cast hn1
                      have : r = 1 := by omega
                      rw [this]; simp [hn1]
                    · have hc : Real.log n / ε ≤ ⌈Real.log n / ε⌉₊ := Nat.le_ceil _
                      have hx : 0 < ε * n / Real.log n := by positivity
                      calc 1 / max 1 (ε * n / Real.log n) ≤ 1 / (ε * n / Real.log n) :=
                            one_div_le_one_div_of_le hx (le_max_right _ _)
                        _ = (1 / n) * (Real.log n / ε) := by field_simp
                        _ ≤ (1/n) * r := by rw [hrr]; push_cast; gcongr; linarith
                  · have hrr : r = n := by rw [hr_def]; exact hr2
                    rw [hrr, one_div_mul_cancel hnR.ne']
                    rw [div_le_one (by positivity)]; exact hmax1
                refine ⟨?_, ?_⟩
                · intro X
                  obtain ⟨⟨i, hi⟩, hmax⟩ := hw X
                  simp only at hi
                  have hge : ∀ Y, ∑ v ∈ Y, w i v ≤ f Y := fun Y => (hw Y).2 ⟨i, rfl⟩
                  unfold expectedValue
                  rw [hE]
                  have hsum : ∑ s : Fin n, ∑ v ∈ W s ∩ X, w i v = r * f X := by
                    have : ∀ s, ∑ v ∈ W s ∩ X, w i v =
                        ∑ v ∈ X, ((if ((σ v - s : Fin n):ℕ) < r then 1 else 0 : ℕ) : ℝ) * w i v := by
                      intro s
                      rw [Finset.inter_comm, ← Finset.sum_ite_mem]
                      refine Finset.sum_congr rfl (fun v _ => ?_)
                      have hmem : v ∈ W s ↔ ((σ v - s : Fin n):ℕ) < r := by
                        rw [hW]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      by_cases hvs : ((σ v - s : Fin n):ℕ) < r
                      · rw [if_pos (hmem.2 hvs), if_pos hvs]; simp
                      · rw [if_neg (mt hmem.1 hvs), if_neg hvs]; simp
                    simp_rw [this]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.sum_mul, ← Nat.cast_sum, hcntL]
                    rw [← hi, Finset.mul_sum]
                  have hlow : ∀ s, max 0 (∑ v ∈ W s ∩ X, w i v) ≤ f (OracleProg.run f (prog s)).1 := fun s =>
                    max_le (hV s).1 ((hge _).trans ((hV s).2 _ Finset.inter_subset_left))
                  have hfin : (1 / n : ℝ) * (r * f X) ≤ ∑ s, (1 / n : ℝ) * f (OracleProg.run f (prog s)).1 := by
                    rw [← Finset.mul_sum, ← hsum]
                    gcongr with s
                    exact (le_max_right _ _).trans (hlow s)
                  have hfin0 : 0 ≤ ∑ s, (1 / n : ℝ) * f (OracleProg.run f (prog s)).1 :=
                    Finset.sum_nonneg (fun s _ => mul_nonneg (by positivity) (hV s).1)
                  rcases le_or_gt 0 (f X) with h | h
                  · calc 1 / max 1 (ε * n / Real.log n) * f X ≤ ((1/n:ℝ) * r) * f X := by gcongr
                      _ = (1 / n : ℝ) * (r * f X) := by ring
                      _ ≤ _ := hfin
                  · have : 0 ≤ 1 / max 1 (ε * n / Real.log n) := by positivity
                    nlinarith
                · intro h2 p hp
                  simp only [A] at hp
                  rw [PMF.mem_support_map_iff] at hp
                  obtain ⟨s, _, rfl⟩ := hp
                  have hq : (queries f (prog s) : ℝ) = 1 + 2 ^ r := by
                    rw [hprog]
                    simp only [queries, trace, List.length_cons]
                    rw [hloop_q, Finset.length_toList, Finset.card_powerset, hcntR]
                    push_cast; ring
                  rw [hq]
                  have hnR : (2:ℝ) ≤ n := by exact_mod_cast h2
                  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
                  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
                  have hlog2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
                  have hr : (r:ℝ) ≤ Real.log n / ε + 2 := by
                    have h4 : r ≤ ⌈Real.log n / ε⌉₊ + 1 := min_le_left _ _
                    have h3 : (⌈Real.log n / ε⌉₊ : ℝ) < Real.log n / ε + 1 :=
                      Nat.ceil_lt_add_one (by have := hlog2; positivity)
                    have : (r:ℝ) ≤ ⌈Real.log n / ε⌉₊ + 1 := by exact_mod_cast h4
                    linarith
                  have hP : (1:ℝ) ≤ (n:ℝ) ^ (1/ε) := Real.one_le_rpow (by linarith) (by positivity)
                  have h2r : (2:ℝ) ^ r ≤ 4 * (n:ℝ) ^ (1/ε) := by
                    rw [← Real.rpow_natCast]
                    calc (2:ℝ) ^ (r:ℝ) ≤ 2 ^ (Real.log n / ε + 2) :=
                          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
                      _ = 2 ^ (Real.log n / ε) * 4 := by rw [Real.rpow_add (by norm_num)]; norm_num
                      _ ≤ (n:ℝ) ^ (1/ε) * 4 := by
                        gcongr
                        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
                        apply Real.exp_le_exp.2
                        have : 0 ≤ Real.log n / ε := by have := hlog2; positivity
                        calc Real.log 2 * (Real.log n / ε) ≤ 1 * (Real.log n / ε) := by gcongr
                          _ = Real.log n * (1/ε) := by ring
                      _ = _ := by ring
                  have hsplit : Real.rpow n (1/ε + 1) = (n:ℝ)^(1/ε) * n := by
                    rw [Real.rpow_eq_pow, Real.rpow_add (by linarith), Real.rpow_one]
                  rw [hsplit]
                  have hnl : 2 * Real.log 2 ≤ n * Real.log n := by nlinarith
                  calc (1:ℝ) + 2^r ≤ 8 * (n:ℝ)^(1/ε) := by linarith
                    _ = 4 / Real.log 2 * (n:ℝ)^(1/ε) * (2 * Real.log 2) := by field_simp; ring
                    _ ≤ 4 / Real.log 2 * (n:ℝ)^(1/ε) * (n * Real.log n) := by gcongr
                    _ = _ := by ring
