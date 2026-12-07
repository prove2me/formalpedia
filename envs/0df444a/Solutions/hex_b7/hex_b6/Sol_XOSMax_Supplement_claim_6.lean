-- Prove2me | solution 1 for XOSMax.Supplement.claim_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:50:21.653824+00:00
-- url     : https://prove2.me/submissions/674867c4-0241-47d1-ae09-c0539d62389e

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_de.hex_2d.Def_XOSMax_Supplement_alg1

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Claim 6.** A best subset of size at most `⌈1/ε⌉`, as returned by Algorithm 1, is a
`max(1, εn)`-maximizer (Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3,
Claim 6 and its proof, pp.3–4).

**Formalization Note** The paper defines an `α`-maximizer only for `α ≥ 1`. When `εn < 1`,
`⌈1/ε⌉ ≥ n`, so Algorithm 1 checks every subset and is exact; `max 1 (εn)` records that boundary
case. `alg1 ε L` is the literal enumeration and first-best selection in the displayed algorithm. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (ε : ℝ) (hε : 0 < ε)
    (L : List E) (hL : L.Nodup) (hLV : L.toFinset = Finset.univ)
    (f : Finset E → ℝ) (hXOS : ∃ k : ℕ, IsKXOS k f)
    (hpos : ∀ v : E, 0 < f {v}) :
    IsMaximizerApprox Finset.univ (max 1 (ε * Fintype.card E)) f (run f (alg1 ε L)).1 := by
      have hres : (run f (alg1 ε L)).1 = (match (run f ((L.toFinset.powerset.filter fun X => X.card ≤ Nat.ceil (1 / ε)).toList.foldlM alg1Consider none)).1 with
          | none => ∅
          | some (X, _) => X) := by
        simp only [alg1, bind_eq_bind, run_bind]
        split <;> simp_all
      have hstep : ∀ (inc : Option (Finset E × ℝ)) (X : Finset E),
          (run f (alg1Consider inc X)).1 = (match inc with
            | none => some (X, f X)
            | some (Y, b) => if b < f X then some (X, f X) else some (Y, b)) := by
        intro inc X
        rcases inc with _ | ⟨Y, b⟩
        · simp [alg1Consider, run, tick, ask, OracleProg.bind]
        · simp only [alg1Consider, tick, ask, bind_eq_bind, pure_eq_ret]
          simp only [OracleProg.bind, run]
          split_ifs <;> simp [run]
      set c : ℕ := Nat.ceil (1 / ε) with hc
      have hc1 : 1 ≤ c := by
        rw [hc, Nat.one_le_ceil_iff]; positivity
      have hcε : 1 ≤ ε * (c : ℝ) := by
        have : 1 / ε ≤ (c : ℝ) := Nat.le_ceil _
        rw [div_le_iff₀ hε] at this; linarith
      have key : ∀ (l : List (Finset E)) (inc : Option (Finset E × ℝ)), (∀ X ∈ l, X.card ≤ c) →
          (∀ Y b, inc = some (Y, b) → b = f Y ∧ Y.card ≤ c) →
          (∀ Y b, (run f (l.foldlM alg1Consider inc)).1 = some (Y, b) → b = f Y ∧ Y.card ≤ c) ∧
          (∀ Y b, inc = some (Y, b) → ∃ Y' b', (run f (l.foldlM alg1Consider inc)).1 = some (Y', b') ∧ b ≤ b') ∧
          (∀ X ∈ l, ∃ Y' b', (run f (l.foldlM alg1Consider inc)).1 = some (Y', b') ∧ f X ≤ b') := by
        intro l
        induction l with
        | nil =>
          intro inc _ hinc
          simp only [List.foldlM_nil, pure_eq_ret, run]
          refine ⟨hinc, fun Y b h => ⟨Y, b, h, le_rfl⟩, by simp⟩
        | cons a l ih =>
          intro inc hl hinc
          have hrw : (run f ((a :: l).foldlM alg1Consider inc)).1
              = (run f (l.foldlM alg1Consider (run f (alg1Consider inc a)).1)).1 := by
            simp [List.foldlM_cons, run_bind]
          rw [hrw]
          set inc' := (run f (alg1Consider inc a)).1 with hinc'
          have hval : ∀ Y b, inc' = some (Y, b) → b = f Y ∧ Y.card ≤ c := by
            intro Y b h
            rw [hinc', hstep] at h
            rcases inc with _ | ⟨Y0, b0⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨rfl, hl a (by simp)⟩
            · simp only at h
              split_ifs at h with hlt
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨rfl, hl a (by simp)⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact hinc _ _ rfl
          have hdom : (∃ Y b, inc' = some (Y, b) ∧ f a ≤ b) ∧
              (∀ Y b, inc = some (Y, b) → ∃ Y' b', inc' = some (Y', b') ∧ b ≤ b') := by
            rw [hinc', hstep]
            rcases inc with _ | ⟨Y0, b0⟩
            · simp
            · simp only
              split_ifs with hlt
              · refine ⟨⟨a, f a, rfl, le_rfl⟩, ?_⟩
                intro Y b h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨a, f a, rfl, hlt.le⟩
              · refine ⟨⟨Y0, b0, rfl, not_lt.mp hlt⟩, ?_⟩
                intro Y b h
                exact ⟨Y0, b0, rfl, by simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.2]⟩
          obtain ⟨h1, h2, h3⟩ := ih inc' (fun X hX => hl X (by simp [hX])) hval
          refine ⟨h1, ?_, ?_⟩
          · intro Y b h
            obtain ⟨Y', b', h', hle⟩ := hdom.2 Y b h
            obtain ⟨Y'', b'', h'', hle'⟩ := h2 Y' b' h'
            exact ⟨Y'', b'', h'', hle.trans hle'⟩
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX
            · obtain ⟨Y', b', h', hle⟩ := hdom.1
              obtain ⟨Y'', b'', h'', hle'⟩ := h2 Y' b' h'
              exact ⟨Y'', b'', h'', hle.trans hle'⟩
            · exact h3 X hX
      set cand := (L.toFinset.powerset.filter fun X => X.card ≤ c) with hcand
      have hmemc : ∀ X : Finset E, X ∈ cand.toList ↔ X.card ≤ c := by
        intro X; simp [hcand, hLV]
      obtain ⟨k1, k2, k3⟩ := key cand.toList none (fun X hX => (hmemc X).1 hX) (by simp)
      obtain ⟨Y, b, hYb, -⟩ := k3 ∅ ((hmemc ∅).2 (by simp))
      obtain ⟨hbY, hYc⟩ := k1 Y b hYb
      have hYeq : (run f (alg1 ε L)).1 = Y := by rw [hres, hYb]
      rw [hYeq]
      have hbest : ∀ X : Finset E, X.card ≤ c → f X ≤ f Y := by
        intro X hX
        obtain ⟨Y', b', h', hle⟩ := k3 X ((hmemc X).2 hX)
        rw [hYb] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rw [← hbY]; exact hle
      -- XOS facts
      obtain ⟨k, w, hw⟩ := hXOS
      have hf0 : f ∅ = 0 := by
        obtain ⟨i, hi⟩ := (hw ∅).1
        rw [← hi]; simp
      have hY0 : 0 ≤ f Y := hf0 ▸ hbest ∅ (by simp)
      -- averaging lemma
      have avg : ∀ (g : E → ℝ) (m : ℕ) (X : Finset E), X.card = c + m →
          ∃ S ⊆ X, S.card = c ∧ (c : ℝ) * ∑ v ∈ X, g v ≤ (X.card : ℝ) * ∑ v ∈ S, g v := by
        intro g m
        induction m with
        | zero =>
          intro X hX
          refine ⟨X, subset_rfl, by simpa using hX, ?_⟩
          rw [hX]; simp
        | succ m ih =>
          intro X hX
          have hne : X.Nonempty := by
            rw [← Finset.card_pos]; omega
          obtain ⟨u, hu, hmin⟩ := X.exists_min_image g hne
          have hcard' : (X.erase u).card = c + m := by
            rw [Finset.card_erase_of_mem hu]; omega
          obtain ⟨S, hS, hSc, hineq⟩ := ih (X.erase u) hcard'
          refine ⟨S, hS.trans (Finset.erase_subset _ _), hSc, ?_⟩
          have hsum : ∑ v ∈ X, g v = ∑ v ∈ X.erase u, g v + g u := (Finset.sum_erase_add _ _ hu).symm
          have hlow : ((X.erase u).card : ℝ) * g u ≤ ∑ v ∈ X.erase u, g v := by
            have := Finset.card_nsmul_le_sum (X.erase u) g (g u)
              (fun v hv => hmin v (Finset.mem_of_mem_erase hv))
            simpa [nsmul_eq_mul] using this
          rw [hcard'] at hineq hlow
          rw [hX, hsum]
          push_cast at hineq hlow ⊢
          have hpos' : (0 : ℝ) < (c : ℝ) + m := by
            have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
            positivity
          have hc0 : (0 : ℝ) ≤ c := by positivity
          have : ((c : ℝ) + m) * ((c : ℝ) * (∑ v ∈ X.erase u, g v + g u)) ≤
              ((c : ℝ) + m) * (((c : ℝ) + m + 1) * ∑ v ∈ S, g v) := by
            have e1 : ((c : ℝ) + m) * ((c : ℝ) * (∑ v ∈ X.erase u, g v + g u)) =
                ((c : ℝ) + m) * (c * ∑ v ∈ X.erase u, g v) + c * (((c : ℝ) + m) * g u) := by ring
            rw [e1]
            have := mul_le_mul_of_nonneg_left hlow hc0
            nlinarith
          have e : (c:ℝ) + ((m:ℝ)+1) = c + m + 1 := by ring
          rw [e]
          exact le_of_mul_le_mul_left this hpos'
      refine ⟨Finset.subset_univ _, ?_⟩
      intro X _
      set α := max 1 (ε * (Fintype.card E : ℝ)) with hα
      have hα1 : 1 ≤ α := le_max_left _ _
      have hαpos : 0 < α := by linarith
      have hαn : ε * (Fintype.card E : ℝ) ≤ α := le_max_right _ _
      rcases le_or_gt (f X) 0 with hXn | hXp
      · have : 1 / α * f X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hXn
        linarith
      rw [one_div, inv_mul_le_iff₀ hαpos]
      rcases le_or_gt X.card c with hXc | hXc
      · have := hbest X hXc
        nlinarith
      · obtain ⟨i, hi⟩ := (hw X).1
        obtain ⟨S, hSX, hSc, hineq⟩ := avg (w i) (X.card - c) X (by omega)
        have hSY : ∑ v ∈ S, w i v ≤ f Y := by
          have h1 : ∑ v ∈ S, w i v ≤ f S := (hw S).2 ⟨i, rfl⟩
          exact h1.trans (hbest S hSc.le)
        simp only at hi
        rw [hi] at hineq
        have hXn : (X.card : ℝ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ X
        have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
        -- c fX ≤ |X| fS ≤ |X| fY ≤ ε n c fY ≤ α c fY
        have h2 : (c : ℝ) * f X ≤ (X.card : ℝ) * f Y :=
          hineq.trans (mul_le_mul_of_nonneg_left hSY (Nat.cast_nonneg _))
        have h3 : (X.card : ℝ) ≤ α * c := by
          calc (X.card : ℝ) ≤ Fintype.card E := hXn
            _ ≤ (ε * c) * Fintype.card E := le_mul_of_one_le_left (by positivity) hcε
            _ = (ε * Fintype.card E) * c := by ring
            _ ≤ α * c := mul_le_mul_of_nonneg_right hαn hcpos.le
        have h4 : (c : ℝ) * f X ≤ c * (α * f Y) := by
          calc (c : ℝ) * f X ≤ (X.card : ℝ) * f Y := h2
            _ ≤ (α * c) * f Y := mul_le_mul_of_nonneg_right h3 hY0
            _ = c * (α * f Y) := by ring
        exact le_of_mul_le_mul_left h4 hcpos
