-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_ec1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:08:27.519484+00:00
-- url     : https://prove2.me/submissions/56f7e7fe-846d-4d03-9460-748175a67158

import Mathlib
import Definitions.hex_5d.hex_99.Def_TwoStageMatch_Algorithm1

namespace TwoStageMatch.Supplement

/-- **Theorem EC.1** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.ec8; proof pp.ec8–ec9). Fix
two arbitrary differentiable, monotone increasing and strictly convex functions `ĝ(·)` and `g(·)`.
If `{x*_{ij}}` is an optimal solution in the convex program `𝒫^g` with function `ĝ(·)`,
`{x*_{ij}}` is also an optimal solution in the convex program `𝒫^g` with function `g(·)`.

Stated on every instance whose supply weights are all positive.

**Formalization Note.** `𝒫^g` and its optimal solutions are the published
`TwoStageMatch.objective` / `IsOptimal`. The program divides by `w_j`, so the instance has
`w_j > 0` for all `j`. -/
theorem theorem_ec1_p2o_stage3 {D₁ D₂ S : Type*} [Fintype D₁] [Fintype S] (I : Instance D₁ D₂ S)
    (hw : ∀ j, 0 < I.w j) (ĝ g : ℝ → ℝ)
    (hĝd : Differentiable ℝ ĝ) (hĝm : Monotone ĝ) (hĝc : StrictConvexOn ℝ Set.univ ĝ)
    (hgd : Differentiable ℝ g) (hgm : Monotone g) (hgc : StrictConvexOn ℝ Set.univ g)
    (x : D₁ → S → ℝ) (hx : IsOptimal I ĝ x) : IsOptimal I g x := by
      classical
      obtain ⟨hxf, hxmin⟩ := hx
      obtain ⟨hx0, hxE, hxr, hxc⟩ := hxf
      set s : S → ℝ := fun j => ∑ i, x i j with hs_def
      set u : S → ℝ := fun j => I.w j * (1 - s j) with hu_def
      set R : S → S → Prop := fun j j' => ∃ i, I.E (Sum.inl i) j ∧ 0 < x i j' with hR_def
      -- strict monotonicity of ĝ
      have hĝsm : StrictMono ĝ := by
        intro a b hab
        rcases lt_or_eq_of_le (hĝm hab.le) with h | h
        · exact h
        · exfalso
          have := hĝc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
            (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
          have hm : ĝ a ≤ ĝ ((1/2 : ℝ) • a + (1/2 : ℝ) • b) := hĝm (by simp [smul_eq_mul]; linarith)
          simp only [smul_eq_mul] at this hm
          rw [← h] at this
          linarith
      -- chain lemma
      have hchain : ∀ k j, Relation.ReflTransGen R k j → ∃ δ : D₁ → S → ℝ,
          (∀ i, ∑ j', δ i j' = 0) ∧
          (∀ j', ∑ i, δ i j' = (if j' = k then 1 else 0) - (if j' = j then 1 else 0)) ∧
          (∀ i j', ¬ I.E (Sum.inl i) j' → δ i j' = 0) ∧
          (∀ i j', δ i j' < 0 → 0 < x i j') := by
        intro k j h
        induction h with
        | refl => exact ⟨fun _ _ => 0, by simp, by simp, by simp, by simp⟩
        | @tail b c _ hbc ih =>
          obtain ⟨δ, h1, h2, h3, h4⟩ := ih
          obtain ⟨i, hEi, hxi⟩ := hbc
          refine ⟨fun a t => δ a t + (if a = i ∧ t = b then 1 else 0) - (if a = i ∧ t = c then 1 else 0),
            ?_, ?_, ?_, ?_⟩
          · intro a
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
            by_cases ha : a = i <;> simp [ha]
          · intro t
            have hind : ∀ t b : S, ∑ a, (if a = i ∧ t = b then (1:ℝ) else 0) = if t = b then 1 else 0 := by
              intro t b
              by_cases htb : t = b <;> simp [htb]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, hind]
            by_cases hb : t = b <;> by_cases hc : t = c <;> simp [hb, hc]
          · intro a t ht
            have hb : ¬ (a = i ∧ t = b) := by rintro ⟨rfl, rfl⟩; exact ht hEi
            have hc : ¬ (a = i ∧ t = c) := by
              rintro ⟨rfl, rfl⟩; exact ht (by_contra fun hn => (lt_irrefl _ ((hxE _ _ hn) ▸ hxi)))
            simp [hb, hc, h3 a t ht]
          · intro a t ht
            by_cases hc : a = i ∧ t = c
            · obtain ⟨rfl, rfl⟩ := hc; exact hxi
            · apply h4
              simp only [hc, if_false, sub_zero] at ht
              have : (0:ℝ) ≤ if a = i ∧ t = b then 1 else 0 := by split_ifs <;> norm_num
              linarith
      have hpos : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
      have hcont : ∀ a b : ℝ, 0 < a → ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < a + ε * b := by
        intro a b ha
        have : Filter.Tendsto (fun ε : ℝ => a + ε * b) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (a + 0 * b)) :=
          ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at this
        exact this.eventually (lt_mem_nhds ha)
      have hfeas : ∀ δ : D₁ → S → ℝ, (∀ i j', ¬ I.E (Sum.inl i) j' → δ i j' = 0) →
          (∀ i j', δ i j' < 0 → 0 < x i j') → (∀ i, 0 < ∑ j', δ i j' → ∑ j', x i j' < 1) →
          (∀ j', 0 < ∑ i, δ i j' → s j' < 1) → ∀ P : ℝ → Prop,
          (∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), P ε) →
          ∃ ε > 0, P ε ∧ IsFeasible I (fun i j' => x i j' + ε * δ i j') := by
        intro δ hE hneg hrow hcol P hP
        have h1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i j', 0 ≤ x i j' + ε * δ i j' := by
          rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j'
          by_cases hd : δ i j' < 0
          · exact (hcont _ _ (hneg i j' hd)).mono fun ε h => h.le
          · exact hpos.mono fun ε h => add_nonneg (hx0 i j') (mul_nonneg h.le (not_lt.mp hd))
        have h2 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i, ∑ j', (x i j' + ε * δ i j') ≤ 1 := by
          rw [Filter.eventually_all]; intro i
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          by_cases hd : 0 < ∑ j', δ i j'
          · have := hcont (1 - ∑ j', x i j') (-(∑ j', δ i j')) (by linarith [hrow i hd])
            exact this.mono fun ε h => by linarith
          · exact hpos.mono fun ε h => by nlinarith [hxr i]
        have h3 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ j', ∑ i, (x i j' + ε * δ i j') ≤ 1 := by
          rw [Filter.eventually_all]; intro j'
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          by_cases hd : 0 < ∑ i, δ i j'
          · have := hcont (1 - ∑ i, x i j') (-(∑ i, δ i j')) (by linarith [hcol j' hd])
            exact this.mono fun ε h => by linarith
          · exact hpos.mono fun ε h => by nlinarith [hxc j']
        obtain ⟨ε, hε, hPε, a, b, c⟩ := (hpos.and (hP.and (h1.and (h2.and h3)))).exists
        refine ⟨ε, hε, hPε, a, ?_, b, c⟩
        intro i j' hn
        simp [hxE i j' hn, hE i j' hn]
      have hA : ∀ k j, s k < 1 → Relation.ReflTransGen R k j → u k ≤ u j := by
        intro k j hk hkj
        by_contra hlt
        push Not at hlt
        have hkj' : k ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
        obtain ⟨δ, h1, h2, h3, h4⟩ := hchain k j hkj
        have hP : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), u j + I.w j * ε < u k - I.w k * ε := by
          have := hcont (u k - u j) (-(I.w k + I.w j)) (by linarith)
          exact this.mono fun ε h => by linarith
        obtain ⟨ε, hε, hPε, hfe⟩ := hfeas δ h3 h4
          (by intro i h; rw [h1 i] at h; exact absurd h (lt_irrefl 0))
          (by
            intro j' h
            rw [h2 j'] at h
            by_cases hj'k : j' = k
            · rw [hj'k]; exact hk
            · simp only [hj'k, if_false] at h
              split_ifs at h <;> linarith) _ hP
        have hle := isMinOn_iff.mp hxmin _ hfe
        unfold objective at hle
        have hcol' : ∀ t, ∑ i, (x i t + ε * δ i t) =
            s t + ε * ((if t = k then 1 else 0) - (if t = j then 1 else 0)) := by
          intro t; rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2]
        have hsx : ∀ t, ∑ i, x i t = s t := fun t => rfl
        simp only [hcol', hsx] at hle
        rw [← sub_nonneg, ← Finset.sum_sub_distrib, Fintype.sum_eq_add k j hkj'] at hle
        · simp only [if_true, hkj', hkj'.symm, if_false] at hle
          simp only [sub_zero, mul_one, zero_sub, mul_neg] at hle
          have ec : I.w k * (1 - (s k + ε)) = u k - I.w k * ε := by rw [hu_def]; ring
          have eb : I.w j * (1 - (s j + -ε)) = u j + I.w j * ε := by rw [hu_def]; ring
          have ee : I.w k * (1 - s k) = u k := rfl
          have ea : I.w j * (1 - s j) = u j := rfl
          rw [ec, eb, ee, ea] at hle
          have hwk := hw k
          have hwj := hw j
          have hab : u j < u j + I.w j * ε := by nlinarith
          have hce : u k - I.w k * ε < u k := by nlinarith
          have s1 := hĝc.slope_strict_mono_adjacent (Set.mem_univ (u j))
            (Set.mem_univ (u k - I.w k * ε)) hab hPε
          have s2 := hĝc.slope_strict_mono_adjacent (Set.mem_univ (u j + I.w j * ε))
            (Set.mem_univ (u k)) hPε hce
          have s3 := s1.trans s2
          rw [show u j + I.w j * ε - u j = I.w j * ε by ring,
            show u k - (u k - I.w k * ε) = I.w k * ε by ring] at s3
          rw [div_lt_div_iff₀ (by positivity) (by positivity)] at s3
          have key : I.w j * I.w k * ε * (1 / I.w k * ĝ (u k - I.w k * ε) - 1 / I.w k * ĝ (u k) +
              (1 / I.w j * ĝ (u j + I.w j * ε) - 1 / I.w j * ĝ (u j))) =
              (ĝ (u j + I.w j * ε) - ĝ (u j)) * (I.w k * ε) - (ĝ (u k) - ĝ (u k - I.w k * ε)) * (I.w j * ε) := by
            field_simp
            ring
          have := mul_nonneg (le_of_lt (mul_pos (mul_pos hwj hwk) hε)) hle
          linarith
        · rintro t ⟨htk, htj⟩
          simp [htk, htj]
      have hB : ∀ k j i, s k < 1 → Relation.ReflTransGen R k j → I.E (Sum.inl i) j →
          ∑ j', x i j' < 1 → False := by
        intro k j i0 hk hkj hE0 hrow0
        obtain ⟨δ0, h1, h2, h3, h4⟩ := hchain k j hkj
        set δ : D₁ → S → ℝ := fun a t => δ0 a t + (if a = i0 ∧ t = j then 1 else 0) with hδ
        have hind : ∀ t : S, ∑ a, (if a = i0 ∧ t = j then (1:ℝ) else 0) = if t = j then 1 else 0 := by
          intro t
          by_cases htb : t = j <;> simp [htb]
        have h2' : ∀ t, ∑ a, δ a t = if t = k then 1 else 0 := by
          intro t
          simp only [hδ, Finset.sum_add_distrib, h2, hind]
          ring
        have h1' : ∀ a, ∑ t, δ a t = if a = i0 then 1 else 0 := by
          intro a
          simp only [hδ, Finset.sum_add_distrib, h1]
          by_cases ha : a = i0 <;> simp [ha]
        obtain ⟨ε, hε, -, hfe⟩ := hfeas δ
          (by
            intro a t ht
            have hb : ¬ (a = i0 ∧ t = j) := by rintro ⟨rfl, rfl⟩; exact ht hE0
            simp [hδ, hb, h3 a t ht])
          (by
            intro a t ht
            apply h4
            have : (0:ℝ) ≤ if a = i0 ∧ t = j then 1 else 0 := by split_ifs <;> norm_num
            simp only [hδ] at ht
            linarith)
          (by
            intro a h
            rw [h1' a] at h
            by_cases ha : a = i0
            · rw [ha]; exact hrow0
            · simp [ha] at h)
          (by
            intro t h
            rw [h2' t] at h
            by_cases ht : t = k
            · rw [ht]; exact hk
            · simp [ht] at h)
          (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
        have hle := isMinOn_iff.mp hxmin _ hfe
        unfold objective at hle
        have hcol' : ∀ t, ∑ i, (x i t + ε * δ i t) = s t + ε * (if t = k then 1 else 0) := by
          intro t; rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2']
        have hsx : ∀ t, ∑ i, x i t = s t := fun t => rfl
        simp only [hcol', hsx] at hle
        rw [← sub_nonneg, ← Finset.sum_sub_distrib, Fintype.sum_eq_single k] at hle
        · simp only [if_true, mul_one] at hle
          have hwk := hw k
          have : ĝ (I.w k * (1 - (s k + ε))) < ĝ (I.w k * (1 - s k)) :=
            hĝsm (by nlinarith)
          have h' : 1 / I.w k * ĝ (I.w k * (1 - (s k + ε))) < 1 / I.w k * ĝ (I.w k * (1 - s k)) :=
            mul_lt_mul_of_pos_left this (by positivity)
          linarith
        · intro t htk
          simp [htk]
      -- facts about g
      set d : S → ℝ := fun j => deriv g (u j) with hd_def
      have hd0 : ∀ j, 0 ≤ d j := fun j => hgm.deriv_nonneg
      have hdmono : ∀ a b, u a ≤ u b → d a ≤ d b := fun a b h =>
        (hgc.convexOn.monotoneOn_deriv (fun x _ => hgd x)) (Set.mem_univ _) (Set.mem_univ _) h
      have htan : ∀ j v, g (u j) + d j * (v - u j) ≤ g v := by
        intro j v
        rcases lt_trichotomy v (u j) with h | h | h
        · have := hgc.convexOn.slope_le_deriv (Set.mem_univ v) (Set.mem_univ (u j)) h (hgd _)
          rw [slope_def_field, div_le_iff₀ (by linarith)] at this
          have : d j * (u j - v) = deriv g (u j) * (u j - v) := rfl
          nlinarith
        · rw [h]; simp
        · have := hgc.convexOn.deriv_le_slope (Set.mem_univ (u j)) (Set.mem_univ v) h (hgd _)
          rw [slope_def_field, le_div_iff₀ (by linarith)] at this
          have : d j * (v - u j) = deriv g (u j) * (v - u j) := rfl
          nlinarith
      -- dual certificate
      set p : S → ℝ := fun j =>
        (Finset.univ.filter (fun k => s k < 1 ∧ Relation.ReflTransGen R k j)).fold max 0 d with hp_def
      set α : D₁ → ℝ := fun i => (Finset.univ.filter (fun j => I.E (Sum.inl i) j)).fold max 0 p
        with hα_def
      set β : S → ℝ := fun j => d j - p j with hβ_def
      have hp0 : ∀ j, 0 ≤ p j := fun j => (Finset.le_fold_max _).mpr (Or.inl le_rfl)
      have hpd : ∀ j, p j ≤ d j := fun j => (Finset.fold_max_le _).mpr ⟨hd0 j, fun k hk => by
        rw [Finset.mem_filter] at hk
        exact hdmono _ _ (hA k j hk.2.1 hk.2.2)⟩
      have hpT : ∀ j, s j < 1 → p j = d j := fun j h => le_antisymm (hpd j)
        ((Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h,
          Relation.ReflTransGen.refl⟩, le_rfl⟩))
      have hpR : ∀ j' j, R j' j → p j' ≤ p j := fun j' j hR => (Finset.fold_max_le _).mpr ⟨hp0 j,
        fun k hk => by
          rw [Finset.mem_filter] at hk
          exact (Finset.le_fold_max _).mpr (Or.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2.1,
            hk.2.2.tail hR⟩, le_rfl⟩)⟩
      have hαp : ∀ i j, I.E (Sum.inl i) j → p j ≤ α i := fun i j hE =>
        (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, le_rfl⟩)
      have hα0 : ∀ i, 0 ≤ α i := fun i => (Finset.le_fold_max _).mpr (Or.inl le_rfl)
      have hαeq : ∀ i j, 0 < x i j → α i = p j := by
        intro i j hxij
        have hEij : I.E (Sum.inl i) j := by
          by_contra hn; rw [hxE i j hn] at hxij; exact lt_irrefl _ hxij
        refine le_antisymm ((Finset.fold_max_le _).mpr ⟨hp0 j, fun j' hj' => ?_⟩) (hαp i j hEij)
        rw [Finset.mem_filter] at hj'
        exact hpR j' j ⟨i, hj'.2, hxij⟩
      have hαpos : ∀ i, 0 < α i → ∑ j, x i j = 1 := by
        intro i h
        rcases (Finset.lt_fold_max _).mp h with h | ⟨j, hj, hpj⟩
        · exact absurd h (lt_irrefl 0)
        rw [Finset.mem_filter] at hj
        rcases (Finset.lt_fold_max _).mp hpj with h | ⟨k, hk, -⟩
        · exact absurd h (lt_irrefl 0)
        rw [Finset.mem_filter] at hk
        by_contra hne
        exact hB k j i hk.2.1 hk.2.2 hj.2 (lt_of_le_of_ne (hxr i) hne)
      have hβ0 : ∀ j, 0 ≤ β j := fun j => by simp only [hβ_def]; linarith [hpd j]
      have hβpos : ∀ j, 0 < β j → s j = 1 := by
        intro j h
        by_contra hne
        have := hpT j (lt_of_le_of_ne (hxc j) hne)
        simp only [hβ_def] at h
        linarith
      -- weak duality
      have hweak : ∀ y : D₁ → S → ℝ, IsFeasible I y →
          ∑ j, d j * ∑ i, y i j ≤ ∑ i, α i + ∑ j, β j := by
        intro y ⟨hy0, hyE, hyr, hyc⟩
        calc ∑ j, d j * ∑ i, y i j = ∑ i, ∑ j, d j * y i j := by
              rw [Finset.sum_comm]; simp [Finset.mul_sum]
          _ ≤ ∑ i, ∑ j, (α i + β j) * y i j := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              by_cases hE : I.E (Sum.inl i) j
              · exact mul_le_mul_of_nonneg_right (by simp only [hβ_def]; linarith [hαp i j hE])
                  (hy0 i j)
              · simp [hyE i j hE]
          _ = ∑ i, α i * ∑ j, y i j + ∑ j, β j * ∑ i, y i j := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              rw [Finset.sum_comm (f := fun i j => β j * y i j)]
          _ ≤ ∑ i, α i + ∑ j, β j := add_le_add
              (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hα0 i) (hyr i))
              (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hβ0 j) (hyc j))
      have hstrong : ∑ j, d j * s j = ∑ i, α i + ∑ j, β j := by
        calc ∑ j, d j * s j = ∑ i, ∑ j, d j * x i j := by
              simp only [hs_def]
              rw [Finset.sum_comm]; simp [Finset.mul_sum]
          _ = ∑ i, ∑ j, (α i + β j) * x i j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rcases eq_or_lt_of_le (hx0 i j) with h | h
              · rw [← h]; simp
              · rw [hαeq i j h]; simp only [hβ_def]; ring
          _ = ∑ i, α i * ∑ j, x i j + ∑ j, β j * s j := by
              simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, hs_def]
              rw [Finset.sum_comm (f := fun i j => β j * x i j)]
          _ = ∑ i, α i + ∑ j, β j := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rcases eq_or_lt_of_le (hα0 i) with h | h
                · rw [← h]; simp
                · rw [hαpos i h, mul_one]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rcases eq_or_lt_of_le (hβ0 j) with h | h
                · rw [← h]; simp
                · rw [hβpos j h, mul_one]
      refine ⟨⟨hx0, hxE, hxr, hxc⟩, isMinOn_iff.mpr fun y hy => ?_⟩
      have hdy := hweak y hy
      unfold objective
      have hterm : ∀ j, 1 / I.w j * g (I.w j * (1 - ∑ i, x i j)) + (d j * s j - d j * ∑ i, y i j) ≤
          1 / I.w j * g (I.w j * (1 - ∑ i, y i j)) := by
        intro j
        have h1 := mul_le_mul_of_nonneg_left (htan j (I.w j * (1 - ∑ i, y i j)))
          (le_of_lt (one_div_pos.mpr (hw j)))
        have hwj := (hw j).ne'
        have h2 : 1 / I.w j * (g (u j) + d j * (I.w j * (1 - ∑ i, y i j) - u j)) =
            1 / I.w j * g (I.w j * (1 - ∑ i, x i j)) + (d j * s j - d j * ∑ i, y i j) := by
          simp only [hu_def, hs_def]
          field_simp
          ring
        linarith
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
      linarith

end TwoStageMatch.Supplement

theorem solution : type_of% @TwoStageMatch.Supplement.theorem_ec1_p2o_stage3 := @TwoStageMatch.Supplement.theorem_ec1_p2o_stage3
