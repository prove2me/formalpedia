-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_2_indep_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:01:17.383003+00:00
-- url     : https://prove2.me/submissions/d6ec1312-3839-4b27-84dc-042b73fa1af3

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_79.hex_8e.Thm_UnconditionalPebbling_natSum_le_of_le
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single
import Theorems.hex_67.hex_b5.Thm_UnconditionalPebbling_natSum_zero
import Theorems.hex_09.hex_31.Thm_UnconditionalPebbling_pebReach_total_le
import Theorems.hex_fd.hex_fa.Thm_UnconditionalPebbling_prop_4_2_monotone_invariant
import Theorems.hex_6c.hex_9e.Thm_UnconditionalPebbling_prop_4_2_monotone_invariant_step
import Theorems.hex_b7.hex_83.Thm_UnconditionalPebbling_total_of_stackedAt

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    (v0 : Nat) (hv0 : v0 < n) (hv0I : I v0 = true)
    (halpha : 2 ≤ natSum n (fun i => if I i then 1 else 0)) :
    let alpha := natSum n (fun i => if I i then 1 else 0)
    let c0 : Config := fun i => if i = v0 then 2 * alpha + 1 else if I i then 1 else 0
    total n c0 = 3 * alpha ∧ ¬ ∃ c', PebReach G c0 c' ∧ IsStacked n c' := by
  dsimp only
  let alpha := natSum n (fun i => if I i then 1 else 0)
  let c0 : Config := fun i => if i = v0 then 2 * alpha + 1 else if I i then 1 else 0
  have htot : total n c0 = 3 * alpha := by
    unfold total
    have hEq : natSum n c0 =
        natSum n (fun i => (if i = v0 then 2 * alpha else 0) + (if I i then 1 else 0)) := by
      apply natSum_congr; intro i _
      by_cases hiv : i = v0
      · subst hiv; simp [c0, hv0I]
      · simp [c0, hiv]
    rw [hEq, natSum_add, natSum_single n v0 (2 * alpha) hv0]
    omega
  refine ⟨htot, ?_⟩
  rintro ⟨cf, hreach, ⟨z, hzlt, hcz1, hz0⟩⟩
  -- Compute initial invariant `W_I(c0) + 3 * E_I(c0) = 3 * alpha + 0 = 3 * alpha`!
  have hW0 : indepWeight n I c0 = 3 * alpha := by
    have hEq : indepWeight n I c0 = total n c0 := by
      unfold indepWeight total
      apply natSum_congr; intro i _
      by_cases hiv : i = v0
      · subst hiv; simp [c0, hv0I]
      · cases hiI : I i <;> simp [c0, hiv, hiI]
    rw [hEq, htot]
  have hE0 : evenInI n I c0 = 0 := by
    unfold evenInI
    rw [natSum_congr (g := fun _ => 0) (fun i _ => by
      by_cases hiv : i = v0
      · rw [hiv]; simp only [c0, ↓reduceIte, hv0I]
        split
        · rename_i h; omega
        · rfl
      · cases hiI : I i <;> simp [c0, hiv, hiI])]
    exact natSum_zero n
  -- Now split on whether final stack vertex `z` lies in `I` or outside `I`!
  cases hzI : I z
  · -- `z ∉ I`: every vertex in `I` has `cf i = 0` (even!), so `evenInI cf = alpha`, `W_I cf = 2 * cf z ≥ 2`!
    have hEf : evenInI n I cf = alpha := by
      unfold evenInI
      apply natSum_congr; intro i hi
      cases hiI : I i
      · simp
      · have hiz : i ≠ z := fun e => by rw [e, hzI] at hiI; cases hiI
        simp [hz0 i hi hiz]
    have hWf : indepWeight n I cf = 2 * cf z := by
      unfold indepWeight
      rw [natSum_congr (g := fun i => if i = z then 2 * cf z else 0) (fun i hi => by
        by_cases hiz : i = z
        · subst hiz; simp [hzI]
        · simp [hiz, hz0 i hi hiz])]
      exact natSum_single n z (2 * cf z) hzlt
    have hmono := prop_4_2_monotone_invariant I hind hreach
    rw [hW0, hE0, hWf, hEf] at hmono
    omega
  · -- Case `z ∈ I`: combine `W_I + 3 * E_I` monotonicity with a single-step contradiction
    -- on the last move entering `IsStackedAt n _ z`.
    have hnot_init : ¬ IsStackedAt n c0 z := by
      intro hst0
      -- Since `alpha ≥ 2`, there exists `w < n` with `I w = true` and `w ≠ z`, yet `c0 w ≥ 1`!
      have hsum_ge2 : 2 ≤ natSum n (fun i => if I i then 1 else 0) := halpha
      have hex_other : ∃ w, w < n ∧ I w = true ∧ w ≠ z := by
        have hdrop : 1 ≤ natSum n (fun i => if I i = true ∧ i ≠ z then 1 else 0) := by
          have hadd : natSum n (fun i => if I i = true ∧ i ≠ z then 1 else 0) +
              natSum n (fun i => if i = z then 1 else 0) =
              natSum n (fun i => if I i then 1 else 0) := by
            rw [← natSum_add]
            apply natSum_congr; intro i _
            by_cases hiz : i = z
            · subst hiz; simp [hzI]
            · cases hiI : I i <;> simp [hiz]
          rw [natSum_single n z 1 hzlt] at hadd
          omega
        clear hdrop hsum_ge2 hreach hst0
        -- Extract witness constructively from `1 ≤ natSum n f`
        have hex_pos : ∀ k (f : Nat → Nat), 1 ≤ natSum k f → ∃ w, w < k ∧ 1 ≤ f w := by
          intro k f
          induction k with
          | zero => intro h; simp [natSum] at h
          | succ m ihm =>
            intro h; simp only [natSum] at h
            by_cases hfm : 1 ≤ f m
            · exact ⟨m, Nat.lt_succ_self m, hfm⟩
            · obtain ⟨w, hwm, hfw⟩ := ihm (by omega)
              exact ⟨w, Nat.lt_succ_of_lt hwm, hfw⟩
        have hdrop2 : 1 ≤ natSum n (fun i => if I i = true ∧ i ≠ z then 1 else 0) := by
          have hadd : natSum n (fun i => if I i = true ∧ i ≠ z then 1 else 0) +
              natSum n (fun i => if i = z then 1 else 0) =
              natSum n (fun i => if I i then 1 else 0) := by
            rw [← natSum_add]
            apply natSum_congr; intro i _
            by_cases hiz : i = z
            · subst hiz; simp [hzI]
            · cases hiI : I i <;> simp [hiz]
          rw [natSum_single n z 1 hzlt] at hadd
          omega
        obtain ⟨w, hwn, hfw⟩ := hex_pos n _ hdrop2
        by_cases hc : I w = true ∧ w ≠ z
        · exact ⟨w, hwn, hc.1, hc.2⟩
        · simp [hc] at hfw
      obtain ⟨w, hwn, hwI, hwz⟩ := hex_other
      have h0w := hst0.2.2 w hwn hwz
      by_cases hwv : w = v0
      · subst hwv; simp [c0] at h0w
      · simp [c0, hwv, hwI] at h0w
    -- Single-step contradiction: no configuration `c1` with `W_I(c1) + 3 * E_I(c1) ≤ 3 * alpha`
    -- can reach `IsStackedAt n c2 z` (where `z ∈ I`) in one step `hs : PebStep G c1 c2`.
    have hstep_contra : ∀ {c1 c2 : Config}, PebStep G c1 c2 →
        indepWeight n I c1 + 3 * evenInI n I c1 ≤ 3 * alpha →
        IsStackedAt n c2 z → False := by
      intro c1 c2 hs hinv1 hst2
      have hvz : hs.v = z := by
        by_cases hv : hs.v = z
        · exact hv
        · have hc2v : c2 hs.v = 0 := hst2.2.2 hs.v hs.hv hv
          have hm := hs.heq hs.v hs.hv
          have huv_ne : hs.u ≠ hs.v := fun h => G.loopless hs.u (h ▸ hs.hadj)
          simp [moveCfg, huv_ne.symm] at hm; omega
      have huv_ne : hs.u ≠ hs.v := fun h => G.loopless hs.u (h ▸ hs.hadj)
      have huz_ne : hs.u ≠ z := hvz ▸ huv_ne
      have huI : I hs.u = false := hind z hs.u hzlt hs.hu (G.symm hs.u z (hvz ▸ hs.hadj)) hzI
      have hc1_other : ∀ i, i < n → i ≠ hs.u → i ≠ z → c1 i = 0 := by
        intro i hi hiu hiz
        have h0 := hst2.2.2 i hi hiz
        have hm := hs.heq i hi; rw [hvz] at hm
        simp [moveCfg, hiu, hiz] at hm; omega
      have hW_lb : 2 * c1 hs.u + c1 z ≤ indepWeight n I c1 := by
        unfold indepWeight
        have hle : natSum n (fun i => (if i = hs.u then 2 * c1 hs.u else 0) + (if i = z then c1 z else 0)) ≤
            natSum n (fun i => (if I i then 1 else 2) * c1 i) := by
          apply natSum_le_of_le; intro i _
          by_cases hiu : i = hs.u
          · rw [hiu]; simp [huI, huz_ne]
          · by_cases hiz : i = z
            · rw [hiz]; simp [huz_ne.symm, hzI]
            · simp [hiu, hiz]
        rw [natSum_add, natSum_single n hs.u (2 * c1 hs.u) hs.hu, natSum_single n z (c1 z) hzlt] at hle
        exact hle
      have hE_lb : evenInI n I c1 = (alpha - 1) + (if c1 z % 2 = 0 then 1 else 0) := by
        have hadd : natSum n (fun i => if I i = true ∧ i ≠ z then 1 else 0) +
            natSum n (fun i => if i = z then 1 else 0) = alpha := by
          rw [← natSum_add]
          apply natSum_congr; intro i _
          by_cases hiz : i = z
          · rw [hiz]; simp [hzI]
          · cases hiI : I i <;> simp [hiz]
        rw [natSum_single n z 1 hzlt] at hadd
        have hsum_eq : evenInI n I c1 =
            natSum n (fun i => (if I i = true ∧ i ≠ z then 1 else 0) +
              (if i = z then (if c1 z % 2 = 0 then 1 else 0) else 0)) := by
          unfold evenInI
          apply natSum_congr; intro i hi
          by_cases hiz : i = z
          · rw [hiz]; simp [hzI]
          · cases hiI : I i
            · simp [hiz]
            · have hiu : i ≠ hs.u := fun e => by rw [e, huI] at hiI; cases hiI
              simp [hiz, hc1_other i hi hiu hiz]
        rw [hsum_eq, natSum_add, natSum_single n z _ hzlt]; omega
      have hcu2 : 2 ≤ c1 hs.u := hs.hge
      by_cases hpar : c1 z % 2 = 0
      · simp [hpar] at hE_lb; omega
      · have hcz_pos : 1 ≤ c1 z := by omega
        simp [hpar] at hE_lb; omega
    -- Extract the last step entering `IsStackedAt n _ z` constructively.
    have hlast : ∀ {a b : Config}, PebReach G a b →
        indepWeight n I a + 3 * evenInI n I a ≤ 3 * alpha →
        ¬ IsStackedAt n a z → IsStackedAt n b z → False := by
      intro a b hr
      induction hr with
      | refl _ => intro _ hna ha; exact hna ha
      | step hs hrest ih =>
        rename_i c1 c2 c3
        intro hinv1 _ hst3
        have hinv2 := Nat.le_trans (prop_4_2_monotone_invariant_step I hind hs) hinv1
        cases hrest with
        | refl _ => exact hstep_contra hs hinv1 hst3
        | step hs2 hrest2 =>
          have hdec : (∀ i, i < n → i ≠ z → c2 i = 0) ∨ ¬ (∀ i, i < n → i ≠ z → c2 i = 0) := by
            have hdecAll : ∀ k, (∀ i, i < k → i ≠ z → c2 i = 0) ∨ ¬ (∀ i, i < k → i ≠ z → c2 i = 0) := by
              intro k; induction k with
              | zero => left; intro i hi; exact False.elim (Nat.not_lt_zero i hi)
              | succ m ihm =>
                rcases ihm with hyes | hno
                · by_cases hmz : m = z
                  · left; intro i hi hiz
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
                    · exact hyes i hilt hiz
                    · exact False.elim (hiz hmz)
                  · by_cases hm0 : c2 m = 0
                    · left; intro i hi hiz
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
                      · exact hyes i hilt hiz
                      · exact hm0
                    · right; intro hall; exact hm0 (hall m (Nat.lt_succ_self m) hmz)
                · right; intro hall; exact hno (fun i hi hiz => hall i (Nat.lt_succ_of_lt hi) hiz)
            exact hdecAll n
          rcases hdec with hall0 | hnot0
          · have hc2z_pos : 1 ≤ c2 z := by
              have ht23 := pebReach_total_le (PebReach.step hs2 hrest2)
              have ht3 : total n c3 = c3 z := total_of_stackedAt hst3
              have ht2 : total n c2 = c2 z := by
                unfold total
                rw [natSum_congr (g := fun i => if i = z then c2 z else 0) (fun i hi => by
                  by_cases hiz : i = z
                  · rw [hiz]; simp
                  · simp [hiz, hall0 i hi hiz])]
                exact natSum_single n z (c2 z) hzlt
              have hcz3 := hst3.2.1
              omega
            exact hstep_contra hs hinv1 ⟨hzlt, hc2z_pos, hall0⟩
          · exact ih hinv2 (fun hst2 => hnot0 hst2.2.2) hst3
    exact hlast hreach (by rw [hW0, hE0]; exact Nat.le_refl _) hnot_init ⟨hzlt, hcz1, hz0⟩
