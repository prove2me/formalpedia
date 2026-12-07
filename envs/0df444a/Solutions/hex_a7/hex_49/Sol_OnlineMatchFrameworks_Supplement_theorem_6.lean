-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:35:54.343599+00:00
-- url     : https://prove2.me/submissions/ba96a8a6-0035-41e7-be56-0acd67c36f74

import Definitions.hex_f2.hex_2c.Def_OnlineMatchFrameworks_Supplement_PatienceRounding
import Definitions.hex_16.hex_cf.Def_OnlineMatchFrameworks_PatienceModels

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 6.** arXiv:1907.03963v6, Theorem 6, p.26: "The online algorithm based on LP (5) is a
1/2-approximation for the star graph probing problem, for an arbitrary patience distribution which is
given explicitly."

**Formalization Note.** `q θ = Pr[patience ≥ θ]`, with `q 1 = 1` (p.23); the instance's survival
function is the published `tailSurvival` of `q`, whose monotonicity is part of `Instance`. Every
antitone nonnegative `q` with `q 1 = 1` gives such an instance, and the support may be infinite. The
benchmark is the optimal star value without knowledge of the patience (Theorem 10 shows that a
clairvoyant cannot be matched). `x` is any optimal solution of LP (5). -/
theorem solution {U : Type*} [Fintype U] [DecidableEq U]
    (G : OnlineMatchFrameworks.Instance U Unit) (q : ℕ → ℝ) (hq1 : q 1 = 1)
    (hS : ∀ l, G.surv () l = OnlineMatchFrameworks.tailSurvival (fun _ => q) () l)
    (x : U → ℕ → ℝ) (hx : IsPatienceOptimal G q x) :
    1 / 2 * G.starOpt Finset.univ () ≤ patienceALG G q x := by
      obtain ⟨hfeas, hopt⟩ := hx
      rcases isEmpty_or_nonempty U with hU | hU
      · have h1 : patienceALG G q x = 0 := by
          unfold patienceALG
          rw [Fintype.card_eq_zero]
          rfl
        have h2 : G.starOpt Finset.univ () ≤ 0 := by
          unfold OnlineMatchFrameworks.Instance.starOpt
          have : Nonempty {l : OnlineMatchFrameworks.Policy U // ∀ u ∈ l.1, u ∈ (Finset.univ : Finset U)} :=
            ⟨⟨⟨[], List.nodup_nil⟩, by simp⟩⟩
          apply ciSup_le
          intro l
          have hl : l.1.1 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun a _ => hU.elim a)
          unfold OnlineMatchFrameworks.Instance.starValue
          rw [hl]
          simp
        rw [h1]; linarith
      obtain ⟨j0⟩ := hU
      -- basic facts on q
      have hqS : ∀ n : ℕ, q (n + 1) = G.surv () (List.replicate n j0) := by
        intro n; rw [hS]; simp [OnlineMatchFrameworks.tailSurvival]
      have hq0 : ∀ θ, 1 ≤ θ → 0 ≤ q θ := by
        intro θ hθ
        obtain ⟨n, rfl⟩ : ∃ n, θ = n + 1 := ⟨θ - 1, by omega⟩
        rw [hqS]; exact G.surv_nonneg _ _
      have hqanti : ∀ θ, 1 ≤ θ → q (θ + 1) ≤ q θ := by
        intro θ hθ
        obtain ⟨n, rfl⟩ : ∃ n, θ = n + 1 := ⟨θ - 1, by omega⟩
        rw [hqS, hqS]
        exact G.surv_mono _ _ _ ((List.replicate_sublist_replicate j0).mpr (by omega))
      have hc0 : ∀ θ, 1 ≤ θ → 0 ≤ q (θ + 1) / q θ := fun θ hθ =>
        div_nonneg (hq0 _ (by omega)) (hq0 _ hθ)
      have hc1 : ∀ θ, 1 ≤ θ → q (θ + 1) / q θ ≤ 1 := fun θ hθ =>
        div_le_one_of_le₀ (hqanti θ hθ) (hq0 _ hθ)
      have hqmul : ∀ θ, 1 ≤ θ → q (θ + 1) / q θ * q θ = q (θ + 1) := by
        intro θ hθ
        by_cases h : q θ = 0
        · have : q (θ + 1) = 0 := le_antisymm (h ▸ hqanti θ hθ) (hq0 _ (by omega))
          rw [h, this]; simp
        · exact div_mul_cancel₀ _ h
      set m := Fintype.card U with hm
      have hstep : ∀ θ, 1 ≤ θ → attemptProb G q x (θ + 1) =
          q (θ + 1) / q θ * (attemptProb G q x θ - ∑ k, G.p k () * x k θ) := by
        intro θ hθ
        obtain ⟨n, rfl⟩ : ∃ n, θ = n + 1 := ⟨θ - 1, by omega⟩
        rfl
      -- per-item value
      let f : U → ℕ → ℕ → ℝ := fun j n => Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 0)
          (fun _ ih θ => x j θ / attemptProb G q x θ * (G.p j () * G.w j) +
            q (θ + 1) / q θ * (1 - ∑ k, x k θ / attemptProb G q x θ * G.p k () -
              x j θ / attemptProb G q x θ * (1 - G.p j ())) * ih (θ + 1)) n
      have hf0 : ∀ j θ, f j 0 θ = 0 := fun _ _ => rfl
      have hfS : ∀ j n θ, f j (n + 1) θ = x j θ / attemptProb G q x θ * (G.p j () * G.w j) +
            q (θ + 1) / q θ * (1 - ∑ k, x k θ / attemptProb G q x θ * G.p k () -
              x j θ / attemptProb G q x θ * (1 - G.p j ())) * f j n (θ + 1) := fun _ _ _ => rfl
      clear_value f
      -- Lemma A: decomposition
      have hA : ∀ n θ (B : Finset U), patienceRoundingFrom G q x n θ B =
          ∑ k, if k ∈ B then 0 else f k n θ := by
        intro n
        induction n with
        | zero => intro θ B; simp [patienceRoundingFrom, hf0]
        | succ n ih =>
          intro θ B
          have hins : ∀ j, j ∉ B → (∑ k, if k ∈ insert j B then (0:ℝ) else f k n (θ + 1)) =
              (∑ k, if k ∈ B then (0:ℝ) else f k n (θ + 1)) - f j n (θ + 1) := by
            intro j hj
            have : ∀ k, (if k ∈ insert j B then (0:ℝ) else f k n (θ + 1)) =
                (if k ∈ B then (0:ℝ) else f k n (θ + 1)) - (if k = j then f k n (θ + 1) else 0) := by
              intro k
              by_cases hk : k = j
              · subst hk; simp [hj]
              · simp [Finset.mem_insert, hk]
            rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib, Finset.sum_ite_eq']
            simp
          set F := ∑ k, if k ∈ B then (0:ℝ) else f k n (θ + 1) with hF
          set c := q (θ + 1) / q θ with hc
          set s := attemptProb G q x θ with hs
          have e1 : patienceRoundingFrom G q x (n + 1) θ B =
              ∑ j, x j θ / s * (if j ∈ B then (1 - G.p j ()) * c * patienceRoundingFrom G q x n (θ + 1) B
                else G.p j () * G.w j + (1 - G.p j ()) * c *
                  patienceRoundingFrom G q x n (θ + 1) (insert j B)) +
              (1 - ∑ j, x j θ / s) * c * patienceRoundingFrom G q x n (θ + 1) B := rfl
          rw [e1]
          have e2 : ∀ j, x j θ / s * (if j ∈ B then (1 - G.p j ()) * c * patienceRoundingFrom G q x n (θ + 1) B
                else G.p j () * G.w j + (1 - G.p j ()) * c *
                  patienceRoundingFrom G q x n (θ + 1) (insert j B)) =
              x j θ / s * (1 - G.p j ()) * c * F + (if j ∈ B then 0 else
                (x j θ / s * (G.p j () * G.w j) - x j θ / s * (1 - G.p j ()) * c * f j n (θ + 1))) := by
            intro j
            by_cases hj : j ∈ B
            · simp only [hj, if_true]; rw [ih]; ring
            · simp only [hj, if_false]; rw [ih, hins j hj]; ring
          have e3 : ∀ k, (if k ∈ B then (0:ℝ) else f k (n + 1) θ) =
              (if k ∈ B then 0 else
                (x k θ / s * (G.p k () * G.w k) - x k θ / s * (1 - G.p k ()) * c * f k n (θ + 1))) +
              c * (1 - ∑ i, x i θ / s * G.p i ()) * (if k ∈ B then 0 else f k n (θ + 1)) := by
            intro k
            by_cases hk : k ∈ B
            · simp [hk]
            · simp only [hk, if_false]; rw [hfS]; ring
          rw [Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_congr rfl (fun k _ => e3 k),
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hF, ← Finset.sum_mul,
            ← Finset.sum_mul]
          have e4 : ∑ j, x j θ / s * (1 - G.p j ()) = ∑ j, x j θ / s - ∑ j, x j θ / s * G.p j () := by
            rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring
          rw [ih (θ + 1) B, ← hF, e4]; ring
      -- feasibility facts
      have hxnn : ∀ j θ, 1 ≤ θ → θ ≤ m → 0 ≤ x j θ := fun j θ h1 h2 =>
        hfeas.nonneg j θ (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      have hsnn : ∀ θ, 1 ≤ θ → θ ≤ m → 0 ≤ attemptProb G q x θ := by
        intro θ h1 h2
        exact le_trans (Finset.sum_nonneg (fun j _ => hxnn j θ h1 h2))
          (hfeas.attempt_le θ (Finset.mem_Icc.mpr ⟨h1, h2⟩))
      have hPle : ∀ j θ, 1 ≤ θ → θ ≤ m →
          ∑ k, G.p k () * x k θ + x j θ * (1 - G.p j ()) ≤ attemptProb G q x θ := by
        intro j θ h1 h2
        refine le_trans ?_ (hfeas.attempt_le θ (Finset.mem_Icc.mpr ⟨h1, h2⟩))
        have : x j θ * (1 - G.p j ()) = ∑ k, if k = j then x k θ * (1 - G.p k ()) else 0 := by
          rw [Finset.sum_ite_eq']; simp
        rw [this, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k = j
        · subst hk; rw [if_pos rfl]; exact le_of_eq (by ring)
        · simp only [hk, if_false, add_zero]
          exact mul_le_of_le_one_left (hxnn k θ h1 h2) (G.p_le_one k ())
      -- Lemma B
      have hB : ∀ j, ∀ n θ, 1 ≤ θ → θ + n = m + 1 →
          1 / 2 * (G.p j () * G.w j) * ∑ t ∈ Finset.Icc θ m, x j t ≤ attemptProb G q x θ * f j n θ := by
        intro j n
        have hpw : 0 ≤ G.p j () * G.w j := mul_nonneg (G.p_nonneg j ()) (G.w_nonneg j)
        have hp1 : G.p j () ≤ 1 := G.p_le_one j ()
        have hp0 : 0 ≤ G.p j () := G.p_nonneg j ()
        induction n with
        | zero =>
          intro θ h1 h2
          have : Finset.Icc θ m = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, hf0]; simp
        | succ n ih =>
          intro θ h1 h2
          have hθm : θ ≤ m := by omega
          rw [← Finset.insert_Icc_add_one_left_eq_Icc hθm, Finset.sum_insert (by simp)]
          set s := attemptProb G q x θ with hs
          set a := x j θ with ha
          set P := ∑ k, G.p k () * x k θ with hP
          set c := q (θ + 1) / q θ with hc
          set S' := ∑ t ∈ Finset.Icc (θ + 1) m, x j t with hS'
          set s' := attemptProb G q x (θ + 1) with hs'
          set f' := f j n (θ + 1) with hf'
          have ha0 : 0 ≤ a := hxnn j θ h1 hθm
          have hs0 : 0 ≤ s := hsnn θ h1 hθm
          have hc0' : 0 ≤ c := hc0 θ h1
          have hc1' : c ≤ 1 := hc1 θ h1
          have hPa : P + a * (1 - G.p j ()) ≤ s := hPle j θ h1 hθm
          have hs'e : s' = c * (s - P) := hstep θ h1
          have hS'0 : 0 ≤ S' := Finset.sum_nonneg (fun t ht => by
            rw [Finset.mem_Icc] at ht; exact hxnn j t (by omega) ht.2)
          have hs'0 : 0 ≤ s' := by
            rw [hs'e]; apply mul_nonneg hc0'
            have := mul_nonneg ha0 (sub_nonneg.mpr hp1); linarith
          have hS'le : S' ≤ s' := by
            by_cases hθ1 : θ + 1 ≤ m
            · exact hfeas.suffix_le j (θ + 1) (Finset.mem_Icc.mpr ⟨by omega, hθ1⟩)
            · have : Finset.Icc (θ + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hS', this]; simpa using hs'0
          have IH := ih (θ + 1) (by omega) (by omega)
          rw [← hS', ← hs', ← hf'] at IH
          have hSa : ∑ t ∈ Finset.Icc θ m, x j t ≤ s := hfeas.suffix_le j θ (Finset.mem_Icc.mpr ⟨h1, hθm⟩)
          rcases eq_or_lt_of_le hs0 with hs00 | hspos
          · -- s = 0
            rw [← hs00, zero_mul]
            rw [← Finset.insert_Icc_add_one_left_eq_Icc hθm, Finset.sum_insert (by simp), ← hs00] at hSa
            have : a + S' = 0 := by linarith
            rw [this]; simp
          have key : s * f j (n + 1) θ = a * (G.p j () * G.w j) + (s' - c * a * (1 - G.p j ())) * f' := by
            rw [hfS, hs'e, ← hs, ← ha, ← hc, ← hf']
            have : ∑ k, x k θ / s * G.p k () = P / s := by
              rw [hP, Finset.sum_div]; congr 1; ext k; ring
            rw [this]
            field_simp
          rw [key]
          have hK0 : 0 ≤ s' - c * a * (1 - G.p j ()) := by
            rw [hs'e]
            have e : c * (s - P) - c * a * (1 - G.p j ()) = c * (s - P - a * (1 - G.p j ())) := by ring
            rw [e]; exact mul_nonneg hc0' (by linarith)
          rcases eq_or_lt_of_le hs'0 with hs'00 | hs'pos
          · have hK : s' - c * a * (1 - G.p j ()) = 0 := by
              have : 0 ≤ c * a * (1 - G.p j ()) := mul_nonneg (mul_nonneg hc0' ha0) (by linarith)
              linarith
            have : S' = 0 := by linarith
            rw [hK, this]; linarith [mul_nonneg ha0 hpw]
          · -- s' > 0
            have hcS : c * (1 - G.p j ()) * S' ≤ s' := by
              have : c * (1 - G.p j ()) ≤ 1 := by
                calc c * (1 - G.p j ()) ≤ 1 * 1 := mul_le_mul hc1' (by linarith) (by linarith) (by norm_num)
                  _ = 1 := by norm_num
              calc c * (1 - G.p j ()) * S' ≤ 1 * S' := mul_le_mul_of_nonneg_right this hS'0
                _ ≤ s' := by linarith
            have h3 : s' * ((s' - c * a * (1 - G.p j ())) * f') ≥
                s' * (1 / 2 * (G.p j () * G.w j) * (S' - a)) := by
              have e : s' * ((s' - c * a * (1 - G.p j ())) * f') = (s' - c * a * (1 - G.p j ())) * (s' * f') := by ring
              rw [e]
              have h4 : (s' - c * a * (1 - G.p j ())) * (s' * f') ≥
                  (s' - c * a * (1 - G.p j ())) * (1 / 2 * (G.p j () * G.w j) * S') :=
                mul_le_mul_of_nonneg_left IH hK0
              have h5 : (s' - c * a * (1 - G.p j ())) * S' ≥ s' * (S' - a) := by
                have := mul_le_mul_of_nonneg_left hcS ha0
                linarith
              have h5' := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 1 / 2 * (G.p j () * G.w j) by positivity)
              linarith
            have h6 : (s' - c * a * (1 - G.p j ())) * f' ≥ 1 / 2 * (G.p j () * G.w j) * (S' - a) :=
              le_of_mul_le_mul_left h3 hs'pos
            linarith
      -- Lemma C: star value ≤ LP optimum
      have hC : ∀ L : List U, L.Nodup → G.starValue () L ≤ patienceObjective G x := by
        intro L hL
        let Pi : ℕ → ℝ := fun i => ((L.take i).map (fun u => 1 - G.p u ())).prod
        let R : ℕ → ℝ := fun i => q (i + 1) * Pi i
        have hPi0 : ∀ i, 0 ≤ Pi i := by
          intro i
          apply List.prod_nonneg
          intro a ha
          rw [List.mem_map] at ha
          obtain ⟨u, _, rfl⟩ := ha
          linarith [G.p_le_one u ()]
        have hPilt : ∀ i (h : i < L.length), Pi (i + 1) = Pi i * (1 - G.p (L.get ⟨i, h⟩) ()) := by
          intro i h
          simp only [Pi]
          rw [List.take_add_one, List.getElem?_eq_getElem h, List.map_append, List.prod_append]
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one]
          rfl
        have hPige : ∀ i, L.length ≤ i → Pi (i + 1) = Pi i := by
          intro i h
          simp only [Pi]
          rw [List.take_of_length_le (by omega), List.take_of_length_le h]
        have hR0 : ∀ i, 0 ≤ R i := fun i => mul_nonneg (hq0 _ (by omega)) (hPi0 i)
        have hRanti : Antitone R := by
          apply antitone_nat_of_succ_le
          intro i
          have hPle : Pi (i + 1) ≤ Pi i := by
            by_cases h : i < L.length
            · rw [hPilt i h]
              have := G.p_nonneg (L.get ⟨i, h⟩) ()
              exact mul_le_of_le_one_right (hPi0 i) (by linarith)
            · rw [hPige i (by omega)]
          exact mul_le_mul (hqanti (i + 1) (by omega)) hPle (hPi0 _) (hq0 _ (by omega))
        let y : U → ℕ → ℝ := fun j θ =>
          if h : θ - 1 < L.length then (if L.get ⟨θ - 1, h⟩ = j then R (θ - 1) else 0) else 0
        have hysum : ∀ θ, ∀ g : U → ℝ, ∑ k, g k * y k θ =
            if h : θ - 1 < L.length then g (L.get ⟨θ - 1, h⟩) * R (θ - 1) else 0 := by
          intro θ g
          by_cases h : θ - 1 < L.length
          · simp only [y, dif_pos h, mul_ite, mul_zero]
            rw [Finset.sum_ite_eq]; simp
          · simp [y, dif_neg h]
        have hyR : ∀ i, attemptProb G q y (i + 1) = R i := by
          intro i
          induction i with
          | zero => simp [R, Pi, hq1]; rfl
          | succ i ih =>
            have e : attemptProb G q y (i + 1 + 1) =
                q (i + 1 + 1) / q (i + 1) * (attemptProb G q y (i + 1) - ∑ k, G.p k () * y k (i + 1)) := rfl
            rw [e, ih, hysum]
            simp only [Nat.add_sub_cancel]
            have hm' := hqmul (i + 1) (by omega)
            by_cases h : i < L.length
            · rw [dif_pos h]
              simp only [R]
              rw [hPilt i h]
              calc q (i + 1 + 1) / q (i + 1) * (q (i + 1) * Pi i - G.p (L.get ⟨i, h⟩) () * (q (i + 1) * Pi i))
                  = (q (i + 1 + 1) / q (i + 1) * q (i + 1)) * (Pi i * (1 - G.p (L.get ⟨i, h⟩) ())) := by ring
                _ = _ := by rw [hm']
            · rw [dif_neg h]
              simp only [R]
              rw [hPige i (by omega)]
              calc q (i + 1 + 1) / q (i + 1) * (q (i + 1) * Pi i - 0)
                  = (q (i + 1 + 1) / q (i + 1) * q (i + 1)) * Pi i := by ring
                _ = _ := by rw [hm']
        have hyR' : ∀ θ, 1 ≤ θ → attemptProb G q y θ = R (θ - 1) := by
          intro θ hθ
          obtain ⟨i, rfl⟩ : ∃ i, θ = i + 1 := ⟨θ - 1, by omega⟩
          rw [hyR]; simp
        have hy0 : ∀ j θ, 0 ≤ y j θ := by
          intro j θ
          simp only [y]
          split_ifs
          · exact hR0 _
          · exact le_refl _
          · exact le_refl _
        have hyfeas : IsPatienceFeasible G q y := by
          refine ⟨?_, ?_, ?_⟩
          · intro j θ hθ
            rw [Finset.mem_Icc] at hθ
            rw [hyR' θ hθ.1]
            have h1 : ∀ t ∈ Finset.Icc θ m, y j t ≤
                if (∃ h : t - 1 < L.length, L.get ⟨t - 1, h⟩ = j) then R (θ - 1) else 0 := by
              intro t ht
              rw [Finset.mem_Icc] at ht
              by_cases ha : t - 1 < L.length
              · by_cases hb : L.get ⟨t - 1, ha⟩ = j
                · rw [if_pos ⟨ha, hb⟩]; simp only [y, dif_pos ha, if_pos hb]; exact hRanti (by omega)
                · simp only [y, dif_pos ha, if_neg hb]
                  split_ifs
                  · exact hR0 _
                  · exact le_refl _
              · simp only [y, dif_neg ha]
                split_ifs
                · exact hR0 _
                · exact le_refl _
            refine le_trans (Finset.sum_le_sum h1) ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.filter (fun t => ∃ h : t - 1 < L.length, L.get ⟨t - 1, h⟩ = j)
                (Finset.Icc θ m)).card ≤ 1 := by
              apply Finset.card_le_one.mpr
              intro a ha b hb
              rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
              obtain ⟨⟨ha1, _⟩, ⟨hha, hga⟩⟩ := ha
              obtain ⟨⟨hb1, _⟩, ⟨hhb, hgb⟩⟩ := hb
              have := (hL.get_inj_iff (i := ⟨a - 1, hha⟩) (j := ⟨b - 1, hhb⟩)).mp (hga.trans hgb.symm)
              simp only [Fin.mk.injEq] at this
              omega
            have : ((Finset.filter (fun t => ∃ h : t - 1 < L.length, L.get ⟨t - 1, h⟩ = j)
                (Finset.Icc θ m)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
            calc _ ≤ 1 * R (θ - 1) := mul_le_mul_of_nonneg_right this (hR0 _)
              _ = R (θ - 1) := one_mul _
          · intro θ hθ
            rw [Finset.mem_Icc] at hθ
            rw [hyR' θ hθ.1]
            have := hysum θ (fun _ => 1)
            simp only [one_mul] at this
            rw [this]
            split_ifs
            · exact le_refl _
            · exact hR0 _
          · intro j θ _; exact hy0 j θ
        refine le_trans (le_of_eq ?_) (hopt y hyfeas)
        -- starValue = objective of y
        let g : ℕ → ℝ := fun i => if h : i < L.length then
          G.w (L.get ⟨i, h⟩) * G.p (L.get ⟨i, h⟩) () * R i else 0
        have hlenm : L.length ≤ m := hL.length_le_card
        have e1 : G.starValue () L = ∑ i ∈ Finset.range L.length, g i := by
          rw [← Fin.sum_univ_eq_sum_range]
          unfold OnlineMatchFrameworks.Instance.starValue
          apply Finset.sum_congr rfl
          intro i _
          have hi : (i : ℕ) < L.length := i.isLt
          have eg : g i = G.w (L.get i) * G.p (L.get i) () * R i := by
            simp only [g]
            rw [dif_pos hi]
          rw [eg]
          have er : G.reach () L i = R i := by
            unfold OnlineMatchFrameworks.Instance.reach
            rw [hS]
            simp only [OnlineMatchFrameworks.tailSurvival, List.length_take, R, Pi]
            rw [min_eq_left (le_of_lt hi)]
          unfold OnlineMatchFrameworks.Instance.matchProb
          rw [er]
          generalize R i = r
          generalize G.p (L.get i) () = a
          generalize G.w (L.get i) = b
          ring
        have e2 : patienceObjective G y = ∑ i ∈ Finset.range m, g i := by
          unfold patienceObjective
          have : ∀ j, G.w j * G.p j () * ∑ θ ∈ Finset.Icc 1 m, y j θ =
              ∑ θ ∈ Finset.Icc 1 m, G.w j * G.p j () * y j θ := fun j => Finset.mul_sum _ _ _
          rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun θ _ => hysum θ (fun k => G.w k * G.p k ()))]
          rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
          rw [← Finset.sum_Ico_add' (fun θ => if h : θ - 1 < L.length then
            G.w (L.get ⟨θ - 1, h⟩) * G.p (L.get ⟨θ - 1, h⟩) () * R (θ - 1) else 0) 0 m 1]
          apply Finset.sum_congr (by simp)
          intro i _
          simp only [g, Nat.add_sub_cancel]
        rw [e1, e2, ← Finset.sum_range_add_sum_Ico _ hlenm]
        have : ∑ i ∈ Finset.Ico L.length m, g i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_Ico] at hi
          simp only [g, dif_neg (show ¬ i < L.length by omega)]
        rw [this, add_zero]
      have hobj : 1 / 2 * patienceObjective G x ≤ patienceALG G q x := by
        unfold patienceALG patienceObjective
        rw [hA]
        simp only [Finset.notMem_empty, if_false]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        have := hB j m 1 le_rfl (by omega)
        have h1 : attemptProb G q x 1 = 1 := rfl
        rw [h1, one_mul] at this
        calc 1 / 2 * (G.w j * G.p j () * ∑ θ ∈ Finset.Icc 1 m, x j θ)
            = 1 / 2 * (G.p j () * G.w j) * ∑ t ∈ Finset.Icc 1 m, x j t := by ring
          _ ≤ _ := this
      have hopt' : G.starOpt Finset.univ () ≤ patienceObjective G x := by
        unfold OnlineMatchFrameworks.Instance.starOpt
        have : Nonempty {l : OnlineMatchFrameworks.Policy U // ∀ u ∈ l.1, u ∈ (Finset.univ : Finset U)} :=
          ⟨⟨⟨[], List.nodup_nil⟩, fun u _ => Finset.mem_univ u⟩⟩
        apply ciSup_le
        intro l
        exact hC l.1.1 l.1.2
      linarith
