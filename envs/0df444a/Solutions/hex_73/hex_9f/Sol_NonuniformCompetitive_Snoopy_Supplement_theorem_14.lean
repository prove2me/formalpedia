-- Prove2me | solution 1 for NonuniformCompetitive.Snoopy.Supplement.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:22.393289+00:00
-- url     : https://prove2.me/submissions/4371d03d-fc4d-4218-ac6a-c0e62f4cbdc9

import Mathlib
import Definitions.hex_c8.hex_d1.Def_KServer_randomized


/-- Theorem 14, pp.568–569: the whole three-point collinear metric, with
arbitrary finite request words and arbitrary initial configurations. The adversary
is oblivious by the standing convention of §5. Both optimality clauses are retained. -/
theorem solution {M : Type} [MetricSpace M]
    (a b d : M) (hab : dist a b = 1) (hbd : dist b d = 1) (had : dist a d = 2)
    (hM : ∀ x : M, x = a ∨ x = b ∨ x = d) (s₀ : KServer.Config 2 M) :
    (∀ (A : KServer.RandomizedAlgorithm 2 M) (c : ℝ),
      A.IsCompetitiveFrom s₀ c → (3 / 2 : ℝ) ≤ c) ∧
    (∃ A : KServer.RandomizedAlgorithm 2 M, A.IsCompetitiveFrom s₀ (3 / 2 : ℝ)) := by
      · classical
        have cost_snoc : ∀ (A : KServer.OnlineAlgorithm 2 M) (l : List M) (r : M),
            A.cost (l ++ [r]) = A.cost l + KServer.moveCost (A.conf l) (A.conf (l ++ [r])) := by
          intro A l r
          unfold KServer.OnlineAlgorithm.cost
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          · rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_of_length_le (by simp)]
        have cost_nn : ∀ (A : KServer.OnlineAlgorithm 2 M) (l : List M), 0 ≤ A.cost l := by
          intro A l
          unfold KServer.OnlineAlgorithm.cost KServer.moveCost
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
        obtain ⟨Dm, hDm⟩ : ∃ Dm : Fin 3 → Fin 3 → ℕ,
            Dm = fun u v => if u = v then 0 else if u.val + v.val = 2 then 2 else 1 := ⟨_, rfl⟩
        let e : Fin 3 → M := ![a, b, d]
        have hD : ∀ x y, dist (e x) (e y) = (Dm x y : ℝ) := by
          intro x y
          subst hDm
          fin_cases x <;> fin_cases y <;> simp [e, hab, hbd, had, dist_comm]
        have he : ∀ m : M, ∃ x, e x = m := by
          intro m
          rcases hM m with h | h | h
          · exact ⟨0, by simp [e, h]⟩
          · exact ⟨1, by simp [e, h]⟩
          · exact ⟨2, by simp [e, h]⟩
        have einj : ∀ x y : Fin 3, e x = e y → x = y := by
          intro x y h
          have h2 := hD x y
          rw [h, dist_self] at h2
          have h3 : Dm x y = 0 := by exact_mod_cast h2.symm
          subst hDm
          revert h3; fin_cases x <;> fin_cases y <;> simp
        obtain ⟨idx, hidx⟩ : ∃ idx : M → Fin 3, ∀ m, e (idx m) = m :=
          ⟨fun m => Classical.choose (he m), fun m => Classical.choose_spec (he m)⟩
        have idx_e : ∀ x, idx (e x) = x := fun x => einj _ _ (hidx _)
        have hmv : ∀ C C' : KServer.Config 2 M, KServer.moveCost C C'
            = ((Dm (idx (C 0)) (idx (C' 0)) + Dm (idx (C 1)) (idx (C' 1)) : ℕ) : ℝ) := by
          intro C C'
          simp only [KServer.moveCost, Fin.sum_univ_two]
          have h0 := hD (idx (C 0)) (idx (C' 0))
          have h1 := hD (idx (C 1)) (idx (C' 1))
          rw [hidx, hidx] at h0 h1
          push_cast; linarith
        have Dle : ∀ x y, Dm x y ≤ 2 := by
          intro x y; subst hDm; fin_cases x <;> fin_cases y <;> decide
        have mvle : ∀ C C' : KServer.Config 2 M, KServer.moveCost C C' ≤ 4 := by
          intro C C'
          rw [hmv]
          have := Dle (idx (C 0)) (idx (C' 0))
          have := Dle (idx (C 1)) (idx (C' 1))
          have : Dm (idx (C 0)) (idx (C' 0)) + Dm (idx (C 1)) (idx (C' 1)) ≤ 4 := by omega
          exact_mod_cast this
        -- offline schedules
        have offext : ∀ (σ : List M) (C : KServer.Config 2 M) (v : ℝ) (r : M) (C' : KServer.Config 2 M),
            (∃ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ σ S ∧ S σ.length = C ∧
              ∑ j ∈ Finset.range σ.length, KServer.moveCost (S j) (S (j + 1)) ≤ v) →
            (∃ i, C' i = r) →
            (∃ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ (σ ++ [r]) S ∧ S (σ ++ [r]).length = C' ∧
              ∑ j ∈ Finset.range (σ ++ [r]).length, KServer.moveCost (S j) (S (j + 1))
                ≤ v + KServer.moveCost C C') := by
          rintro σ C v r C' ⟨S, ⟨hS0, hS⟩, hSl, hSc⟩ hC'
          refine ⟨fun j => if j ≤ σ.length then S j else C', ⟨?_, ?_⟩, ?_, ?_⟩
          · simp [hS0]
          · intro j
            have hj := j.2
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hjl : (j : ℕ) < σ.length
            · obtain ⟨i, hi⟩ := hS ⟨j, hjl⟩
              refine ⟨i, ?_⟩
              simp only [show (j : ℕ) + 1 ≤ σ.length from hjl, if_true]
              rw [hi]
              simp [List.getElem_append_left hjl]
            · have hje : (j : ℕ) = σ.length := by omega
              obtain ⟨i, hi⟩ := hC'
              refine ⟨i, ?_⟩
              simp only [show ¬ ((j : ℕ) + 1 ≤ σ.length) by omega, if_false]
              rw [hi]
              simp [hje]
          · simp
          · simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
            have hsum : ∑ j ∈ Finset.range σ.length,
                KServer.moveCost (if j ≤ σ.length then S j else C') (if j + 1 ≤ σ.length then S (j + 1) else C')
                = ∑ j ∈ Finset.range σ.length, KServer.moveCost (S j) (S (j + 1)) := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              rw [if_pos (by omega), if_pos (by omega)]
            rw [hsum, if_pos le_rfl, if_neg (by omega), hSl]
            linarith
        have offle : ∀ (σ : List M) (v : ℝ),
            (∃ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ σ S ∧
              ∑ j ∈ Finset.range σ.length, KServer.moveCost (S j) (S (j + 1)) ≤ v) →
            KServer.offlineCost s₀ σ ≤ v := by
          rintro σ v ⟨S, hS, hv⟩
          refine le_trans (csInf_le ⟨0, ?_⟩ ⟨S, hS, rfl⟩) hv
          rintro x ⟨S', _, rfl⟩
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
        have off_nn : ∀ σ : List M, 0 ≤ KServer.offlineCost s₀ σ := by
          intro σ
          apply Real.sInf_nonneg
          rintro x ⟨S', _, rfl⟩
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
        have hmc : ∀ x0 x1 y0 y1 : Fin 3, KServer.moveCost (![e x0, e x1] : KServer.Config 2 M) ![e y0, e y1]
            = ((Dm x0 y0 + Dm x1 y1 : ℕ) : ℝ) := by
          intro x0 x1 y0 y1
          rw [hmv]; simp [idx_e]
        have hstep : ∀ (A : KServer.OnlineAlgorithm 2 M) (l : List M) (k : Fin 3) (V W : Fin 3 → Fin 3 → ℕ),
            (∀ x0 x1 y0 y1 : Fin 3, (y0 = k ∨ y1 = k) → V x0 x1 ≤ Dm x0 y0 + Dm x1 y1 + W y0 y1) →
            A.cost l + (V (idx (A.conf l 0)) (idx (A.conf l 1)) : ℝ)
              ≤ A.cost (l ++ [e k]) + (W (idx (A.conf (l ++ [e k]) 0)) (idx (A.conf (l ++ [e k]) 1)) : ℝ) := by
          intro A l k V W hVW
          rw [cost_snoc, hmv]
          have hk : idx (A.conf (l ++ [e k]) 0) = k ∨ idx (A.conf (l ++ [e k]) 1) = k := by
            obtain ⟨i, hi⟩ := A.serves l (e k)
            have : i = 0 ∨ i = 1 := by fin_cases i <;> simp
            rcases this with rfl | rfl
            · left; rw [hi, idx_e]
            · right; rw [hi, idx_e]
          have h1 := hVW (idx (A.conf l 0)) (idx (A.conf l 1)) _ _ hk
          have h2 : (V (idx (A.conf l 0)) (idx (A.conf l 1)) : ℝ) ≤ (Dm (idx (A.conf l 0)) (idx (A.conf (l ++ [e k]) 0)) : ℝ)
              + (Dm (idx (A.conf l 1)) (idx (A.conf (l ++ [e k]) 1)) : ℝ)
              + (W (idx (A.conf (l ++ [e k]) 0)) (idx (A.conf (l ++ [e k]) 1)) : ℝ) := by exact_mod_cast h1
          push_cast; linarith
        obtain ⟨Wt, hWt⟩ : ∃ Wt : Bool → ℕ → Fin 3 → Fin 3 → ℕ,
            Wt = fun p j x0 x1 => ([3, 2, 3, 2, 3, 4, 3, 4, 5, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 2, 1, 2, 3, 2, 1, 2, 3, 1, 0, 1, 0, 1, 2, 1, 2, 3, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 3, 4, 3, 2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 3, 2, 3, 3, 2, 1, 2, 3, 2, 1, 2, 3, 3, 2, 1, 2, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD ((if p then 0 else 54) + j * 9 + x0.val * 3 + x1.val) 0 :=
          ⟨_, rfl⟩
        have hWg : ∀ p : Bool, ∀ j < 5, ∀ x0 x1 y0 y1 : Fin 3,
            (y0 = (if p then ([0,1,2,0,1] : List (Fin 3)).getD j 0 else ([2,1,0,2,1] : List (Fin 3)).getD j 0) ∨
             y1 = (if p then ([0,1,2,0,1] : List (Fin 3)).getD j 0 else ([2,1,0,2,1] : List (Fin 3)).getD j 0)) →
            Wt p j x0 x1 ≤ Dm x0 y0 + Dm x1 y1 + Wt p (j + 1) y0 y1 := by
          subst hWt hDm; decide +kernel
        have hW5 : ∀ p x0 x1, Wt p 5 x0 x1 = 0 := by subst hWt; decide
        have hW6 : ∀ x0 x1 : Fin 3, (x0 = 1 ∨ x1 = 1) → 6 ≤ Wt true 0 x0 x1 + Wt false 0 x0 x1 := by
          subst hWt; decide
        have phT : ∀ (A : KServer.OnlineAlgorithm 2 M) (τ : List M),
            A.cost τ + (Wt true 0 (idx (A.conf τ 0)) (idx (A.conf τ 1)) : ℝ) ≤ A.cost (τ ++ [e 0, e 1, e 2, e 0, e 1]) := by
          intro A τ
          have s1 := hstep A τ 0 (Wt true 0) (Wt true 1) (fun x0 x1 y0 y1 h => hWg true 0 (by norm_num) x0 x1 y0 y1 h)
          have s2 := hstep A (τ ++ [e 0]) 1 (Wt true 1) (Wt true 2) (fun x0 x1 y0 y1 h => hWg true 1 (by norm_num) x0 x1 y0 y1 h)
          have s3 := hstep A (τ ++ [e 0] ++ [e 1]) 2 (Wt true 2) (Wt true 3) (fun x0 x1 y0 y1 h => hWg true 2 (by norm_num) x0 x1 y0 y1 h)
          have s4 := hstep A (τ ++ [e 0] ++ [e 1] ++ [e 2]) 0 (Wt true 3) (Wt true 4) (fun x0 x1 y0 y1 h => hWg true 3 (by norm_num) x0 x1 y0 y1 h)
          have s5 := hstep A (τ ++ [e 0] ++ [e 1] ++ [e 2] ++ [e 0]) 1 (Wt true 4) (Wt true 5) (fun x0 x1 y0 y1 h => hWg true 4 (by norm_num) x0 x1 y0 y1 h)
          rw [hW5] at s5
          have hl : τ ++ [e 0, e 1, e 2, e 0, e 1] = τ ++ [e 0] ++ [e 1] ++ [e 2] ++ [e 0] ++ [e 1] := by simp
          rw [hl]; push_cast at s5; linarith
        have phF : ∀ (A : KServer.OnlineAlgorithm 2 M) (τ : List M),
            A.cost τ + (Wt false 0 (idx (A.conf τ 0)) (idx (A.conf τ 1)) : ℝ) ≤ A.cost (τ ++ [e 2, e 1, e 0, e 2, e 1]) := by
          intro A τ
          have s1 := hstep A τ 2 (Wt false 0) (Wt false 1) (fun x0 x1 y0 y1 h => hWg false 0 (by norm_num) x0 x1 y0 y1 h)
          have s2 := hstep A (τ ++ [e 2]) 1 (Wt false 1) (Wt false 2) (fun x0 x1 y0 y1 h => hWg false 1 (by norm_num) x0 x1 y0 y1 h)
          have s3 := hstep A (τ ++ [e 2] ++ [e 1]) 0 (Wt false 2) (Wt false 3) (fun x0 x1 y0 y1 h => hWg false 2 (by norm_num) x0 x1 y0 y1 h)
          have s4 := hstep A (τ ++ [e 2] ++ [e 1] ++ [e 0]) 2 (Wt false 3) (Wt false 4) (fun x0 x1 y0 y1 h => hWg false 3 (by norm_num) x0 x1 y0 y1 h)
          have s5 := hstep A (τ ++ [e 2] ++ [e 1] ++ [e 0] ++ [e 2]) 1 (Wt false 4) (Wt false 5) (fun x0 x1 y0 y1 h => hWg false 4 (by norm_num) x0 x1 y0 y1 h)
          rw [hW5] at s5
          have hl : τ ++ [e 2, e 1, e 0, e 2, e 1] = τ ++ [e 2] ++ [e 1] ++ [e 0] ++ [e 2] ++ [e 1] := by simp
          rw [hl]; push_cast at s5; linarith
        have pair : ∀ (A : KServer.OnlineAlgorithm 2 M) (τ : List M), (∃ i, A.conf τ i = b) →
            2 * A.cost τ + 6 ≤ A.cost (τ ++ [e 0, e 1, e 2, e 0, e 1]) + A.cost (τ ++ [e 2, e 1, e 0, e 2, e 1]) := by
          intro A τ hb
          have h1 := phT A τ
          have h2 := phF A τ
          have hx : idx (A.conf τ 0) = 1 ∨ idx (A.conf τ 1) = 1 := by
            obtain ⟨i, hi⟩ := hb
            have hb1 : b = e 1 := rfl
            have : i = 0 ∨ i = 1 := by fin_cases i <;> simp
            rcases this with rfl | rfl
            · left; rw [hi, hb1, idx_e]
            · right; rw [hi, hb1, idx_e]
          have h6 := hW6 _ _ hx
          have h6' : (6 : ℝ) ≤ (Wt true 0 (idx (A.conf τ 0)) (idx (A.conf τ 1)) : ℝ)
              + (Wt false 0 (idx (A.conf τ 0)) (idx (A.conf τ 1)) : ℝ) := by exact_mod_cast h6
          linarith
        let Off : List M → KServer.Config 2 M → ℝ → Prop := fun σ C v =>
          ∃ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ σ S ∧ S σ.length = C ∧
            ∑ j ∈ Finset.range σ.length, KServer.moveCost (S j) (S (j + 1)) ≤ v
        have offmono : ∀ σ C v v', Off σ C v → v ≤ v' → Off σ C v' := by
          rintro σ C v v' ⟨S, h1, h2, h3⟩ hv
          exact ⟨S, h1, h2, h3.trans hv⟩
        have offx : ∀ σ v (x0 x1 y0 y1 r : Fin 3), Off σ ![e x0, e x1] v → (y0 = r ∨ y1 = r) →
            Off (σ ++ [e r]) ![e y0, e y1] (v + ((Dm x0 y0 + Dm x1 y1 : ℕ) : ℝ)) := by
          intro σ v x0 x1 y0 y1 r h hr
          rw [← hmc]
          apply offext σ _ v (e r) _ h
          rcases hr with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        have hDv : Dm 0 0 = 0 ∧ Dm 1 1 = 0 ∧ Dm 2 2 = 0 ∧ Dm 1 2 = 1 ∧ Dm 0 1 = 1 ∧ Dm 2 1 = 1 ∧ Dm 1 0 = 1 := by
          subst hDm; decide
        obtain ⟨D00, D11, D22, D12, D01, D21, D10⟩ := hDv
        have offT : ∀ σ v, Off σ ![e 0, e 1] v →
            Off (σ ++ [e 0, e 1, e 2, e 0, e 1]) ![e 0, e 1] (v + 2) ∧
            Off (σ ++ [e 0, e 1, e 2, e 0, e 1]) ![e 1, e 2] (v + 2) := by
          intro σ v h
          have hl : σ ++ [e 0, e 1, e 2, e 0, e 1] = σ ++ [e 0] ++ [e 1] ++ [e 2] ++ [e 0] ++ [e 1] := by simp
          have t1 := offx _ _ 0 1 0 1 0 h (by decide)
          have t2 := offx _ _ 0 1 0 1 1 t1 (by decide)
          have t3 := offx _ _ 0 1 0 2 2 t2 (by decide)
          have t4 := offx _ _ 0 2 0 2 0 t3 (by decide)
          have t5 := offx _ _ 0 2 0 1 1 t4 (by decide)
          have t5' := offx _ _ 0 2 1 2 1 t4 (by decide)
          rw [hl]
          simp only [D00, D11, D22, D12, D01, D21, D10] at t5 t5'
          refine ⟨offmono _ _ _ _ t5 (by push_cast; linarith), offmono _ _ _ _ t5' (by push_cast; linarith)⟩
        have offF : ∀ σ v, Off σ ![e 1, e 2] v →
            Off (σ ++ [e 2, e 1, e 0, e 2, e 1]) ![e 0, e 1] (v + 2) ∧
            Off (σ ++ [e 2, e 1, e 0, e 2, e 1]) ![e 1, e 2] (v + 2) := by
          intro σ v h
          have hl : σ ++ [e 2, e 1, e 0, e 2, e 1] = σ ++ [e 2] ++ [e 1] ++ [e 0] ++ [e 2] ++ [e 1] := by simp
          have t1 := offx _ _ 1 2 1 2 2 h (by decide)
          have t2 := offx _ _ 1 2 1 2 1 t1 (by decide)
          have t3 := offx _ _ 1 2 0 2 0 t2 (by decide)
          have t4 := offx _ _ 0 2 0 2 2 t3 (by decide)
          have t5 := offx _ _ 0 2 0 1 1 t4 (by decide)
          have t5' := offx _ _ 0 2 1 2 1 t4 (by decide)
          rw [hl]
          simp only [D00, D11, D22, D12, D01, D21, D10] at t5 t5'
          refine ⟨offmono _ _ _ _ t5 (by push_cast; linarith), offmono _ _ _ _ t5' (by push_cast; linarith)⟩
        have offI : ∀ x0 x1 : Fin 3, (x0 = 1 ∨ x1 = 1) → Off [b] ![e x0, e x1] 4 := by
          intro x0 x1 hx
          have h0 : Off [] s₀ 0 := ⟨fun _ => s₀, ⟨rfl, fun j => j.elim0⟩, rfl, by simp⟩
          have := offext [] s₀ 0 (e 1) ![e x0, e x1] h0 (by rcases hx with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩)
          exact offmono _ _ _ _ this (by have := mvle s₀ ![e x0, e x1]; linarith)
        refine ⟨?_, ?_⟩
        · rintro A c ⟨-, a0, hA⟩
          letI := A.ms
          haveI := A.prob
          have hmeas : ∀ σ, Measurable fun i => ENNReal.ofReal ((A.alg i).cost σ) :=
            fun σ => (A.meas σ).ennreal_ofReal
          have grow : ∀ τ : List M, (∀ i, ∃ j, (A.alg i).conf τ j = b) →
              (A.expCost τ + 3 ≤ A.expCost (τ ++ [e 0, e 1, e 2, e 0, e 1]) ∨
               A.expCost τ + 3 ≤ A.expCost (τ ++ [e 2, e 1, e 0, e 2, e 1])) := by
            intro τ hτ
            have hsum : 2 * A.expCost τ + 6 ≤ A.expCost (τ ++ [e 0, e 1, e 2, e 0, e 1])
                + A.expCost (τ ++ [e 2, e 1, e 0, e 2, e 1]) := by
              unfold KServer.RandomizedAlgorithm.expCost
              rw [← MeasureTheory.lintegral_add_left (hmeas _)]
              have hL : 2 * MeasureTheory.lintegral A.μ (fun i => ENNReal.ofReal ((A.alg i).cost τ)) + 6
                  = MeasureTheory.lintegral A.μ (fun i => 2 * ENNReal.ofReal ((A.alg i).cost τ) + 6) := by
                rw [MeasureTheory.lintegral_add_right _ measurable_const,
                  MeasureTheory.lintegral_const_mul _ (hmeas _),
                  MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
              rw [hL]
              apply MeasureTheory.lintegral_mono
              intro i
              have hp := pair (A.alg i) τ (hτ i)
              have hc := cost_nn (A.alg i) τ
              calc 2 * ENNReal.ofReal ((A.alg i).cost τ) + 6
                  = ENNReal.ofReal (2 * (A.alg i).cost τ + 6) := by
                    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
                    norm_num
                _ ≤ ENNReal.ofReal ((A.alg i).cost (τ ++ [e 0, e 1, e 2, e 0, e 1])
                      + (A.alg i).cost (τ ++ [e 2, e 1, e 0, e 2, e 1])) := ENNReal.ofReal_le_ofReal hp
                _ ≤ _ := ENNReal.ofReal_add_le
            by_contra hne
            push_neg at hne
            have h3 := ENNReal.add_lt_add hne.1 hne.2
            have h2 : A.expCost τ + 3 + (A.expCost τ + 3) = 2 * A.expCost τ + 6 := by ring
            rw [h2] at h3
            exact absurd hsum (not_le.mpr h3)
          have main : ∀ n : ℕ, ∃ σ : List M, (∀ i, ∃ j, (A.alg i).conf σ j = b) ∧
              ENNReal.ofReal (3 * n) ≤ A.expCost σ ∧ Off σ ![e 0, e 1] (2 * n + 4) ∧
              Off σ ![e 1, e 2] (2 * n + 4) := by
            intro n
            induction n with
            | zero =>
              refine ⟨[b], fun i => (A.alg i).serves [] b, by simp, ?_, ?_⟩
              · exact offmono _ _ _ _ (offI 0 1 (by decide)) (by norm_num)
              · exact offmono _ _ _ _ (offI 1 2 (by decide)) (by norm_num)
            | succ n ih =>
              obtain ⟨σ, hb, hE, hX, hY⟩ := ih
              have hE' : ENNReal.ofReal (3 * ((n + 1 : ℕ) : ℝ)) = ENNReal.ofReal (3 * n) + 3 := by
                rw [show (3 : ℝ) * ((n + 1 : ℕ) : ℝ) = 3 * n + 3 by push_cast; ring,
                  ENNReal.ofReal_add (by positivity) (by norm_num)]
                norm_num
              have hcast : (2 : ℝ) * n + 4 + 2 = 2 * ((n + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
              rcases grow σ hb with h | h
              · refine ⟨σ ++ [e 0, e 1, e 2, e 0, e 1], ?_, ?_, ?_, ?_⟩
                · intro i
                  obtain ⟨j, hj⟩ := (A.alg i).serves (σ ++ [e 0, e 1, e 2, e 0]) (e 1)
                  refine ⟨j, ?_⟩
                  rw [show σ ++ [e 0, e 1, e 2, e 0, e 1] = σ ++ [e 0, e 1, e 2, e 0] ++ [e 1] by simp]
                  exact hj
                · rw [hE']; exact (add_le_add hE le_rfl).trans h
                · exact offmono _ _ _ _ (offT σ _ hX).1 hcast.le
                · exact offmono _ _ _ _ (offT σ _ hX).2 hcast.le
              · refine ⟨σ ++ [e 2, e 1, e 0, e 2, e 1], ?_, ?_, ?_, ?_⟩
                · intro i
                  obtain ⟨j, hj⟩ := (A.alg i).serves (σ ++ [e 2, e 1, e 0, e 2]) (e 1)
                  refine ⟨j, ?_⟩
                  rw [show σ ++ [e 2, e 1, e 0, e 2, e 1] = σ ++ [e 2, e 1, e 0, e 2] ++ [e 1] by simp]
                  exact hj
                · rw [hE']; exact (add_le_add hE le_rfl).trans h
                · exact offmono _ _ _ _ (offF σ _ hY).1 hcast.le
                · exact offmono _ _ _ _ (offF σ _ hY).2 hcast.le
          by_contra hc
          push_neg at hc
          have hpos : (0 : ℝ) < 3 / 2 - c := by linarith
          obtain ⟨n, hn⟩ := exists_nat_gt ((|a0| + 6) / (3 / 2 - c) + |a0| + 1)
          obtain ⟨σ, -, hE, ⟨S, hS, -, hSv⟩, -⟩ := main n
          have hoff := offle σ _ ⟨S, hS, hSv⟩
          have hoff0 := off_nn σ
          have h1 := le_trans hE (hA σ)
          rw [ENNReal.ofReal_le_ofReal_iff'] at h1
          have hq : (|a0| + 6) / (3 / 2 - c) < n := by linarith [abs_nonneg a0]
          rw [div_lt_iff₀ hpos] at hq
          have ha0 := le_abs_self a0
          have hdiv0 : 0 ≤ (|a0| + 6) / (3 / 2 - c) := by positivity
          rcases h1 with h1 | h1
          · rcases le_or_gt c 0 with hc0 | hc0
            · have : c * KServer.offlineCost s₀ σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hoff0
              linarith
            · have : c * KServer.offlineCost s₀ σ ≤ c * (2 * n + 4) := mul_le_mul_of_nonneg_left hoff hc0.le
              nlinarith
          · linarith [abs_nonneg a0]
        · obtain ⟨st, hst⟩ : ∃ st : Fin 3 × Fin 3 → Fin 3 → Fin 3 × Fin 3 → Bool → Fin 3 × Fin 3,
              st = fun c r o i =>
                if r = c.1 ∨ r = c.2 then c else if c.1 = c.2 then (c.1, r) else
                let nh : ℕ := if r.val ≠ 1 then 1 else if o.1 ≠ o.2 ∧ 3 - o.1.val - o.2.val ≠ 1 then 3 - o.1.val - o.2.val else if i then 2 else 0
                (if c.1.val = nh then r else c.1, if c.2.val = nh then r else c.2) := ⟨_, rfl⟩
          obtain ⟨ph, hph⟩ : ∃ ph : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℕ,
              ph = fun c0 c1 x => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 5, 8, 5, 2, 5, 2, 0, 1, 2, 1, 2, 0, 0, 1, 0, 0, 5, 8, 5, 8, 5, 2, 5, 2, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 2, 3, 2, 3, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 4, 7, 4, 7, 0, 0, 4, 0, 0, 2, 4, 7, 4, 0, 4, 7, 4, 4, 4, 7, 4, 7, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 3, 3, 3, 4, 7, 4, 0, 4, 7, 4, 3, 0, 0, 2, 0, 0, 3, 2, 3, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 1, 0, 0, 4, 7, 4, 7, 4, 1, 4, 1, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 5, 8, 5, 8, 5, 2, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 3, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 3, 6, 0, 6, 0, 0, 0, 4, 0, 0, 7, 4, 7, 4, 0, 6, 0, 6, 3, 6, 0, 6, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 5, 2, 5, 8, 5, 8, 5, 0, 0, 4, 0, 0, 7, 4, 7, 4, 0, 2, 5, 2, 5, 8, 5, 8, 5, 0, 0, 1, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 2, 0, 0, 3, 6, 3, 6, 0, 0, 3, 0, 0, 3, 3, 6, 3, 0, 3, 6, 3, 3, 4, 7, 4, 7, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 4, 4, 7, 4, 0, 4, 7, 4, 2, 0, 0, 1, 0, 0, 2, 1, 2, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 5, 2, 5, 0, 5, 0, 0, 0, 3, 0, 0, 6, 3, 6, 3, 0, 6, 0, 6, 3, 6, 0, 6, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 4, 1, 4, 7, 4, 7, 4, 0, 0, 4, 0, 0, 7, 4, 7, 4, 0, 2, 5, 2, 5, 8, 5, 8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD ((((c0.1.val*3+c0.2.val)*3+c1.1.val)*3+c1.2.val)*9 + x.1.val*3 + x.2.val) 0 :=
            ⟨_, rfl⟩
          have hpot : ∀ c0 c1 x y : Fin 3 × Fin 3, ∀ r : Fin 3, (r = y.1 ∨ r = y.2) →
              ph c0 c1 x + (Dm c0.1 (st c0 r c1 false).1 + Dm c0.2 (st c0 r c1 false).2)
                + (Dm c1.1 (st c1 r c0 true).1 + Dm c1.2 (st c1 r c0 true).2)
              ≤ ph (st c0 r c1 false) (st c1 r c0 true) y + 3 * (Dm x.1 y.1 + Dm x.2 y.2) := by
            subst hst hph hDm; decide +kernel
          have hcov : ∀ c r o i, (st c r o i).1 = r ∨ (st c r o i).2 = r := by subst hst; decide
          let J : List M → (Fin 3 × Fin 3) × (Fin 3 × Fin 3) := fun l =>
            l.foldl (fun s m => (st s.1 (idx m) s.2 false, st s.2 (idx m) s.1 true))
              ((idx (s₀ 0), idx (s₀ 1)), (idx (s₀ 0), idx (s₀ 1)))
          have hJ : ∀ l r, J (l ++ [r]) = (st (J l).1 (idx r) (J l).2 false, st (J l).2 (idx r) (J l).1 true) := by
            intro l r; simp only [J, List.foldl_append, List.foldl_cons, List.foldl_nil]
          let pr : Bool → (Fin 3 × Fin 3) × (Fin 3 × Fin 3) → Fin 3 × Fin 3 := fun i s => if i then s.2 else s.1
          have hprJ : ∀ i l r, pr i (J (l ++ [r])) = st (pr i (J l)) (idx r) (pr (!i) (J l)) i := by
            intro i l r; rw [hJ]; cases i <;> rfl
          let alg : Bool → KServer.OnlineAlgorithm 2 M := fun i =>
            { conf := fun l => ![e (pr i (J l)).1, e (pr i (J l)).2]
              serves := by
                intro l r
                show ∃ j, (![e (pr i (J (l ++ [r]))).1, e (pr i (J (l ++ [r]))).2] : Fin 2 → M) j = r
                rw [hprJ]
                rcases hcov (pr i (J l)) (idx r) (pr (!i) (J l)) i with h | h
                · exact ⟨0, by simp [h, hidx]⟩
                · exact ⟨1, by simp [h, hidx]⟩ }
          have algc : ∀ i l, (alg i).conf l = ![e (pr i (J l)).1, e (pr i (J l)).2] := fun _ _ => rfl
          have alg0 : ∀ l, (alg false).conf l = ![e (J l).1.1, e (J l).1.2] := fun _ => rfl
          have alg1 : ∀ l, (alg true).conf l = ![e (J l).2.1, e (J l).2.2] := fun _ => rfl
          have hJ0 : J [] = ((idx (s₀ 0), idx (s₀ 1)), (idx (s₀ 0), idx (s₀ 1))) := rfl
          have key : ∀ σ : List M, ∀ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ σ S →
              ∀ n ≤ σ.length, (alg false).cost (σ.take n) + (alg true).cost (σ.take n)
                + (ph (idx (s₀ 0), idx (s₀ 1)) (idx (s₀ 0), idx (s₀ 1)) (idx (s₀ 0), idx (s₀ 1)) : ℝ)
                ≤ (ph (J (σ.take n)).1 (J (σ.take n)).2 (idx (S n 0), idx (S n 1)) : ℝ)
                  + 3 * ∑ j ∈ Finset.range n, KServer.moveCost (S j) (S (j + 1)) := by
            rintro σ S ⟨hS0, hS⟩ n
            induction n with
            | zero =>
              intro _
              simp only [List.take_zero, hJ0, hS0, Finset.range_zero, Finset.sum_empty]
              simp [KServer.OnlineAlgorithm.cost]
            | succ n ih =>
              intro hn
              have ih := ih (by omega)
              have hnl : n < σ.length := by omega
              have htake : σ.take (n+1) = σ.take n ++ [σ[n]] := (List.take_concat_get' σ n hnl).symm
              obtain ⟨i, hi⟩ := hS ⟨n, hnl⟩
              have hr : idx σ[n] = (idx (S (n+1) 0), idx (S (n+1) 1)).1 ∨
                  idx σ[n] = (idx (S (n+1) 0), idx (S (n+1) 1)).2 := by
                have : i = 0 ∨ i = 1 := by fin_cases i <;> simp
                rcases this with rfl | rfl
                · left; simp only [List.get_eq_getElem] at hi; simp only [hi]
                · right; simp only [List.get_eq_getElem] at hi; simp only [hi]
              have hp := hpot (J (σ.take n)).1 (J (σ.take n)).2 (idx (S n 0), idx (S n 1))
                (idx (S (n+1) 0), idx (S (n+1) 1)) (idx σ[n]) hr
              have hp' : (ph (J (σ.take n)).1 (J (σ.take n)).2 (idx (S n 0), idx (S n 1)) : ℝ)
                  + ((Dm (J (σ.take n)).1.1 (st (J (σ.take n)).1 (idx σ[n]) (J (σ.take n)).2 false).1
                    + Dm (J (σ.take n)).1.2 (st (J (σ.take n)).1 (idx σ[n]) (J (σ.take n)).2 false).2 : ℕ) : ℝ)
                  + ((Dm (J (σ.take n)).2.1 (st (J (σ.take n)).2 (idx σ[n]) (J (σ.take n)).1 true).1
                    + Dm (J (σ.take n)).2.2 (st (J (σ.take n)).2 (idx σ[n]) (J (σ.take n)).1 true).2 : ℕ) : ℝ)
                  ≤ (ph (st (J (σ.take n)).1 (idx σ[n]) (J (σ.take n)).2 false)
                      (st (J (σ.take n)).2 (idx σ[n]) (J (σ.take n)).1 true)
                      (idx (S (n+1) 0), idx (S (n+1) 1)) : ℝ)
                    + 3 * ((Dm (idx (S n 0)) (idx (S (n+1) 0)) + Dm (idx (S n 1)) (idx (S (n+1) 1)) : ℕ) : ℝ) := by
                exact_mod_cast hp
              have c0 := cost_snoc (alg false) (σ.take n) σ[n]
              have c1 := cost_snoc (alg true) (σ.take n) σ[n]
              rw [alg0, alg0, hJ, hmc] at c0
              rw [alg1, alg1, hJ, hmc] at c1
              rw [htake, c0, c1, hJ, Finset.sum_range_succ, hmv (S n) (S (n+1))]
              dsimp only
              linarith
          have hne : ∀ σ : List M, (∃ S : ℕ → KServer.Config 2 M, KServer.ServesFrom s₀ σ S) := by
            intro σ
            refine ⟨fun j => if j = 0 then s₀ else fun _ => σ.getD (j - 1) (s₀ 0), ?_⟩
            refine ⟨by simp, fun j => ⟨0, ?_⟩⟩
            simp
          have phle : ∀ c0 c1 x, ph c0 c1 x ≤ 8 := by
            have gen : ∀ (L : List ℕ), L.all (fun m => decide (m ≤ 8)) = true → ∀ k, L.getD k 0 ≤ 8 := by
              intro L hL k
              rw [List.getD_eq_getElem?_getD]
              cases h : L[k]? with
              | none => simp
              | some v =>
                simp only [Option.getD_some]
                exact of_decide_eq_true (List.all_eq_true.mp hL v (List.mem_of_getElem? h))
            intro c0 c1 x
            subst hph
            exact gen _ (by decide +kernel) _
          have bound : ∀ σ : List M, (alg false).cost σ + (alg true).cost σ
              ≤ 3 * KServer.offlineCost s₀ σ + 8 := by
            intro σ
            have : ((alg false).cost σ + (alg true).cost σ - 8) / 3
                ≤ KServer.offlineCost s₀ σ := by
              obtain ⟨S0, hS0⟩ := hne σ
              unfold KServer.offlineCost
              refine le_csInf ⟨_, S0, hS0, rfl⟩ ?_
              rintro x ⟨S, hS, rfl⟩
              have := key σ S hS σ.length le_rfl
              rw [List.take_length] at this
              have : (0 : ℝ) ≤ (ph (idx (s₀ 0), idx (s₀ 1)) (idx (s₀ 0), idx (s₀ 1)) (idx (s₀ 0), idx (s₀ 1)) : ℝ) := Nat.cast_nonneg _
              have : (ph (J σ).1 (J σ).2 (idx (S σ.length 0), idx (S σ.length 1)) : ℝ) ≤ 8 := by
                exact_mod_cast phle _ _ _
              linarith
            linarith
          refine ⟨{ ι := Bool, μ := (2⁻¹ : ENNReal) • (MeasureTheory.Measure.dirac true + MeasureTheory.Measure.dirac false),
                    prob := ⟨?_⟩, alg := alg, meas := fun σ => measurable_of_finite _ }, ?_, ?_⟩
          · simp only [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.add_apply,
              MeasureTheory.measure_univ, smul_eq_mul]
            rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          · intro i
            rw [algc]
            funext j
            fin_cases j <;> cases i <;> simp [hJ0, pr, hidx]
          · refine ⟨4, ?_⟩
            intro σ
            unfold KServer.RandomizedAlgorithm.expCost
            simp only [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_add_measure,
              MeasureTheory.lintegral_dirac, smul_eq_mul]
            have hb := bound σ
            have h0 := cost_nn (alg false) σ
            have h1 := cost_nn (alg true) σ
            rw [← ENNReal.ofReal_add h1 h0, show (2⁻¹ : ENNReal) = ENNReal.ofReal 2⁻¹ by
              rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by norm_num)]
            apply ENNReal.ofReal_le_ofReal
            linarith
