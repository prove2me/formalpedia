-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:35:19.288569+00:00
-- url     : https://prove2.me/submissions/1d7a3d1e-d259-43bf-b99b-fd4955e7ef9f

import Definitions.hex_a4.hex_44.Def_OnlineMatchFrameworks_Supplement_Algorithm3

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 4.** arXiv:1907.03963v6, Theorem 4, p.22: "Under vertex-weights and known arrival
distributions, Algorithm 3 is κ(1 − 1/e)-competitive for the online bipartite matching with patience
problem, assuming we are given a solution to LP (2) with objective value at least κ · OPT_LPP(G)."

**Formalization Note.** Vertex weights are the hypothesis `w_{u,v} = w₀ u` for all `v` (p.11). The
arrival distributions may vary with time. The benchmark is the clairvoyant `OPT(G)` of p.12. -/
theorem solution {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (G : ProphetInstance U V) (w₀ : U → ℝ) (hw : ∀ u v, G.w u v = w₀ u) (κ : ℝ)
    (x : V → OnlineMatchFrameworks.Policy U → ℝ) (hx : G.IsPolicyFeasible x)
    (hval : κ * G.OPTLPP ≤ G.policyObjective x) :
    κ * (1 - 1 / Real.exp 1) * G.OPT ≤ G.ALG3 x := by
      classical
      have hm_nonneg : ∀ v (l : List U) (i : Fin l.length), 0 ≤ (G.atType v).matchProb v l i := by
        intro v l i
        unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
        apply mul_nonneg (mul_nonneg (G.surv_nonneg _ _) _) (G.p_nonneg _ _)
        apply List.prod_nonneg
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨b, -, rfl⟩ := ha
        simp only [EdgeInstance.atType]
        linarith [G.p_le_one b v]
      have hm_sum : ∀ v (l : List U), ∑ i : Fin l.length, (G.atType v).matchProb v l i ≤ 1 := by
        intro v l
        have haux : ∀ l : List U, ∑ i : Fin l.length,
            ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v ≤ 1 := by
          intro l
          induction l with
          | nil => simp
          | cons b l ih =>
            erw [Fin.sum_univ_succ]
            simp only [List.length_cons, Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil,
              one_mul, List.get_eq_getElem, Fin.val_succ, List.take_succ_cons, List.map_cons,
              List.prod_cons, List.getElem_cons_succ, List.getElem_cons_zero] at ih ⊢
            simp only [mul_assoc] at ih ⊢
            rw [← Finset.mul_sum]
            have := G.p_le_one b v
            nlinarith
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (haux l)
        unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
        simp only [EdgeInstance.atType]
        have h1 : 0 ≤ ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v := by
          apply mul_nonneg _ (G.p_nonneg _ _)
          apply List.prod_nonneg
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨b, -, rfl⟩ := ha
          linarith [G.p_le_one b v]
        have := G.surv_le_one v (l.take i)
        have := G.surv_nonneg v (l.take i)
        rw [mul_assoc]
        nlinarith
      have hpmp_nonneg : ∀ v (l : List U) u, 0 ≤ G.policyMatchProb v l u := by
        intro v l u; unfold EdgeInstance.policyMatchProb
        apply Finset.sum_nonneg; intro i _; split_ifs
        · exact hm_nonneg v l i
        · exact le_refl 0
      have hstep : ∀ v (l : List U) (A : Finset U) (c : U → ℝ),
          G.simulatedStep v l (fun B => ∑ u ∈ B, c u) A
            = ∑ u ∈ A, c u + ∑ u ∈ A, (G.w u v - c u) * G.policyMatchProb v l u := by
        intro v l A c
        unfold ProphetInstance.simulatedStep EdgeInstance.policyMatchProb
        have e1 : ∀ i : Fin l.length, (if l.get i ∈ A then G.w (l.get i) v + ∑ u ∈ A.erase (l.get i), c u
            else ∑ u ∈ A, c u) = ∑ u ∈ A, c u + (if l.get i ∈ A then G.w (l.get i) v - c (l.get i) else 0) := by
          intro i; split_ifs with h
          · rw [Finset.sum_erase_eq_sub h]; ring
          · ring
        simp only [e1, mul_add, Finset.sum_add_distrib]
        have e2 : ∑ u ∈ A, (G.w u v - c u) * ∑ i : Fin l.length,
            (if l.get i = u then (G.atType v).matchProb v l i else 0)
            = ∑ i : Fin l.length, (G.atType v).matchProb v l i *
                (if l.get i ∈ A then G.w (l.get i) v - c (l.get i) else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          split_ifs <;> ring
        rw [e2, ← Finset.sum_mul]; ring
      have hq_le : ∀ t v, G.q t v ≤ G.expectedArrivals v := fun t v =>
        Finset.single_le_sum (fun t _ => G.q_nonneg t v) (Finset.mem_univ t)
      have hq1 : ∀ t, ∑ v, G.q t v * ∑ l : OnlineMatchFrameworks.Policy U, x v l / G.expectedArrivals v = 1 := by
        intro t
        rw [← G.q_sum t]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_div, hx.type_total v]
        by_cases h : G.expectedArrivals v = 0
        · have : G.q t v = 0 := le_antisymm (h ▸ hq_le t v) (G.q_nonneg t v)
          simp [this]
        · field_simp
      set r : Fin G.horizon → U → ℝ := fun t u => ∑ v, G.q t v * ∑ l : OnlineMatchFrameworks.Policy U,
        x v l / G.expectedArrivals v * G.policyMatchProb v l.1 u with hr
      have hF : ∀ (ts : List (Fin G.horizon)) (A : Finset U), G.roundingFrom x (fun _ l => l) ts A
          = ∑ u ∈ A, w₀ u * (1 - (ts.map fun t => 1 - r t u).prod) := by
        intro ts
        induction ts with
        | nil => intro A; simp [ProphetInstance.roundingFrom]
        | cons t ts ih =>
          intro A
          have hf : G.roundingFrom x (fun _ l => l) ts
              = fun B => ∑ u ∈ B, w₀ u * (1 - (ts.map fun t => 1 - r t u).prod) := funext ih
          rw [ProphetInstance.roundingFrom, hf]
          simp only [hstep, hw]
          simp only [List.map_cons, List.prod_cons]
          have e3 : ∀ u, w₀ u - w₀ u * (1 - (ts.map fun t => 1 - r t u).prod)
              = w₀ u * (ts.map fun t => 1 - r t u).prod := fun u => by ring
          simp only [e3, mul_add, Finset.sum_add_distrib]
          have e4 : ∀ C : ℝ, ∑ v, G.q t v * ∑ l : OnlineMatchFrameworks.Policy U,
              x v l / G.expectedArrivals v * C = C := by
            intro C
            simp only [← Finset.sum_mul, ← mul_assoc]
            rw [hq1, one_mul]
          have e5 : ∀ f : U → ℝ, ∑ v, G.q t v * ∑ l : OnlineMatchFrameworks.Policy U,
              x v l / G.expectedArrivals v * ∑ u ∈ A, f u * G.policyMatchProb v l.1 u
              = ∑ u ∈ A, f u * r t u := by
            intro f
            simp only [hr, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun u _ => ?_
            ring
          rw [e4, e5, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
      have hobj : ∀ y : V → OnlineMatchFrameworks.Policy U → ℝ, G.policyObjective y
          = ∑ u, w₀ u * ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, y v l * G.policyMatchProb v l.1 u := by
        intro y; unfold ProphetInstance.policyObjective
        simp only [hw, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      have hx0 : ∀ v, G.expectedArrivals v = 0 → ∀ l, x v l = 0 := by
        intro v hv l
        have h := hx.type_total v
        rw [hv] at h
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hx.nonneg v l)).1 h l (Finset.mem_univ l)
      have hrsum : ∀ u, ∑ t, r t u
          = ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, x v l * G.policyMatchProb v l.1 u := by
        intro u
        simp only [hr]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul]
        change G.expectedArrivals v * _ = _
        by_cases h : G.expectedArrivals v = 0
        · simp [h, hx0 v h]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      have hr_nonneg : ∀ t u, 0 ≤ r t u := by
        intro t u
        simp only [hr]
        apply Finset.sum_nonneg; intro v _
        apply mul_nonneg (G.q_nonneg t v)
        apply Finset.sum_nonneg; intro l _
        apply mul_nonneg (div_nonneg (hx.nonneg v l) (Finset.sum_nonneg fun t _ => G.q_nonneg t v))
        exact hpmp_nonneg _ _ _
      have hr_le : ∀ t u, r t u ≤ 1 := by
        intro t u
        calc r t u ≤ ∑ t, r t u := Finset.single_le_sum (fun t _ => hr_nonneg t u) (Finset.mem_univ t)
          _ ≤ 1 := by rw [hrsum]; exact hx.item_le_one u
      have hprod : ∀ (ts : List (Fin G.horizon)) (u : U), 0 ≤ (ts.map fun t => 1 - r t u).prod ∧
          (ts.map fun t => 1 - r t u).prod ≤ Real.exp (-(ts.map fun t => r t u).sum) := by
        intro ts u
        induction ts with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          have h1 := hr_le t u
          have h2 := Real.add_one_le_exp (-r t u)
          refine ⟨mul_nonneg (by linarith) ih.1, ?_⟩
          calc (1 - r t u) * (ts.map fun t => 1 - r t u).prod
              ≤ Real.exp (-r t u) * Real.exp (-(ts.map fun t => r t u).sum) :=
                mul_le_mul (by linarith) ih.2 ih.1 (Real.exp_pos _).le
            _ = Real.exp (-(r t u + (ts.map fun t => r t u).sum)) := by
                rw [← Real.exp_add]; ring_nf
      have hconc : ∀ Y : ℝ, 0 ≤ Y → Y ≤ 1 → (1 - 1 / Real.exp 1) * Y ≤ 1 - Real.exp (-Y) := by
        intro Y h0 h1
        have := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
          (show (0:ℝ) ≤ 1 - Y by linarith) h0 (show (1 - Y) + Y = 1 by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at this
        rw [one_div, ← Real.exp_neg]
        linarith
      have hALG : (1 - 1 / Real.exp 1) * G.policyObjective x ≤ G.ALG3 x := by
        rw [ProphetInstance.ALG3, hF, hobj, Finset.mul_sum]
        apply Finset.sum_le_sum; intro u _
        have hP := hprod (List.finRange G.horizon) u
        rw [← Fin.sum_univ_def, hrsum] at hP
        by_cases h0 : 0 ≤ w₀ u
        · have hY0 : 0 ≤ ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, x v l * G.policyMatchProb v l.1 u :=
            Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
              mul_nonneg (hx.nonneg v l) (hpmp_nonneg _ _ _)
          have := hconc _ hY0 (hx.item_le_one u)
          calc (1 - 1 / Real.exp 1) * (w₀ u * ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
                x v l * G.policyMatchProb v l.1 u)
              = w₀ u * ((1 - 1 / Real.exp 1) * ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
                x v l * G.policyMatchProb v l.1 u) := by ring
            _ ≤ w₀ u * (1 - Real.exp (-∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
                x v l * G.policyMatchProb v l.1 u)) := mul_le_mul_of_nonneg_left this h0
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hP.2]) h0
        · have hV : IsEmpty V := ⟨fun v => h0 (hw u v ▸ G.w_nonneg u v)⟩
          have hr0 : ∀ t, r t u = 0 := fun t => by simp [hr]
          simp [hr0]
      let Good : (Fin G.horizon → V) → OnlineMatchFrameworks.Strategy U (Fin G.horizon) → Finset U →
          Finset (Fin G.horizon) → (V → OnlineMatchFrameworks.Policy U → ℝ) → Prop :=
        fun σ S A R X => (∀ v l, 0 ≤ X v l) ∧
          (∀ u, ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, X v l * G.policyMatchProb v l.1 u
            ≤ if u ∈ A then 1 else 0) ∧
          (∀ v, ∑ l : OnlineMatchFrameworks.Policy U, X v l ≤ ((R.filter fun t => σ t = v).card : ℝ)) ∧
          G.clairvoyantValue σ S = ∑ v, ∑ l : OnlineMatchFrameworks.Policy U,
            X v l * ∑ u, G.policyMatchProb v l.1 u * G.w u v
      have key : ∀ (σ : Fin G.horizon → V) (S : OnlineMatchFrameworks.Strategy U (Fin G.horizon))
          (A : Finset U) (R : Finset (Fin G.horizon)), S.ValidFrom A R → ∃ X, Good σ S A R X := by
        intro σ S
        induction S with
        | done =>
          intro A R _
          refine ⟨fun _ _ => 0, fun _ _ => le_refl 0, fun u => ?_, fun v => ?_, ?_⟩
          · simp only [zero_mul, Finset.sum_const_zero]; split_ifs <;> norm_num
          · simp only [Finset.sum_const_zero]; exact Nat.cast_nonneg _
          · simp [ProphetInstance.clairvoyantValue]
        | visit t l g h ihg ihh =>
          intro A R hv
          obtain ⟨htR, hnd, hlA, hg, hh⟩ := hv
          obtain ⟨Xh, hh0, hh1, hh2, hh3⟩ := ihh A (R.erase t) hh
          have hex : ∀ u, ∃ X : V → OnlineMatchFrameworks.Policy U → ℝ,
              u ∈ l → Good σ (g u) (A.erase u) (R.erase t) X := by
            intro u
            by_cases hu : u ∈ l
            · obtain ⟨X, hX⟩ := ihg u (A.erase u) (R.erase t) (hg u hu)
              exact ⟨X, fun _ => hX⟩
            · exact ⟨fun _ _ => 0, fun h => absurd h hu⟩
          choose Xg hXg using hex
          have hgi : ∀ i : Fin l.length, Good σ (g (l.get i)) (A.erase (l.get i)) (R.erase t)
              (Xg (l.get i)) := fun i => hXg _ (List.get_mem l i)
          set m : Fin l.length → ℝ := fun i => (G.atType (σ t)).matchProb (σ t) l i with hm
          set s : ℝ := ∑ i, m i with hs
          have hs1 : s ≤ 1 := hm_sum _ _
          have hm0 : ∀ i, 0 ≤ m i := fun i => hm_nonneg _ _ i
          let X : V → OnlineMatchFrameworks.Policy U → ℝ := fun v π =>
            (if v = σ t ∧ π.1 = l then 1 else 0) + ∑ i, m i * Xg (l.get i) v π + (1 - s) * Xh v π
          have hpi : ∀ F : V → OnlineMatchFrameworks.Policy U → ℝ, ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
              (if v = σ t ∧ π.1 = l then (1:ℝ) else 0) * F v π = F (σ t) ⟨l, hnd⟩ := by
            intro F
            rw [Finset.sum_eq_single (σ t)]
            · rw [Finset.sum_eq_single ⟨l, hnd⟩]
              · simp
              · intro b _ hb
                rw [if_neg, zero_mul]
                rintro ⟨-, h⟩
                exact hb (Subtype.ext h)
              · simp
            · intro b _ hb
              apply Finset.sum_eq_zero
              intro π _
              rw [if_neg, zero_mul]
              rintro ⟨h, -⟩
              exact hb h
            · simp
          have hlin : ∀ F : V → OnlineMatchFrameworks.Policy U → ℝ,
              ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, X v π * F v π = F (σ t) ⟨l, hnd⟩
                + ∑ i, m i * (∑ v, ∑ π : OnlineMatchFrameworks.Policy U, Xg (l.get i) v π * F v π)
                + (1 - s) * ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, Xh v π * F v π := by
            intro F
            rw [← hpi F]
            simp only [X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · congr 1
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun π _ => ?_
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
            · refine Finset.sum_congr rfl fun v _ => ?_
              refine Finset.sum_congr rfl fun π _ => ?_
              ring
          refine ⟨X, ?_, ?_, ?_, ?_⟩
          · intro v π
            refine add_nonneg (add_nonneg (by split_ifs <;> norm_num)
              (Finset.sum_nonneg fun i _ => mul_nonneg (hm0 i) ((hgi i).1 v π)))
              (mul_nonneg (by linarith) (hh0 v π))
          · intro u
            rw [hlin (fun v π => G.policyMatchProb v π.1 u)]
            have hMg := fun i => (hgi i).2.1 u
            have hMh := hh1 u
            by_cases huA : u ∈ A
            · rw [if_pos huA]
              rw [if_pos huA] at hMh
              have hb : ∑ i, m i * (∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                  Xg (l.get i) v π * G.policyMatchProb v π.1 u)
                  ≤ ∑ i, m i * (if l.get i = u then 0 else 1) := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_trans (hMg i) ?_) (hm0 i)
                by_cases hiu : l.get i = u
                · rw [if_pos hiu, if_neg]; rw [Finset.mem_erase]; exact fun h => h.1 hiu.symm
                · rw [if_neg hiu, if_pos]; rw [Finset.mem_erase]; exact ⟨Ne.symm hiu, huA⟩
              have hc : (1 - s) * (∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                  Xh v π * G.policyMatchProb v π.1 u) ≤ 1 - s := by nlinarith
              have hpm : G.policyMatchProb (σ t) l u + ∑ i, m i * (if l.get i = u then 0 else 1) = s := by
                unfold EdgeInstance.policyMatchProb
                rw [hs, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs <;> simp [hm]
              simp only at hpm ⊢
              linarith
            · rw [if_neg huA]
              rw [if_neg huA] at hMh
              have hp0 : G.policyMatchProb (σ t) l u = 0 := by
                unfold EdgeInstance.policyMatchProb
                apply Finset.sum_eq_zero
                intro i _
                rw [if_neg]
                intro h
                exact huA (h ▸ hlA _ (List.get_mem l i))
              have hb : ∑ i, m i * (∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                  Xg (l.get i) v π * G.policyMatchProb v π.1 u) ≤ 0 := by
                apply Finset.sum_nonpos
                intro i _
                have := hMg i
                rw [if_neg (by simp [huA])] at this
                exact mul_nonpos_of_nonneg_of_nonpos (hm0 i) this
              have hc : (1 - s) * (∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                  Xh v π * G.policyMatchProb v π.1 u) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) hMh
              simp only [hp0] at ⊢
              linarith
          · intro v
            have hsv : ∀ Y : V → OnlineMatchFrameworks.Policy U → ℝ, ∑ v', ∑ π : OnlineMatchFrameworks.Policy U,
                Y v' π * (if v' = v then 1 else 0) = ∑ π, Y v π := by
              intro Y
              rw [Finset.sum_eq_single v]
              · simp
              · intro b _ hb; simp [hb]
              · simp
            have := hlin (fun v' π => if v' = v then 1 else 0)
            simp only [hsv] at this
            rw [this]
            set c : ℝ := (((R.erase t).filter fun t => σ t = v).card : ℝ) with hc
            have hb : ∑ i, m i * ∑ π : OnlineMatchFrameworks.Policy U, Xg (l.get i) v π ≤ s * c := by
              rw [hs, Finset.sum_mul]
              exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hgi i).2.2.1 v) (hm0 i)
            have hb2 : (1 - s) * ∑ π : OnlineMatchFrameworks.Policy U, Xh v π ≤ (1 - s) * c :=
              mul_le_mul_of_nonneg_left (hh2 v) (by linarith)
            have hcard : (((R.filter fun t => σ t = v).card : ℕ) : ℝ) = c + if σ t = v then 1 else 0 := by
              rw [hc, Finset.filter_erase]
              by_cases hσ : σ t = v
              · rw [if_pos hσ, ← Finset.card_erase_add_one (Finset.mem_filter.2 ⟨htR, hσ⟩)]
                push_cast; ring
              · rw [if_neg hσ, Finset.erase_eq_of_notMem (by simp [hσ])]
                ring
            rw [hcard]
            nlinarith
          · rw [hlin (fun v π => ∑ u, G.policyMatchProb v π.1 u * G.w u v)]
            rw [ProphetInstance.clairvoyantValue, ← hh3]
            have hv : ∀ i : Fin l.length, G.clairvoyantValue σ (g (l.get i)) = ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                Xg (l.get i) v π * ∑ u, G.policyMatchProb v π.1 u * G.w u v := fun i => (hgi i).2.2.2
            simp only [← hv]
            have hw' : ∑ u, G.policyMatchProb (σ t) l u * G.w u (σ t) = ∑ i, m i * G.w (l.get i) (σ t) := by
              unfold EdgeInstance.policyMatchProb
              simp only [Finset.sum_mul, ite_mul, zero_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_ite_eq]
              simp [hm]
            rw [hw']
            simp only [mul_add, Finset.sum_add_distrib]
            rfl
      set P : (Fin G.horizon → V) → ℝ := fun σ => ∏ t, G.q t (σ t) with hP
      have hP0 : ∀ σ, 0 ≤ P σ := fun σ => Finset.prod_nonneg fun t _ => G.q_nonneg t (σ t)
      have hPsum : ∑ σ, P σ = 1 := by
        simp only [hP]
        rw [← Fintype.prod_sum]
        simp [G.q_sum]
      have hmarg : ∀ t v, ∑ σ, P σ * (if σ t = v then 1 else 0) = G.q t v := by
        intro t v
        have e : ∀ σ : Fin G.horizon → V, P σ * (if σ t = v then 1 else 0)
            = ∏ s, G.q s (σ s) * (if s = t then (if σ s = v then 1 else 0) else 1) := by
          intro σ
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp [hP]
        simp only [e]
        rw [← Fintype.prod_sum (fun s w => G.q s w * (if s = t then (if w = v then 1 else 0) else 1))]
        have e2 : ∀ s, ∑ w, G.q s w * (if s = t then (if w = v then 1 else 0) else 1)
            = if s = t then G.q t v else 1 := by
          intro s
          split_ifs with hs
          · subst hs; simp
          · simp [G.q_sum s]
        simp only [e2]
        rw [Finset.prod_ite_eq']
        simp
      have hBdd : BddAbove (G.policyObjective '' {y | G.IsPolicyFeasible y}) := by
        refine ⟨∑ u, |w₀ u|, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hobj]
        apply Finset.sum_le_sum; intro u _
        have h0 : 0 ≤ ∑ v, ∑ l : OnlineMatchFrameworks.Policy U, y v l * G.policyMatchProb v l.1 u :=
          Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ =>
            mul_nonneg (hy.nonneg v l) (hpmp_nonneg _ _ _)
        have h1 := hy.item_le_one u
        calc w₀ u * _ ≤ |w₀ u| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ ≤ |w₀ u| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = |w₀ u| := mul_one _
      have hswap : ∀ F : V → OnlineMatchFrameworks.Policy U → (Fin G.horizon → V) → ℝ,
          ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, ∑ σ, F v π σ = ∑ σ, ∑ v, ∑ π, F v π σ := by
        intro F
        calc ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, ∑ σ, F v π σ
            = ∑ v, ∑ σ, ∑ π : OnlineMatchFrameworks.Policy U, F v π σ :=
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      have hOPT : G.OPT ≤ G.OPTLPP := by
        by_contra hcon
        rw [not_le] at hcon
        set ε := (G.OPT - G.OPTLPP) / 2 with hε
        have hε0 : 0 < ε := by linarith
        have hS : ∀ σ : Fin G.horizon → V, ∃ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
            S.ValidFrom Finset.univ Finset.univ},
            (⨆ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S.1) - ε
              < G.clairvoyantValue σ S.1 := by
          intro σ
          have : Nonempty {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ} := ⟨⟨.done, trivial⟩⟩
          exact exists_lt_of_lt_ciSup (by linarith)
        choose S hS using hS
        have hX : ∀ σ, ∃ X, Good σ (S σ).1 Finset.univ Finset.univ X := fun σ =>
          key σ (S σ).1 _ _ (S σ).2
        choose X hX using hX
        let e0 : OnlineMatchFrameworks.Policy U := ⟨[], List.nodup_nil⟩
        let n : (Fin G.horizon → V) → V → ℝ := fun σ v =>
          (((Finset.univ : Finset (Fin G.horizon)).filter fun t => σ t = v).card : ℝ)
        let xx : V → OnlineMatchFrameworks.Policy U → ℝ := fun v π =>
          ∑ σ, P σ * (X σ v π + if π = e0 then n σ v - ∑ π', X σ v π' else 0)
        have hpad : ∀ v u, G.policyMatchProb v e0.1 u = 0 := by
          intro v u; simp [EdgeInstance.policyMatchProb, e0]
        have hlinx : ∀ F : V → OnlineMatchFrameworks.Policy U → ℝ, (∀ v, F v e0 = 0) →
            ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, xx v π * F v π
              = ∑ σ, P σ * ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, X σ v π * F v π := by
          intro F hF0
          have e : ∀ v π, xx v π * F v π = ∑ σ, P σ * (X σ v π * F v π) := by
            intro v π
            simp only [xx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            split_ifs with h
            · subst h; rw [hF0]; ring
            · ring
          simp only [e]
          rw [hswap]
          simp only [Finset.mul_sum]
        have hfeas : G.IsPolicyFeasible xx := by
          refine ⟨fun u => ?_, fun v => ?_, fun v π => ?_⟩
          · rw [hlinx (fun v π => G.policyMatchProb v π.1 u) (fun v => hpad v u), ← hPsum]
            refine Finset.sum_le_sum fun σ _ => ?_
            have := (hX σ).2.1 u
            rw [if_pos (Finset.mem_univ u)] at this
            calc P σ * _ ≤ P σ * 1 := mul_le_mul_of_nonneg_left this (hP0 σ)
              _ = P σ := mul_one _
          · calc ∑ π, xx v π = ∑ σ, P σ * n σ v := by
                  simp only [xx]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
                  simp
              _ = ∑ t, G.q t v := by
                  simp only [n, Finset.card_filter]
                  push_cast
                  simp only [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun t _ => hmarg t v
              _ = G.expectedArrivals v := rfl
          · refine Finset.sum_nonneg fun σ _ => mul_nonneg (hP0 σ) (add_nonneg ((hX σ).1 v π) ?_)
            split_ifs
            · linarith [(hX σ).2.2.1 v]
            · exact le_refl 0
        have hle : G.policyObjective xx ≤ G.OPTLPP := le_csSup hBdd ⟨xx, hfeas, rfl⟩
        have hobjx : G.policyObjective xx = ∑ σ, P σ * G.clairvoyantValue σ (S σ).1 := by
          unfold ProphetInstance.policyObjective
          rw [hlinx (fun v π => ∑ u, G.policyMatchProb v π.1 u * G.w u v)
            (fun v => by simp only [hpad, zero_mul, Finset.sum_const_zero])]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [(hX σ).2.2.2]
        have h1 : ∑ σ, P σ * ((⨆ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S.1) - ε)
            ≤ ∑ σ, P σ * G.clairvoyantValue σ (S σ).1 :=
          Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hS σ).le (hP0 σ)
        have h2 : ∑ σ, P σ * ((⨆ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S.1) - ε) = G.OPT - ε := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hPsum, one_mul]
          rfl
        linarith
      have hOPT0 : 0 ≤ G.OPT := by
        unfold ProphetInstance.OPT
        exact Finset.sum_nonneg fun σ _ => mul_nonneg (hP0 σ)
          (Real.iSup_nonneg' ⟨⟨.done, trivial⟩, by simp [ProphetInstance.clairvoyantValue]⟩)
      have hobj0 : 0 ≤ G.policyObjective x := by
        unfold ProphetInstance.policyObjective
        exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ => mul_nonneg (hx.nonneg v l)
          (Finset.sum_nonneg fun u _ => mul_nonneg (hpmp_nonneg _ _ _) (G.w_nonneg u v))
      have hkey : κ * G.OPT ≤ G.policyObjective x := by
        rcases le_or_gt 0 κ with hk | hk
        · calc κ * G.OPT ≤ κ * G.OPTLPP := mul_le_mul_of_nonneg_left hOPT hk
            _ ≤ _ := hval
        · nlinarith [hOPT0]
      have he : 0 ≤ 1 - 1 / Real.exp 1 := by
        have := Real.add_one_le_exp 1
        rw [sub_nonneg, div_le_one (Real.exp_pos 1)]
        linarith
      calc κ * (1 - 1 / Real.exp 1) * G.OPT = (1 - 1 / Real.exp 1) * (κ * G.OPT) := by ring
        _ ≤ (1 - 1 / Real.exp 1) * G.policyObjective x := mul_le_mul_of_nonneg_left hkey he
        _ ≤ G.ALG3 x := hALG
