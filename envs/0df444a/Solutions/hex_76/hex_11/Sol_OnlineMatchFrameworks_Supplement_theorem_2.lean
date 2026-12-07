-- Prove2me | solution 1 for OnlineMatchFrameworks.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:34:48.933831+00:00
-- url     : https://prove2.me/submissions/42d59726-cb02-4a71-83fc-bb1190c15481

import Definitions.hex_bb.hex_55.Def_OnlineMatchFrameworks_Supplement_Algorithm2

open OnlineMatchFrameworks
open OnlineMatchFrameworks.Supplement

/-- **Theorem 2.** Brubach, Grammel, Ma & Srinivasan, *Online Matching Frameworks under Stochastic
Rewards, Product Ranking, and Unknown Patience*, arXiv:1907.03963v6, Theorem 2, p.19: "Under general
edge weights and known arrival distributions, Algorithm 2 is κ/2-competitive for the online bipartite
matching with patience problem, assuming we are given a solution to LP (2) with objective value at
least κ · OPT_LPP(G)."

**Formalization Note.** "c-competitive" is the definition of p.12, so the conclusion is against the
clairvoyant `OPT(G)`, not against `OPT_LPP(G)`. The ratio is written `κ/2 · OPT ≤ ALG`, which covers
`OPT = 0`. The bound `κ ≤ 1` mentioned on p.19 is not needed. -/
theorem solution {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    (G : ProphetInstance U V) (κ : ℝ)
    (x : V → OnlineMatchFrameworks.Policy U → ℝ) (hx : G.IsPolicyFeasible x)
    (hval : κ * G.OPTLPP ≤ G.policyObjective x) :
    κ / 2 * G.OPT ≤ G.ALG2 x := by
      have hALG : G.policyObjective x / 2 ≤ G.ALG2 x := by
        have hmp0 : ∀ (v : V) (l : List U) (i : Fin l.length), 0 ≤ (G.atType v).matchProb v l i := by
          intro v l i
          unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
          apply mul_nonneg (mul_nonneg ((G.atType v).surv_nonneg _ _) _) ((G.atType v).p_nonneg _ _)
          apply List.prod_nonneg
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨b, _, rfl⟩ := ha
          exact sub_nonneg.mpr ((G.atType v).p_le_one _ _)
        have hpmp0 : ∀ v (l : List U) u, 0 ≤ G.policyMatchProb v l u := by
          intro v l u
          unfold EdgeInstance.policyMatchProb
          refine Finset.sum_nonneg fun i _ => ?_
          split_ifs
          · exact hmp0 v l i
          · exact le_refl 0
        have hpmp_not : ∀ v (l : List U) u, u ∉ l → G.policyMatchProb v l u = 0 := by
          intro v l u hu
          unfold EdgeInstance.policyMatchProb
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg]
          intro h; exact hu (h ▸ List.get_mem l i)
        have hpmp_formula : ∀ v (l1 l2 : List U) u, (l1 ++ u :: l2).Nodup →
            G.policyMatchProb v (l1 ++ u :: l2) u
              = G.surv v l1 * (l1.map fun a => 1 - G.p a v).prod * G.p u v := by
          intro v l1 l2 u hnd
          unfold EdgeInstance.policyMatchProb
          rw [Finset.sum_eq_single ⟨l1.length, by simp⟩]
          · simp [OnlineMatchFrameworks.Instance.matchProb, OnlineMatchFrameworks.Instance.reach,
              EdgeInstance.atType]
          · intro i _ hi
            rw [if_neg]
            intro h
            apply hi
            have : (l1 ++ u :: l2)[(i:ℕ)] = (l1 ++ u :: l2)[l1.length]'(by simp) := by simpa using h
            exact Fin.ext ((hnd.getElem_inj_iff).mp this)
          · intro h; exact absurd (Finset.mem_univ _) h
        have hf01 : ∀ v (a : U), 0 ≤ 1 - G.p a v ∧ 1 - G.p a v ≤ 1 := fun v a =>
          ⟨sub_nonneg.mpr (G.p_le_one a v), by linarith [G.p_nonneg a v]⟩
        have hprod01 : ∀ v (l : List U), 0 ≤ (l.map fun a => 1 - G.p a v).prod ∧
            (l.map fun a => 1 - G.p a v).prod ≤ 1 := by
          intro v l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.prod_cons]
            exact ⟨mul_nonneg (hf01 v a).1 ih.1, mul_le_one₀ (hf01 v a).2 ih.1 ih.2⟩
        have hprod_filter : ∀ v (l : List U) (P : U → Bool), (l.map fun a => 1 - G.p a v).prod ≤
            ((l.filter P).map fun a => 1 - G.p a v).prod := by
          intro v l P
          induction l with
          | nil => simp
          | cons a l ih =>
            rw [List.filter_cons]
            split_ifs
            · simp only [List.map_cons, List.prod_cons]
              exact mul_le_mul_of_nonneg_left ih (hf01 v a).1
            · simp only [List.map_cons, List.prod_cons]
              calc (1 - G.p a v) * (l.map fun a => 1 - G.p a v).prod ≤ 1 * (l.map fun a => 1 - G.p a v).prod :=
                    mul_le_mul_of_nonneg_right (hf01 v a).2 (hprod01 v l).1
                _ ≤ _ := by rw [one_mul]; exact ih
        have hpmp_filter : ∀ v (l : List U) (P : U → Bool) u, l.Nodup → P u = true →
            G.policyMatchProb v l u ≤ G.policyMatchProb v (l.filter P) u := by
          intro v l P u hnd hPu
          by_cases hu : u ∈ l
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hu
            have hfl : (l1 ++ u :: l2).filter P = l1.filter P ++ u :: l2.filter P := by
              simp [List.filter_append, hPu]
            have hnd' := hnd.filter P
            rw [hfl] at hnd' ⊢
            rw [hpmp_formula v l1 l2 u hnd, hpmp_formula v _ _ u hnd']
            apply mul_le_mul_of_nonneg_right _ (G.p_nonneg u v)
            exact mul_le_mul (G.surv_mono v l1 _ List.filter_sublist) (hprod_filter v l1 P)
              (hprod01 v l1).1 (G.surv_nonneg _ _)
          · rw [hpmp_not v l u hu]; exact hpmp0 _ _ _
        have hpmp1 : ∀ v (l : List U) u, l.Nodup → G.policyMatchProb v l u ≤ 1 := by
          intro v l u hnd
          by_cases hu : u ∈ l
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hu
            rw [hpmp_formula v l1 l2 u hnd]
            exact mul_le_one₀ (mul_le_one₀ (G.surv_le_one _ _) (hprod01 v l1).1 (hprod01 v l1).2)
              (G.p_nonneg _ _) (G.p_le_one _ _)
          · rw [hpmp_not v l u hu]; norm_num
        have hE0 : ∀ v, 0 ≤ G.expectedArrivals v := fun v =>
          Finset.sum_nonneg fun t _ => G.q_nonneg t v
        have hxE : ∀ v π, G.expectedArrivals v = 0 → x v π = 0 := by
          intro v π hE
          have h := hx.type_total v
          rw [hE] at h
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hx.nonneg v l)).mp h π (Finset.mem_univ _)
        have hqE : ∀ t v, G.expectedArrivals v = 0 → G.q t v = 0 := by
          intro t v hE
          have : G.q t v ≤ G.expectedArrivals v :=
            Finset.single_le_sum (f := fun t => G.q t v) (fun t _ => G.q_nonneg t v) (Finset.mem_univ t)
          linarith [G.q_nonneg t v]
        have hW : ∀ t, ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v = 1 := by
          intro t
          rw [← G.q_sum t]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_div, hx.type_total v]
          by_cases hE : G.expectedArrivals v = 0
          · rw [hqE t v hE]; ring
          · rw [div_self hE, mul_one]
        let keep : V → List U → List U := fun v l => l.filter fun u => decide (G.starWeight x u / 2 ≤ G.w u v)
        let a : Fin G.horizon → U → ℝ := fun t u => ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v *
          G.policyMatchProb v (keep v π.1) u
        let r : Fin G.horizon → U → ℝ := fun t u => ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v *
          (G.policyMatchProb v (keep v π.1) u * G.w u v)
        let Ψ : U → List (Fin G.horizon) → ℝ := fun u ts => ts.foldr (fun t acc => r t u + (1 - a t u) * acc) 0
        have hstep : ∀ v (l : List U) (A : Finset U) (ts : List (Fin G.horizon)),
            G.simulatedStep v l (fun B => ∑ u ∈ B, Ψ u ts) A
              = ∑ u ∈ A, Ψ u ts + ∑ u ∈ A, G.policyMatchProb v l u * (G.w u v - Ψ u ts) := by
          intro v l A ts
          unfold ProphetInstance.simulatedStep
          have h1 : ∀ i : Fin l.length, (if l.get i ∈ A then G.w (l.get i) v + ∑ u ∈ A.erase (l.get i), Ψ u ts
              else ∑ u ∈ A, Ψ u ts) = ∑ u ∈ A, Ψ u ts +
                (if l.get i ∈ A then G.w (l.get i) v - Ψ (l.get i) ts else 0) := by
            intro i
            split_ifs with h
            · rw [Finset.sum_erase_eq_sub h]; ring
            · ring
          simp_rw [h1]
          have h2 : ∑ u ∈ A, G.policyMatchProb v l u * (G.w u v - Ψ u ts) =
              ∑ i : Fin l.length, (G.atType v).matchProb v l i *
                (if l.get i ∈ A then G.w (l.get i) v - Ψ (l.get i) ts else 0) := by
            unfold EdgeInstance.policyMatchProb
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [ite_mul, zero_mul]
            rw [Finset.sum_ite_eq]
            split_ifs <;> simp
          rw [h2]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
        have hdecomp : ∀ (ts : List (Fin G.horizon)) (A : Finset U),
            G.roundingFrom x keep ts A = ∑ u ∈ A, Ψ u ts := by
          intro ts
          induction ts with
          | nil => intro A; simp [ProphetInstance.roundingFrom, Ψ]
          | cons t ts ih =>
            intro A
            have hf : G.roundingFrom x keep ts = fun B => ∑ u ∈ B, Ψ u ts := funext ih
            rw [ProphetInstance.roundingFrom, hf]
            simp_rw [hstep]
            have hΨ : ∀ u, Ψ u (t :: ts) = r t u + (1 - a t u) * Ψ u ts := fun u => rfl
            simp_rw [hΨ]
            have hra : ∀ u, r t u - a t u * Ψ u ts = ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v *
                (G.policyMatchProb v (keep v π.1) u * (G.w u v - Ψ u ts)) := by
              intro u
              simp only [r, a, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun π _ => ?_
              ring
            have key : ∀ u, r t u + (1 - a t u) * Ψ u ts =
                (∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v) * Ψ u ts +
                ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v *
                  (G.policyMatchProb v (keep v π.1) u * (G.w u v - Ψ u ts)) := by
              intro u; rw [hW t, one_mul, ← hra u]; ring
            rw [Finset.sum_congr rfl fun u _ => key u]
            simp only [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
            symm
            congr 1 <;>
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_comm]
              try exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun u _ => by ring
        have hobj : G.policyObjective x = ∑ u, G.starWeight x u := by
          unfold ProphetInstance.policyObjective ProphetInstance.starWeight
          simp only [Finset.mul_sum]
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun u _ => by ring
        have hALG2 : G.ALG2 x = ∑ u, Ψ u (List.finRange G.horizon) := hdecomp _ _
        have hkeepnd : ∀ v (π : OnlineMatchFrameworks.Policy U), (keep v π.1).Nodup := fun v π => π.2.filter _
        have hper : ∀ u, G.starWeight x u / 2 ≤ Ψ u (List.finRange G.horizon) := by
          intro u
          obtain ⟨c, hc⟩ : ∃ c, c = G.starWeight x u / 2 := ⟨_, rfl⟩
          rw [← hc]
          have hsw0 : 0 ≤ G.starWeight x u := Finset.sum_nonneg fun v _ => mul_nonneg (G.w_nonneg u v)
            (Finset.sum_nonneg fun l _ => mul_nonneg (hpmp0 _ _ _) (hx.nonneg v l))
          have hc0 : 0 ≤ c := by rw [hc]; linarith
          have ha0 : ∀ t, 0 ≤ a t u := fun t => Finset.sum_nonneg fun v _ => mul_nonneg (G.q_nonneg t v)
            (Finset.sum_nonneg fun π _ => mul_nonneg (div_nonneg (hx.nonneg v π) (hE0 v)) (hpmp0 _ _ _))
          have ha1 : ∀ t, a t u ≤ 1 := by
            intro t
            calc a t u ≤ ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v * 1 := by
                  apply Finset.sum_le_sum; intro v _; apply mul_le_mul_of_nonneg_left _ (G.q_nonneg t v)
                  apply Finset.sum_le_sum; intro π _
                  exact mul_le_mul_of_nonneg_left (hpmp1 _ _ _ (hkeepnd v π)) (div_nonneg (hx.nonneg v π) (hE0 v))
              _ = 1 := by simp only [mul_one]; exact hW t
          let e : Fin G.horizon → ℝ := fun t => r t u - c * a t u
          have he_eq : ∀ t, e t = ∑ v, G.q t v * ∑ π, x v π / G.expectedArrivals v *
              (G.policyMatchProb v (keep v π.1) u * (G.w u v - c)) := by
            intro t
            simp only [e, r, a, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun π _ => by ring
          have hnotkeep : ∀ v (π : OnlineMatchFrameworks.Policy U), ¬ c ≤ G.w u v → u ∉ keep v π.1 := by
            intro v π hw hmem
            simp only [keep, List.mem_filter, decide_eq_true_eq] at hmem
            exact hw (hc ▸ hmem.2)
          have hterm0 : ∀ v (π : OnlineMatchFrameworks.Policy U),
              0 ≤ G.policyMatchProb v (keep v π.1) u * (G.w u v - c) := by
            intro v π
            by_cases hw : c ≤ G.w u v
            · exact mul_nonneg (hpmp0 _ _ _) (by linarith)
            · rw [hpmp_not v _ u (hnotkeep v π hw)]; simp
          have he0 : ∀ t, 0 ≤ e t := by
            intro t; rw [he_eq]
            exact Finset.sum_nonneg fun v _ => mul_nonneg (G.q_nonneg t v) (Finset.sum_nonneg fun π _ =>
              mul_nonneg (div_nonneg (hx.nonneg v π) (hE0 v)) (hterm0 v π))
          have hind : ∀ ts : List (Fin G.horizon), 0 ≤ (ts.map fun t => 1 - a t u).prod ∧
              (ts.map fun t => 1 - a t u).prod ≤ 1 ∧
              c * (1 - (ts.map fun t => 1 - a t u).prod) + (ts.map fun t => 1 - a t u).prod * (ts.map e).sum
                ≤ Ψ u ts := by
            intro ts
            induction ts with
            | nil => simp [Ψ]
            | cons t ts ih =>
              obtain ⟨h0, h1, h2⟩ := ih
              have hΨ : Ψ u (t :: ts) = r t u + (1 - a t u) * Ψ u ts := rfl
              simp only [List.map_cons, List.prod_cons, List.sum_cons, hΨ]
              have hr : r t u = e t + c * a t u := by simp only [e]; ring
              have ha0' := ha0 t
              have ha1' := ha1 t
              have he0' := he0 t
              refine ⟨mul_nonneg (by linarith) h0, mul_le_one₀ (by linarith) h0 h1, ?_⟩
              rw [hr]
              have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - a t u)
              have h5 : (1 - a t u) * (ts.map fun t => 1 - a t u).prod ≤ 1 := mul_le_one₀ (by linarith) h0 h1
              have h3 : 0 ≤ e t * (1 - (1 - a t u) * (ts.map fun t => 1 - a t u).prod) :=
                mul_nonneg he0' (by linarith)
              nlinarith
          obtain ⟨h0, h1, h2⟩ := hind (List.finRange G.horizon)
          have hEsum : c ≤ ((List.finRange G.horizon).map e).sum := by
            rw [← Fin.sum_univ_def]
            have hitem := hx.item_le_one u
            calc c = 2 * c - c := by ring
              _ ≤ G.starWeight x u - c * ∑ v, ∑ π, x v π * G.policyMatchProb v π.1 u := by
                  have := mul_le_mul_of_nonneg_left hitem hc0
                  linarith
              _ = ∑ v, ∑ π, x v π * (G.policyMatchProb v π.1 u * (G.w u v - c)) := by
                  unfold ProphetInstance.starWeight
                  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun π _ => by ring
              _ ≤ ∑ v, ∑ π, x v π * (G.policyMatchProb v (keep v π.1) u * (G.w u v - c)) := by
                  apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro π _
                  apply mul_le_mul_of_nonneg_left _ (hx.nonneg v π)
                  by_cases hw : c ≤ G.w u v
                  · apply mul_le_mul_of_nonneg_right _ (by linarith)
                    exact hpmp_filter v π.1 _ u π.2 (by simp [← hc, hw])
                  · rw [hpmp_not v _ u (hnotkeep v π hw)]
                    have := hpmp0 v π.1 u
                    have : G.w u v - c < 0 := by linarith
                    nlinarith
              _ = ∑ v, ∑ π, (∑ t, G.q t v) * (x v π / G.expectedArrivals v *
                    (G.policyMatchProb v (keep v π.1) u * (G.w u v - c))) := by
                  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun π _ => ?_
                  change _ = G.expectedArrivals v * _
                  by_cases hE : G.expectedArrivals v = 0
                  · rw [hxE v π hE, hE]; ring
                  · field_simp
              _ = ∑ t, e t := by
                  simp_rw [he_eq]
                  simp only [Finset.mul_sum, Finset.sum_mul]
                  symm
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [Finset.sum_comm]
                  try exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t _ => by ring
          have := mul_le_mul_of_nonneg_left hEsum h0
          linarith
        rw [hobj, hALG2, Finset.sum_div]
        exact Finset.sum_le_sum fun u _ => hper u
      have hOPT : G.OPT ≤ G.OPTLPP := by
        classical
        -- basic facts on matchProb
        have hmp0 : ∀ (v : V) (l : List U) (i : Fin l.length), 0 ≤ (G.atType v).matchProb v l i := by
          intro v l i
          unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
          apply mul_nonneg (mul_nonneg ((G.atType v).surv_nonneg _ _) _) ((G.atType v).p_nonneg _ _)
          apply List.prod_nonneg
          intro a ha
          simp only [List.mem_map] at ha
          obtain ⟨b, _, rfl⟩ := ha
          exact sub_nonneg.mpr ((G.atType v).p_le_one _ _)
        have hgeo : ∀ (v : V) (l : List U), ∑ i : Fin l.length,
            ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v
              = 1 - (l.map fun u => 1 - G.p u v).prod := by
          intro v l
          induction l with
          | nil => simp
          | cons a l ih =>
            erw [Fin.sum_univ_succ (n := l.length)]
            simp only [List.length_cons, Fin.val_zero, List.take_zero, List.map_nil, List.prod_nil,
              one_mul, Fin.val_succ, List.take_succ_cons, List.map_cons, List.prod_cons, List.map_cons]
            simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_zero,
              List.getElem_cons_zero, mul_assoc, ← Finset.mul_sum]
            simp only [List.get_eq_getElem] at ih
            rw [ih]; ring
        have hmp1 : ∀ (v : V) (l : List U), ∑ i : Fin l.length, (G.atType v).matchProb v l i ≤ 1 := by
          intro v l
          calc ∑ i : Fin l.length, (G.atType v).matchProb v l i
              ≤ ∑ i : Fin l.length, ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v := by
                apply Finset.sum_le_sum
                intro i _
                unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
                have h1 : G.surv v (l.take i) ≤ 1 := G.surv_le_one _ _
                have h2 : 0 ≤ ((l.take i).map fun u => 1 - G.p u v).prod := by
                  apply List.prod_nonneg
                  intro a ha
                  simp only [List.mem_map] at ha
                  obtain ⟨b, _, rfl⟩ := ha
                  exact sub_nonneg.mpr (G.p_le_one _ _)
                have h3 := G.p_nonneg (l.get i) v
                show G.surv v (l.take i) * ((l.take i).map fun u => 1 - G.p u v).prod * G.p (l.get i) v ≤ _
                nlinarith [mul_nonneg h2 h3]
            _ = 1 - (l.map fun u => 1 - G.p u v).prod := hgeo v l
            _ ≤ 1 := by
                have : 0 ≤ (l.map fun u => 1 - G.p u v).prod := by
                  apply List.prod_nonneg
                  intro a ha
                  simp only [List.mem_map] at ha
                  obtain ⟨b, _, rfl⟩ := ha
                  exact sub_nonneg.mpr (G.p_le_one _ _)
                linarith
        -- strategy frequencies
        let mp : (Fin G.horizon → V) → Fin G.horizon → (l : List U) → Fin l.length → ℝ :=
          fun σ t l i => (G.atType (σ t)).matchProb (σ t) l i
        let F : (Fin G.horizon → V) → OnlineMatchFrameworks.Strategy U (Fin G.horizon) →
            Fin G.horizon → List U → ℝ := fun σ S =>
          OnlineMatchFrameworks.Strategy.rec (motive := fun _ => Fin G.horizon → List U → ℝ)
            (fun _ _ => 0)
            (fun t' l' _ _ ihg ihh t l => (if t = t' ∧ l = l' then 1 else 0) +
              ∑ i : Fin l'.length, mp σ t' l' i * ihg (l'.get i) t l +
              (1 - ∑ i : Fin l'.length, mp σ t' l' i) * ihh t l) S
        have hFdone : ∀ σ t l, F σ .done t l = 0 := fun _ _ _ => rfl
        have hFvisit : ∀ σ t' l' g h t l, F σ (.visit t' l' g h) t l =
            (if t = t' ∧ l = l' then 1 else 0) +
              ∑ i : Fin l'.length, mp σ t' l' i * F σ (g (l'.get i)) t l +
              (1 - ∑ i : Fin l'.length, mp σ t' l' i) * F σ h t l := fun _ _ _ _ _ _ _ => rfl
        let Φ : (Fin G.horizon → V) → (Fin G.horizon → List U → ℝ) →
            OnlineMatchFrameworks.Strategy U (Fin G.horizon) → ℝ := fun σ φ S =>
          ∑ t, ∑ π : OnlineMatchFrameworks.Policy U, F σ S t π.1 * φ t π.1
        have hΦdone : ∀ σ φ, Φ σ φ .done = 0 := by
          intro σ φ; simp [Φ, hFdone]
        have hΦvisit : ∀ σ φ t' l' g h, l'.Nodup → Φ σ φ (.visit t' l' g h) =
            φ t' l' + ∑ i : Fin l'.length, mp σ t' l' i * Φ σ φ (g (l'.get i)) +
              (1 - ∑ i : Fin l'.length, mp σ t' l' i) * Φ σ φ h := by
          intro σ φ t' l' g h hnd
          simp only [Φ, hFvisit, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          congr 1
          · rw [Finset.sum_eq_single t']
            · rw [Finset.sum_eq_single ⟨l', hnd⟩]
              · simp
              · intro π _ hπ
                have : π.1 ≠ l' := fun h => hπ (Subtype.ext h)
                simp [this]
              · simp
            · intro t _ ht; simp [ht]
            · simp
          · conv_lhs => enter [2, t]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun π _ => ?_
            ring
          · refine Finset.sum_congr rfl fun t _ => ?_
            refine Finset.sum_congr rfl fun π _ => ?_
            ring
        have hm0 : ∀ σ t l, 0 ≤ 1 - ∑ i : Fin l.length, mp σ t l i := fun σ t l => by
          have := hmp1 (σ t) l; simp only [mp]; linarith
        have hF0 : ∀ σ S t l, 0 ≤ F σ S t l := by
          intro σ S
          induction S with
          | done => intro t l; simp [hFdone]
          | visit t' l' g h ihg ihh =>
            intro t l
            rw [hFvisit]
            refine add_nonneg (add_nonneg (by split_ifs <;> norm_num) ?_) (mul_nonneg (hm0 _ _ _) (ihh t l))
            exact Finset.sum_nonneg fun i _ => mul_nonneg (hmp0 _ _ _) (ihg _ t l)
        let C : V → List U → ℝ := fun v l => ∑ u, G.policyMatchProb v l u * G.w u v
        have hC : ∀ v (l : List U), ∑ i : Fin l.length, (G.atType v).matchProb v l i * G.w (l.get i) v
            = C v l := by
          intro v l
          simp only [C, EdgeInstance.policyMatchProb, Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp
        have hVal : ∀ σ (S : OnlineMatchFrameworks.Strategy U (Fin G.horizon)) A R, S.ValidFrom A R →
            G.clairvoyantValue σ S = Φ σ (fun t l => C (σ t) l) S := by
          intro σ S
          induction S with
          | done => intro A R _; simp [ProphetInstance.clairvoyantValue, hΦdone]
          | visit t' l' g h ihg ihh =>
            intro A R hS
            obtain ⟨hR, hnd, hA, hg, hh⟩ := hS
            rw [hΦvisit _ _ _ _ _ _ hnd, ProphetInstance.clairvoyantValue, ← hC]
            rw [ihh _ _ hh]
            have : ∀ i : Fin l'.length, G.clairvoyantValue σ (g (l'.get i)) =
                Φ σ (fun t l => C (σ t) l) (g (l'.get i)) := fun i =>
              ihg _ _ _ (hg _ (List.get_mem _ _))
            simp only [this, mul_add, Finset.sum_add_distrib, mp]
        have hMatch : ∀ σ (S : OnlineMatchFrameworks.Strategy U (Fin G.horizon)) A R u, S.ValidFrom A R →
            Φ σ (fun t l => G.policyMatchProb (σ t) l u) S ≤ if u ∈ A then 1 else 0 := by
          intro σ S
          induction S with
          | done => intro A R u _; rw [hΦdone σ (fun t l => G.policyMatchProb (σ t) l u)]; split_ifs <;> norm_num
          | visit t' l' g h ihg ihh =>
            intro A R u hS
            obtain ⟨hR, hnd, hA, hg, hh⟩ := hS
            rw [hΦvisit σ (fun t l => G.policyMatchProb (σ t) l u) t' l' g h hnd]
            calc _ ≤ ∑ i : Fin l'.length, (if l'.get i = u then mp σ t' l' i else 0) +
                  ∑ i : Fin l'.length, mp σ t' l' i * (if u ∈ A.erase (l'.get i) then 1 else 0) +
                  (1 - ∑ i : Fin l'.length, mp σ t' l' i) * (if u ∈ A then 1 else 0) := by
                  refine add_le_add (add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
                    mul_le_mul_of_nonneg_left (ihg _ _ _ _ (hg _ (List.get_mem _ _))) (hmp0 _ _ _)))
                    (mul_le_mul_of_nonneg_left (ihh _ _ _ hh) (hm0 _ _ _))
                  simp only [EdgeInstance.policyMatchProb, mp]
              _ = ∑ i : Fin l'.length, mp σ t' l' i * (if u ∈ A then 1 else 0) +
                  (1 - ∑ i : Fin l'.length, mp σ t' l' i) * (if u ∈ A then 1 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hiA := hA _ (List.get_mem l' i)
                  simp only [List.get_eq_getElem] at hiA ⊢
                  by_cases hi : l'[(i:ℕ)] = u
                  · subst hi; simp [hiA]
                  · have : u ≠ l'[(i:ℕ)] := fun h => hi h.symm
                    simp [hi, this, hiA]
              _ = if u ∈ A then 1 else 0 := by rw [← Finset.sum_mul]; ring
        have hSlot : ∀ σ (S : OnlineMatchFrameworks.Strategy U (Fin G.horizon)) A R t0, S.ValidFrom A R →
            Φ σ (fun t _ => if t = t0 then 1 else 0) S ≤ if t0 ∈ R then 1 else 0 := by
          intro σ S
          induction S with
          | done => intro A R t0 _; rw [hΦdone σ (fun t _ => if t = t0 then 1 else 0)]; split_ifs <;> norm_num
          | visit t' l' g h ihg ihh =>
            intro A R t0 hS
            obtain ⟨hR, hnd, hA, hg, hh⟩ := hS
            rw [hΦvisit σ (fun t _ => if t = t0 then 1 else 0) t' l' g h hnd]
            calc _ ≤ (if t' = t0 then 1 else 0) +
                  ∑ i : Fin l'.length, mp σ t' l' i * (if t0 ∈ R.erase t' then 1 else 0) +
                  (1 - ∑ i : Fin l'.length, mp σ t' l' i) * (if t0 ∈ R.erase t' then 1 else 0) := by
                  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
                    mul_le_mul_of_nonneg_left (ihg _ _ _ _ (hg _ (List.get_mem _ _))) (hmp0 _ _ _)))
                    (mul_le_mul_of_nonneg_left (ihh _ _ _ hh) (hm0 _ _ _))
              _ = (if t' = t0 then 1 else 0) + (if t0 ∈ R.erase t' then 1 else 0) := by
                  rw [← Finset.sum_mul]; ring
              _ = if t0 ∈ R then 1 else 0 := by
                  by_cases ht : t' = t0
                  · subst ht; simp [hR]
                  · have : t0 ≠ t' := fun h => ht h.symm
                    simp [ht, Finset.mem_erase, this]
        -- marginals of the arrival product measure
        let P : (Fin G.horizon → V) → ℝ := fun σ => ∏ t, G.q t (σ t)
        have hP0 : ∀ σ, 0 ≤ P σ := fun σ => Finset.prod_nonneg fun t _ => G.q_nonneg _ _
        have hsum1 : ∑ σ, P σ = 1 := by
          simp only [P]
          rw [← Fintype.prod_sum (κ := fun _ => V) (fun t v => G.q t v)]
          simp [G.q_sum]
        have hmarg : ∀ t0 v, ∑ σ, P σ * (if σ t0 = v then 1 else 0) = G.q t0 v := by
          intro t0 v
          let g : Fin G.horizon → V → ℝ := fun s j => if s = t0 then (if j = v then G.q s j else 0) else G.q s j
          have h1 : ∀ σ : Fin G.horizon → V, P σ * (if σ t0 = v then 1 else 0) = ∏ s, g s (σ s) := by
            intro σ
            by_cases hσ : σ t0 = v
            · simp only [hσ, if_true, mul_one, P, g]
              refine Finset.prod_congr rfl fun s _ => ?_
              by_cases hs : s = t0
              · subst hs; simp [hσ]
              · simp [hs]
            · simp only [hσ, if_false, mul_zero]
              symm
              apply Finset.prod_eq_zero (Finset.mem_univ t0)
              simp [g, hσ]
          simp only [h1]
          rw [← Fintype.prod_sum (κ := fun _ => V) g]
          have h2 : ∀ s, ∑ j, g s j = if s = t0 then G.q t0 v else 1 := by
            intro s
            by_cases hs : s = t0
            · subst hs; simp [g]
            · simp [g, hs, G.q_sum]
          simp only [h2]
          simp
        -- the LP value bounds every feasible objective
        have hpmp0 : ∀ v (l : List U) u, 0 ≤ G.policyMatchProb v l u := by
          intro v l u
          unfold EdgeInstance.policyMatchProb
          refine Finset.sum_nonneg fun i _ => ?_
          split_ifs
          · exact hmp0 v l i
          · exact le_refl 0
        have hbdd : BddAbove (G.policyObjective '' {y | G.IsPolicyFeasible y}) := by
          refine ⟨∑ u, ∑ v, G.w u v, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have hy' : G.IsPolicyFeasible y := hy
          calc G.policyObjective y
              = ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, ∑ u, y v π * G.policyMatchProb v π.1 u * G.w u v := by
                simp only [ProphetInstance.policyObjective, Finset.mul_sum, mul_assoc]
            _ ≤ ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, ∑ u, y v π * G.policyMatchProb v π.1 u *
                  ∑ v', G.w u v' := by
                refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun π _ =>
                  Finset.sum_le_sum fun u _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hy'.nonneg v π) (hpmp0 _ _ _))
                exact Finset.single_le_sum (f := fun v' => G.w u v') (fun v' _ => G.w_nonneg u v')
                  (Finset.mem_univ v)
            _ = ∑ u, (∑ v, ∑ π : OnlineMatchFrameworks.Policy U, y v π * G.policyMatchProb v π.1 u) *
                  ∑ v', G.w u v' := by
                simp only [Finset.sum_mul]
                exact (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans Finset.sum_comm
            _ ≤ ∑ u, 1 * ∑ v', G.w u v' := by
                refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hy'.item_le_one u) ?_
                exact Finset.sum_nonneg fun v' _ => G.w_nonneg u v'
            _ = ∑ u, ∑ v, G.w u v := by simp
        have key : ∀ ε > 0, G.OPT - ε ≤ G.OPTLPP := by
          intro ε hε
          have hne : Nonempty {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ} := ⟨⟨.done, trivial⟩⟩
          have hex : ∀ σ : Fin G.horizon → V, ∃ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
              S.ValidFrom Finset.univ Finset.univ},
              (⨆ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
                S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S.1) - ε <
                G.clairvoyantValue σ S.1 := fun σ => exists_lt_of_lt_ciSup (by linarith)
          choose S hS using hex
          let FF : (Fin G.horizon → V) → Fin G.horizon → List U → ℝ := fun σ => F σ (S σ).1
          let x' : V → OnlineMatchFrameworks.Policy U → ℝ := fun v π =>
            ∑ σ, P σ * ((∑ t, if σ t = v then FF σ t π.1 else 0) +
              if π.1 = [] then (∑ t, if σ t = v then 1 - ∑ π' : OnlineMatchFrameworks.Policy U,
                FF σ t π'.1 else 0) else 0)
          have hslot1 : ∀ σ t, ∑ π' : OnlineMatchFrameworks.Policy U, FF σ t π'.1 ≤ 1 := by
            intro σ t
            have h := hSlot σ (S σ).1 _ _ t (S σ).2
            simp only [Finset.mem_univ, if_true] at h
            have e : Φ σ (fun t' _ => if t' = t then 1 else 0) (S σ).1 =
                ∑ π' : OnlineMatchFrameworks.Policy U, FF σ t π'.1 := by
              simp only [Φ, FF, mul_ite, mul_one, mul_zero]
              rw [Finset.sum_comm]
              simp
            linarith
          have hnil : ∀ c : ℝ, ∑ π : OnlineMatchFrameworks.Policy U, (if π.1 = [] then c else 0) = c := by
            intro c
            rw [Finset.sum_eq_single ⟨[], List.nodup_nil⟩]
            · simp
            · intro π _ hπ
              have : π.1 ≠ [] := fun h => hπ (Subtype.ext h)
              simp [this]
            · simp
          have hψ : ∀ ψ : V → List U → ℝ, (∀ v, ψ v [] = 0) →
              ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, x' v π * ψ v π.1 =
                ∑ σ, P σ * Φ σ (fun t l => ψ (σ t) l) (S σ).1 := by
            intro ψ hψ0
            have e1 : ∀ v (π : OnlineMatchFrameworks.Policy U) σ,
                P σ * ((∑ t, if σ t = v then FF σ t π.1 else 0) +
                  (if π.1 = [] then (∑ t, if σ t = v then 1 - ∑ π' : OnlineMatchFrameworks.Policy U,
                    FF σ t π'.1 else 0) else 0)) * ψ v π.1 =
                P σ * ∑ t, if σ t = v then FF σ t π.1 * ψ v π.1 else 0 := by
              intro v π σ
              by_cases h : π.1 = []
              · rw [h, hψ0]; simp
              · simp only [h, if_false, add_zero, mul_assoc, Finset.sum_mul, ite_mul, zero_mul]
            calc ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, x' v π * ψ v π.1
                = ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, ∑ σ,
                    P σ * ∑ t, (if σ t = v then FF σ t π.1 * ψ v π.1 else 0) := by
                  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun π _ => ?_
                  simp only [x', Finset.sum_mul]
                  exact Finset.sum_congr rfl fun σ _ => e1 v π σ
              _ = ∑ σ, ∑ v, ∑ π : OnlineMatchFrameworks.Policy U,
                    P σ * ∑ t, (if σ t = v then FF σ t π.1 * ψ v π.1 else 0) := by
                  exact (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans Finset.sum_comm
              _ = ∑ σ, P σ * Φ σ (fun t l => ψ (σ t) l) (S σ).1 := by
                  refine Finset.sum_congr rfl fun σ _ => ?_
                  simp only [Φ, ← Finset.mul_sum]
                  congr 1
                  calc _ = ∑ t, ∑ π : OnlineMatchFrameworks.Policy U, ∑ v,
                        (if σ t = v then FF σ t π.1 * ψ v π.1 else 0) :=
                        (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans
                          (Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => Finset.sum_comm))
                    _ = _ := by simp [FF]
          have hfeas : G.IsPolicyFeasible x' := by
            refine ⟨?_, ?_, ?_⟩
            · intro u
              rw [hψ (fun v l => G.policyMatchProb v l u) (by intro v; simp [EdgeInstance.policyMatchProb])]
              calc ∑ σ, P σ * Φ σ (fun t l => G.policyMatchProb (σ t) l u) (S σ).1 ≤ ∑ σ, P σ * 1 := by
                    refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hP0 σ)
                    have := hMatch σ (S σ).1 _ _ u (S σ).2
                    simpa using this
                _ = 1 := by simp [hsum1]
            · intro v
              calc ∑ π : OnlineMatchFrameworks.Policy U, x' v π
                  = ∑ σ, ∑ π : OnlineMatchFrameworks.Policy U, P σ * ((∑ t, if σ t = v then FF σ t π.1 else 0) +
                      if π.1 = [] then (∑ t, if σ t = v then 1 - ∑ π' : OnlineMatchFrameworks.Policy U,
                        FF σ t π'.1 else 0) else 0) := Finset.sum_comm
                _ = ∑ σ, ∑ t, P σ * (if σ t = v then 1 else 0) := by
                    refine Finset.sum_congr rfl fun σ _ => ?_
                    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hnil]
                    congr 1
                    have : ∑ π : OnlineMatchFrameworks.Policy U, (∑ t, if σ t = v then FF σ t π.1 else 0) =
                        ∑ t, (if σ t = v then ∑ π : OnlineMatchFrameworks.Policy U, FF σ t π.1 else 0) :=
                      Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => by split_ifs <;> simp)
                    rw [this, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun t _ => ?_
                    split_ifs <;> ring
                _ = ∑ t, G.q t v := Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ => hmarg t v)
                _ = G.expectedArrivals v := rfl
            · intro v π
              refine Finset.sum_nonneg fun σ _ => mul_nonneg (hP0 σ) (add_nonneg ?_ ?_)
              · refine Finset.sum_nonneg fun t _ => ?_
                split_ifs
                · exact hF0 _ _ _ _
                · exact le_refl 0
              · split_ifs
                · refine Finset.sum_nonneg fun t _ => ?_
                  split_ifs
                  · linarith [hslot1 σ t]
                  · exact le_refl 0
                · exact le_refl 0
          have hobj : G.OPT - ε ≤ G.policyObjective x' := by
            have e : G.policyObjective x' = ∑ v, ∑ π : OnlineMatchFrameworks.Policy U, x' v π * C v π.1 := rfl
            rw [e, hψ C (by intro v; simp [C, EdgeInstance.policyMatchProb])]
            have e2 : ∀ σ, Φ σ (fun t l => C (σ t) l) (S σ).1 = G.clairvoyantValue σ (S σ).1 :=
              fun σ => (hVal σ (S σ).1 _ _ (S σ).2).symm
            simp only [e2]
            calc G.OPT - ε = ∑ σ, P σ * ((⨆ S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
                  S.ValidFrom Finset.univ Finset.univ}, G.clairvoyantValue σ S.1) - ε) := by
                  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
                  rfl
              _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hS σ).le (hP0 σ)
          exact hobj.trans (le_csSup hbdd ⟨x', hfeas, rfl⟩)
        by_contra hcon
        push_neg at hcon
        have := key ((G.OPT - G.OPTLPP) / 2) (by linarith)
        linarith
      have hmp0 : ∀ (v : V) (l : List U) (i : Fin l.length), 0 ≤ (G.atType v).matchProb v l i := by
        intro v l i
        unfold OnlineMatchFrameworks.Instance.matchProb OnlineMatchFrameworks.Instance.reach
        apply mul_nonneg (mul_nonneg ((G.atType v).surv_nonneg _ _) _) ((G.atType v).p_nonneg _ _)
        apply List.prod_nonneg
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨b, _, rfl⟩ := ha
        exact sub_nonneg.mpr ((G.atType v).p_le_one _ _)
      have hobj0 : 0 ≤ G.policyObjective x := by
        unfold ProphetInstance.policyObjective
        refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun l _ => mul_nonneg (hx.nonneg v l) ?_
        refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ (G.w_nonneg u v)
        unfold EdgeInstance.policyMatchProb
        refine Finset.sum_nonneg fun i _ => ?_
        split_ifs
        · exact hmp0 v l.1 i
        · exact le_refl 0
      have hOPT0 : 0 ≤ G.OPT := by
        unfold ProphetInstance.OPT
        refine Finset.sum_nonneg fun σ _ => mul_nonneg (Finset.prod_nonneg fun t _ => G.q_nonneg _ _) ?_
        by_cases hb : BddAbove (Set.range fun S : {S : OnlineMatchFrameworks.Strategy U (Fin G.horizon) //
            S.ValidFrom Finset.univ Finset.univ} => G.clairvoyantValue σ S.1)
        · refine le_ciSup_of_le hb ⟨.done, trivial⟩ ?_
          simp [ProphetInstance.clairvoyantValue]
        · rw [Real.iSup_of_not_bddAbove hb]
      rcases le_or_gt 0 κ with hk | hk
      · calc κ / 2 * G.OPT ≤ κ / 2 * G.OPTLPP := mul_le_mul_of_nonneg_left hOPT (by linarith)
          _ ≤ G.policyObjective x / 2 := by linarith
          _ ≤ G.ALG2 x := hALG
      · have : κ / 2 * G.OPT ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hOPT0
        linarith
