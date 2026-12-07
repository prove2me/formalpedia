-- Prove2me | solution 1 for StreamSubmod.Supplement.corollary_26
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:00:49.162036+00:00
-- url     : https://prove2.me/submissions/548b96ea-6798-4f05-80e0-6c83aaa94383

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Corollary 26 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.25): if `‖x̂‖₁ < k`,
then `F(x̂) ≥ (1 − p) · [p · f(OPT) + (1 − p) · f(OPT ∖ supp(x̂))] − bcτ
≥ [p(1 − p) − bc]τ + (1 − p)² · f(OPT ∖ supp(x̂))`, with `b = k⁻¹ · |OPT ∖ supp(x̂)|`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. `OPT` is any set `O` with `|O| ≤ k` and `f(O) = f(OPT)`. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ)
    (O : Finset E) (hOk : O.card ≤ k) (hOopt : f O = optVal f k) :
    let xh := alg3Run f k p c τ σ
    let b : ℝ := ((O \ supp xh).card : ℝ) / (k : ℝ)
    l1 xh < (k : ℝ) →
      (1 - p) * (p * f O + (1 - p) * f (O \ supp xh)) - b * c * τ ≤ F f xh ∧
      (p * (1 - p) - b * c) * τ + (1 - p) ^ 2 * f (O \ supp xh) ≤
        (1 - p) * (p * f O + (1 - p) * f (O \ supp xh)) - b * c * τ := by
          intro xh b hl
          have L0 : ∀ (x : E → ℝ) (j : E) (t : ℝ), F f (Function.update x j t) =
              (1 - t) * F f (Function.update x j 0) + t * F f (Function.update x j 1) := by
            intro x j t
            have key : ∀ (S : Finset E) (s : ℝ), (∏ i : E, (if i ∈ S then Function.update x j s i
                else 1 - Function.update x j s i)) = (if j ∈ S then s else 1 - s) *
                  ∏ i ∈ Finset.univ.erase j, (if i ∈ S then x i else 1 - x i) := by
              intro S s
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              congr 1
              · simp
              · apply Finset.prod_congr rfl
                intro i hi
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            simp only [F, key, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro S _
            split_ifs <;> ring
          have L1 : ∀ T : Finset E, F f (ind T) = f T := by
            intro T
            unfold F
            rw [Finset.sum_eq_single T]
            · have : ∏ i : E, (if i ∈ T then ind T i else 1 - ind T i) = 1 := by
                apply Finset.prod_eq_one; intro i _; by_cases h : i ∈ T <;> simp [ind, h]
              rw [this, mul_one]
            · intro S _ hST
              have : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
                by_contra h; push Not at h; exact hST (Finset.ext h)
              obtain ⟨i, hi⟩ := this
              rw [Finset.prod_eq_zero (Finset.mem_univ i)]
              · ring
              by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all [ind]
            · intro h; exact absurd (Finset.mem_univ T) h
          have Fnn : ∀ x : E → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → 0 ≤ F f x := by
            intro x hx; unfold F; apply Finset.sum_nonneg; intro S _
            apply mul_nonneg (hf0 S); apply Finset.prod_nonneg; intro i _
            split_ifs
            · exact (hx i).1
            · linarith [(hx i).2]
          have vp : ∀ G : (E → ℝ) → ℝ, (∀ z l t, G (Function.update z l t) =
              (1 - t) * G (Function.update z l 0) + t * G (Function.update z l 1)) →
              (∀ T : Finset E, G (ind T) ≤ 0) → ∀ z : E → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → G z ≤ 0 := by
            intro G hG hT
            have main : ∀ U : Finset E, ∀ z : E → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
                (∀ l, l ∉ U → z l = 0 ∨ z l = 1) → G z ≤ 0 := by
              intro U
              induction U using Finset.induction_on with
              | empty =>
                intro z _ hz
                have : z = ind (Finset.univ.filter fun l => z l = 1) := by
                  funext l
                  rcases hz l (Finset.notMem_empty l) with h | h <;> simp [ind, h]
                rw [this]; exact hT _
              | insert a U ha ih =>
                intro z hb hz
                rw [← Function.update_eq_self a z, hG]
                have h0 := ih (Function.update z a 0) (by
                    intro i; by_cases h : i = a
                    · subst h; simp
                    · simp [Function.update_of_ne h, hb i]) (by
                    intro l hl; by_cases h : l = a
                    · subst h; simp
                    · rw [Function.update_of_ne h]; exact hz l (by simp [h, hl]))
                have h1 := ih (Function.update z a 1) (by
                    intro i; by_cases h : i = a
                    · subst h; simp
                    · simp [Function.update_of_ne h, hb i]) (by
                    intro l hl; by_cases h : l = a
                    · subst h; simp
                    · rw [Function.update_of_ne h]; exact hz l (by simp [h, hl]))
                have := hb a
                nlinarith [mul_nonneg (sub_nonneg.2 this.2) (neg_nonneg.2 h0),
                  mul_nonneg this.1 (neg_nonneg.2 h1)]
            intro z hb; exact main Finset.univ z hb (fun l hl => absurd (Finset.mem_univ l) hl)
          obtain ⟨D, hD⟩ : ∃ D : E → (E → ℝ) → ℝ, ∀ j x,
              D j x = F f (Function.update x j 1) - F f (Function.update x j 0) := ⟨_, fun _ _ => rfl⟩
          have hDj : ∀ j x t, D j (Function.update x j t) = D j x := by
            intro j x t; simp [hD, Function.update_idem]
          have hDaff : ∀ z i j t, i ≠ j → D j (Function.update z i t) =
              (1 - t) * D j (Function.update z i 0) + t * D j (Function.update z i 1) := by
            intro z i j t hij
            simp only [hD, Function.update_comm hij _ _ z]
            rw [L0 (Function.update z j 1) i t, L0 (Function.update z j 0) i t]; ring
          have hu1 : ∀ (T : Finset E) a, Function.update (ind T) a 1 = ind (insert a T) := by
            intro T a; funext l; by_cases h : l = a
            · subst h; simp [ind]
            · simp [ind, Function.update_of_ne h, h]
          have hu0 : ∀ (T : Finset E) a, Function.update (ind T) a 0 = ind (T.erase a) := by
            intro T a; funext l; by_cases h : l = a
            · subst h; simp [ind]
            · simp [ind, Function.update_of_ne h, h]
          have L3 : ∀ z i j, i ≠ j → (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              D j (Function.update z i 1) ≤ D j (Function.update z i 0) := by
            intro z i j hij hz
            have := vp (fun z => D j (Function.update z i 1) - D j (Function.update z i 0)) ?_ ?_ z hz
            · linarith
            · intro z l t
              by_cases hli : l = i
              · subst hli; simp only [Function.update_idem]; ring
              by_cases hlj : l = j
              · subst hlj; simp only [Function.update_comm hli _ _ z, hDj]; ring
              · simp only [Function.update_comm hli _ _ z]
                rw [hDaff (Function.update z i 1) l j t hlj, hDaff (Function.update z i 0) l j t hlj]
                ring
            · intro T
              simp only [hD, hu1, hu0, L1]
              have := hf ((insert i T).erase j) (insert j (T.erase i))
              have e1 : (insert i T).erase j ∪ insert j (T.erase i) = insert j (insert i T) := by
                ext x; by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hij.symm]
              have e2 : (insert i T).erase j ∩ insert j (T.erase i) = (T.erase i).erase j := by
                ext x; by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hij.symm]
              rw [e1, e2] at this; linarith
          have L4 : ∀ z i j (s t : ℝ), i ≠ j → (∀ i, 0 ≤ z i ∧ z i ≤ 1) → 0 ≤ s → s ≤ t → t ≤ 1 →
              D j (Function.update z i t) ≤ D j (Function.update z i s) := by
            intro z i j s t hij hz hs hst ht
            rw [hDaff z i j t hij, hDaff z i j s hij]
            have := L3 z i j hij hz
            nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 this)]
          have core : ∀ j (U : Finset E), j ∉ U → ∀ z w : E → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∀ l, z l ≤ w l) → (∀ l, l ∉ U → z l = w l) →
              D j w ≤ D j z := by
            intro j U
            induction U using Finset.induction_on with
            | empty =>
              intro _ z w _ _ _ he
              have : z = w := funext fun l => he l (Finset.notMem_empty l)
              exact le_of_eq (congrArg (D j) this.symm)
            | insert a U ha ih =>
              intro hj z w hz hw hzw he
              have haj : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self a U)
              have hjU : j ∉ U := fun h => hj (Finset.mem_insert_of_mem h)
              have hmb : ∀ i, 0 ≤ Function.update w a (z a) i ∧ Function.update w a (z a) i ≤ 1 := by
                intro i; by_cases h : i = a
                · subst h; simp [hz]
                · simp [Function.update_of_ne h, hw i]
              have h1 : D j (Function.update w a (z a)) ≤ D j z := ih hjU z _ hz hmb (by
                  intro l; by_cases h : l = a
                  · subst h; simp
                  · simp [Function.update_of_ne h, hzw l]) (by
                  intro l hl; by_cases h : l = a
                  · subst h; simp
                  · rw [Function.update_of_ne h]; exact he l (by simp [h, hl]))
              have h2 := L4 (Function.update w a (z a)) a j (z a) (w a) haj hmb (hz a).1 (hzw a) (hw a).2
              simp only [Function.update_idem, Function.update_eq_self] at h2
              linarith
          have hcore : ∀ j (z w : E → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∀ l, z l ≤ w l) → z j = w j → D j w ≤ D j z := by
            intro j z w hz hw hzw hj
            refine core j (Finset.univ.erase j) (by simp) z w hz hw hzw ?_
            intro l hl
            have : l = j := by simpa using hl
            subst this; exact hj
          have conc : ∀ (B : Finset E) (z : E → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              (1 - p) * F f (fun i => if i ∈ B then 0 else z i) +
                p * F f (fun i => if i ∈ B then 1 else z i) ≤ F f (fun i => if i ∈ B then p else z i) := by
            intro B
            induction B using Finset.induction_on with
            | empty => intro z _; simp only [Finset.notMem_empty, if_false]; linarith
            | insert a B ha ih =>
              intro z hz
              have hrw : ∀ t : ℝ, (fun i => if i ∈ insert a B then t else z i) =
                  Function.update (fun i => if i ∈ B then t else z i) a t := by
                intro t; funext i; by_cases h : i = a
                · subst h; simp
                · simp [Function.update_of_ne h, h]
              have hrw2 : ∀ t s : ℝ, Function.update (fun i => if i ∈ B then t else z i) a s =
                  (fun i => if i ∈ B then t else Function.update z a s i) := by
                intro t s; funext i; by_cases h : i = a
                · subst h; simp [ha]
                · simp [Function.update_of_ne h]
              have hzs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i, 0 ≤ Function.update z a s i ∧ Function.update z a s i ≤ 1 := by
                intro s h0 h1 i; by_cases h : i = a
                · subst h; simp [h0, h1]
                · simp [Function.update_of_ne h, hz i]
              have i0 := ih (Function.update z a 0) (hzs 0 le_rfl zero_le_one)
              have i1 := ih (Function.update z a 1) (hzs 1 zero_le_one le_rfl)
              have hbx : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i, 0 ≤ (fun i => if i ∈ B then t else z i) i ∧
                  (fun i => if i ∈ B then t else z i) i ≤ 1 := by
                intro t h0 h1 i; by_cases h : i ∈ B
                · simp [h, h0, h1]
                · simp [h, hz i]
              have hc := hcore a (fun i => if i ∈ B then 0 else z i) (fun i => if i ∈ B then 1 else z i)
                (hbx 0 le_rfl zero_le_one) (hbx 1 zero_le_one le_rfl)
                (by intro l; by_cases h : l ∈ B
                    · simp [h]
                    · simp [h]) (by simp [ha])
              rw [hD, hD] at hc
              rw [hrw, hrw, hrw, L0 _ a p]
              simp only [hrw2] at hc ⊢
              have h1p : 0 ≤ 1 - p := by linarith
              nlinarith [mul_le_mul_of_nonneg_left i0 h1p, mul_le_mul_of_nonneg_left i1 hp0.le,
                mul_nonneg (mul_nonneg hp0.le h1p) (sub_nonneg.2 hc)]
          have pd_eq : ∀ (x : E → ℝ) e, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → partialDeriv f x e = D e x := by
            intro x e hx
            unfold partialDeriv; rw [hD]
            congr 2
            · funext i; by_cases h : i = e
              · subst h; simp [ind, (hx i).2]
              · simp [ind, Function.update_of_ne h, h, (hx i).1]
            · funext i; by_cases h : i = e
              · subst h; simp [ind, (hx i).1]
              · simp [ind, Function.update_of_ne h, h, (hx i).2]
          have hl1add : ∀ (x0 : E → ℝ) (e : E) (m : ℝ), l1 (fun i => x0 i + m * ind {e} i) = l1 x0 + m := by
            intro x0 e m; simp [l1, Finset.sum_add_distrib, ind]
          have mono : ∀ L : List E, ∀ x0 : E → ℝ, l1 x0 ≤ k →
              l1 (L.foldl (alg3Step f k p c τ) x0) ≤ k ∧ ∀ i, x0 i ≤ (L.foldl (alg3Step f k p c τ) x0) i := by
            intro L
            induction L with
            | nil => intro x0 h; exact ⟨h, fun i => le_refl _⟩
            | cons e L ih =>
              intro x0 h
              rw [List.foldl_cons]
              have hs : l1 (alg3Step f k p c τ x0 e) ≤ k ∧ ∀ i, x0 i ≤ alg3Step f k p c τ x0 e i := by
                unfold alg3Step
                split_ifs with htest
                · have hm : 0 ≤ min p ((k:ℝ) - l1 x0) := le_min hp0.le (by linarith)
                  refine ⟨?_, ?_⟩
                  · rw [hl1add]; linarith [min_le_right p ((k:ℝ) - l1 x0)]
                  · intro i
                    have : 0 ≤ ind {e} i := by unfold ind; split_ifs <;> norm_num
                    show x0 i ≤ x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i
                    nlinarith [mul_nonneg hm this]
                · exact ⟨h, fun i => le_refl _⟩
              obtain ⟨h1, h2⟩ := ih _ hs.1
              exact ⟨h1, fun i => le_trans (hs.2 i) (h2 i)⟩
          have claim : ∀ L : List E, ∀ x0 : E → ℝ, L.Nodup → l1 x0 ≤ k → (∀ i, x0 i = 0 ∨ x0 i = p) →
              (∀ i ∈ L, x0 i = 0) → l1 (L.foldl (alg3Step f k p c τ) x0) < k →
              (∀ i, (L.foldl (alg3Step f k p c τ) x0) i = 0 ∨ (L.foldl (alg3Step f k p c τ) x0) i = p) ∧
              (∀ e ∈ L, (L.foldl (alg3Step f k p c τ) x0) e = 0 → ∃ x' : E → ℝ, (∀ i, x' i = 0 ∨ x' i = p) ∧
                (∀ i, x' i ≤ (L.foldl (alg3Step f k p c τ) x0) i) ∧ x' e = 0 ∧
                partialDeriv f x' e < c * τ / k) := by
            intro L
            induction L with
            | nil => intro x0 _ _ hv _ _; exact ⟨hv, fun e he => absurd he List.not_mem_nil⟩
            | cons e L ih =>
              intro x0 hnd hk0 hv hz hlt
              rw [List.foldl_cons] at hlt ⊢
              have hnd' := List.nodup_cons.1 hnd
              by_cases htest : c * τ / k ≤ partialDeriv f x0 e
              · have hstep : alg3Step f k p c τ x0 e =
                    fun i => x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i := by
                  unfold alg3Step; rw [if_pos htest]
                rw [hstep] at hlt ⊢
                have hk1 : l1 (fun i => x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i) ≤ k := by
                  rw [hl1add]; linarith [min_le_right p ((k:ℝ) - l1 x0)]
                obtain ⟨_, hmo⟩ := mono L _ hk1
                have hle : l1 (fun i => x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i) ≤
                    l1 (L.foldl (alg3Step f k p c τ) (fun i => x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i)) :=
                  Finset.sum_le_sum (fun i _ => hmo i)
                have hmp : min p ((k:ℝ) - l1 x0) = p := by
                  rcases min_choice p ((k:ℝ) - l1 x0) with h | h
                  · exact h
                  · exfalso
                    have h' : l1 (fun i => x0 i + min p ((k:ℝ) - l1 x0) * ind {e} i) = k := by
                      rw [hl1add, h]; ring
                    linarith
                rw [hmp] at hlt hmo ⊢
                have hx1v : ∀ i, x0 i + p * ind {e} i = 0 ∨ x0 i + p * ind {e} i = p := by
                  intro i; by_cases h : i = e
                  · subst h; simp [ind, hz i List.mem_cons_self]
                  · simp [ind, h]; exact hv i
                have hx1z : ∀ i ∈ L, x0 i + p * ind {e} i = 0 := by
                  intro i hi
                  have : i ≠ e := fun h => hnd'.1 (h ▸ hi)
                  simp [ind, this]; exact hz i (List.mem_cons_of_mem _ hi)
                have hk1' : l1 (fun i => x0 i + p * ind {e} i) ≤ k := by rw [← hmp]; exact hk1
                obtain ⟨r1, r2⟩ := ih _ hnd'.2 hk1' hx1v hx1z hlt
                refine ⟨r1, ?_⟩
                intro e' he' h0
                rcases List.mem_cons.1 he' with h | h
                · exfalso
                  subst h
                  have := hmo e'
                  rw [h0] at this
                  have h2 : x0 e' + p * ind {e'} e' = p := by simp [ind, hz e' List.mem_cons_self]
                  linarith
                · exact r2 e' h h0
              · have hstep : alg3Step f k p c τ x0 e = x0 := by
                  unfold alg3Step; rw [if_neg htest]
                rw [hstep] at hlt ⊢
                obtain ⟨r1, r2⟩ := ih x0 hnd'.2 hk0 hv (fun i hi => hz i (List.mem_cons_of_mem _ hi)) hlt
                refine ⟨r1, ?_⟩
                intro e' he' h0
                rcases List.mem_cons.1 he' with h | h
                · subst h
                  exact ⟨x0, hv, (mono L x0 hk0).2, hz _ List.mem_cons_self, lt_of_not_ge htest⟩
                · exact r2 e' h h0
          obtain ⟨hnd, hall⟩ := hσ
          have h0v : l1 (fun _ : E => (0:ℝ)) ≤ k := by simp [l1]
          obtain ⟨hv0, hder0⟩ := claim σ (fun _ => 0) hnd h0v (fun _ => Or.inl rfl) (fun _ _ => rfl) hl
          have hv : ∀ i, xh i = 0 ∨ xh i = p := hv0
          have hder : ∀ e, xh e = 0 → ∃ x' : E → ℝ, (∀ i, x' i = 0 ∨ x' i = p) ∧
              (∀ i, x' i ≤ xh i) ∧ x' e = 0 ∧ partialDeriv f x' e < c * τ / k :=
            fun e h => hder0 e (hall e) h
          have hbv : ∀ x : E → ℝ, (∀ i, x i = 0 ∨ x i = p) → ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
            intro x hx i; rcases hx i with h | h <;> rw [h] <;> constructor <;> linarith
          obtain ⟨S, hSdef⟩ : ∃ S, S = supp xh := ⟨_, rfl⟩
          have hS : ∀ i, i ∈ S ↔ xh i = p := by
            intro i; rw [hSdef]; unfold supp; rw [Finset.mem_filter]
            rcases hv i with h | h <;> rw [h] <;> simp [hp0, hp0.ne]
          have hxh : ∀ i, xh i = if i ∈ S then p else 0 := by
            intro i; by_cases h : i ∈ S
            · rw [if_pos h]; exact (hS i).1 h
            · rw [if_neg h]; rcases hv i with h' | h'
              · exact h'
              · exact absurd ((hS i).2 h') h
          have hbxh := hbv xh hv
          have hb : b = ((O \ S).card : ℝ) / (k : ℝ) := by rw [hSdef]
          rw [hb, ← hSdef]
          have hA0 : ∀ e ∈ O \ S, xh e = 0 := by
            intro e he; rw [hxh e, if_neg (Finset.mem_sdiff.1 he).2]
          have hDe : ∀ e ∈ O \ S, D e xh < c * τ / k := by
            intro e he
            obtain ⟨x', hx'v, hx'le, hx'e, hpd⟩ := hder e (hA0 e he)
            rw [pd_eq x' e (hbv x' hx'v)] at hpd
            have := hcore e x' xh (hbv x' hx'v) hbxh hx'le (by rw [hx'e, hA0 e he])
            linarith
          have hstep2 : ∀ B : Finset E, (∀ e ∈ B, xh e = 0) →
              F f (fun i => if i ∈ B then 1 else xh i) ≤ F f xh + ∑ e ∈ B, D e xh := by
            intro B
            induction B using Finset.induction_on with
            | empty => intro _; simp
            | insert a B ha ih =>
              intro hB
              have ih' := ih (fun e he => hB e (Finset.mem_insert_of_mem he))
              have hrw : (fun i => if i ∈ insert a B then (1:ℝ) else xh i) =
                  Function.update (fun i => if i ∈ B then 1 else xh i) a 1 := by
                funext i; by_cases h : i = a
                · subst h; simp
                · simp [Function.update_of_ne h, h]
              have hrw0 : Function.update (fun i => if i ∈ B then (1:ℝ) else xh i) a 0 =
                  (fun i => if i ∈ B then 1 else xh i) := by
                funext i; by_cases h : i = a
                · subst h; simp [ha, hB i (Finset.mem_insert_self i B)]
                · simp [Function.update_of_ne h]
              have hwb : ∀ i, 0 ≤ (fun i => if i ∈ B then (1:ℝ) else xh i) i ∧
                  (fun i => if i ∈ B then (1:ℝ) else xh i) i ≤ 1 := by
                intro i; by_cases h : i ∈ B
                · simp [h]
                · simp [h, hbxh i]
              have hc := hcore a xh (fun i => if i ∈ B then 1 else xh i) hbxh hwb
                (by intro l; by_cases h : l ∈ B
                    · simp [h, (hbxh l).2]
                    · simp [h]) (by simp [ha])
              rw [hD, hrw0] at hc
              rw [hrw, Finset.sum_insert ha]
              linarith
          have hy := hstep2 (O \ S) hA0
          have hsum : ∑ e ∈ O \ S, D e xh ≤ ((O \ S).card : ℝ) * (c * τ / k) := by
            calc ∑ e ∈ O \ S, D e xh ≤ ∑ e ∈ O \ S, c * τ / k :=
                  Finset.sum_le_sum (fun e he => (hDe e he).le)
              _ = ((O \ S).card : ℝ) * (c * τ / k) := by rw [Finset.sum_const, nsmul_eq_mul]
          -- concavity steps
          have hybx : ∀ i, 0 ≤ (fun i => if i ∈ O \ S then (1:ℝ) else xh i) i ∧
              (fun i => if i ∈ O \ S then (1:ℝ) else xh i) i ≤ 1 := by
            intro i; by_cases h : i ∈ O \ S
            · simp [h]
            · simp [h, hbxh i]
          have c1 := conc (S \ O) (fun i => if i ∈ O \ S then 1 else xh i) hybx
          have indbx : ∀ T : Finset E, ∀ i, 0 ≤ ind T i ∧ ind T i ≤ 1 := by
            intro T i; unfold ind; split_ifs <;> norm_num
          have c2 := conc (O ∩ S) (ind (O \ S)) (indbx _)
          have e1 : (fun i => if i ∈ S \ O then p else
              (fun i => if i ∈ O \ S then (1:ℝ) else xh i) i) = (fun i => if i ∈ O \ S then (1:ℝ) else xh i) := by
            funext i; by_cases h1 : i ∈ O <;> by_cases h2 : i ∈ S <;> simp [h1, h2, hxh i]
          have e2 : (fun i => if i ∈ S \ O then (0:ℝ) else
              (fun i => if i ∈ O \ S then (1:ℝ) else xh i) i) =
              (fun i => if i ∈ O ∩ S then p else ind (O \ S) i) := by
            funext i; by_cases h1 : i ∈ O <;> by_cases h2 : i ∈ S <;> simp [h1, h2, hxh i, ind]
          have e3 : (fun i => if i ∈ O ∩ S then (0:ℝ) else ind (O \ S) i) = ind (O \ S) := by
            funext i; by_cases h1 : i ∈ O <;> by_cases h2 : i ∈ S <;> simp [h1, h2, ind]
          have e4 : (fun i => if i ∈ O ∩ S then (1:ℝ) else ind (O \ S) i) = ind O := by
            funext i; by_cases h1 : i ∈ O <;> by_cases h2 : i ∈ S <;> simp [h1, h2, ind]
          rw [e1, e2] at c1
          rw [e3, e4, L1, L1] at c2
          have hnn := Fnn _ (by
            intro i; by_cases h : i ∈ S \ O
            · simp only [h, if_true]; constructor <;> linarith
            · simp only [h, if_false]; exact hybx i :
              ∀ i, 0 ≤ (fun i => if i ∈ S \ O then (1:ℝ) else
                (fun i => if i ∈ O \ S then (1:ℝ) else xh i) i) i ∧ _)
          have h1p : 0 ≤ 1 - p := by linarith
          have hbc : ((O \ S).card : ℝ) / (k : ℝ) * c * τ = ((O \ S).card : ℝ) * (c * τ / k) := by ring
          constructor
          · rw [hbc]
            nlinarith [mul_le_mul_of_nonneg_left c2 h1p, mul_nonneg hp0.le hnn]
          · rw [hOopt]
            nlinarith [mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hp0.le h1p)]
