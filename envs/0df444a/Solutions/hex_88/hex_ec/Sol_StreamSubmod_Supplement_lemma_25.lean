-- Prove2me | solution 1 for StreamSubmod.Supplement.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:00:34.322558+00:00
-- url     : https://prove2.me/submissions/e5c4dc2d-fc62-48e5-b471-6df588b9f080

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
/-- Lemma 25 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.24): if `‖x̂‖₁ < k`, then
`F(x̂ + 𝟏_{OPT∖supp(x̂)}) ≤ F(x̂) + bcτ`, where `b = k⁻¹ · |OPT ∖ supp(x̂)|` (p.24).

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
      F f (fun e => xh e + ind (O \ supp xh) e) ≤ F f xh + b * c * τ := by
        intro xh b hl1
        have decomp : ∀ (g : Finset E → ℝ) (z : E → ℝ) (j : E),
            F g z = ∑ T ∈ (Finset.univ.erase j).powerset,
              ((1 - z j) * g T + z j * g (insert j T)) *
                ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
          intro g z j
          unfold F
          have hU : (Finset.univ : Finset (Finset E)) = (insert j (Finset.univ.erase j)).powerset := by
            rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
          rw [hU, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mem_powerset] at hT
          have hjT : j ∉ T := fun h => by simpa using hT h
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ insert j T then z i else 1 - z i)
              (Finset.mem_univ j)]
          have hP : ∏ i ∈ Finset.univ.erase j, (if i ∈ insert j T then z i else 1 - z i)
              = ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
            apply Finset.prod_congr rfl
            intro i hi
            have : i ≠ j := Finset.ne_of_mem_erase hi
            simp [Finset.mem_insert, this]
          rw [hP]
          simp only [hjT, if_false, Finset.mem_insert_self, if_true]
          ring
        have Pnn : ∀ (z : E → ℝ) (j : E) (T : Finset E), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
            0 ≤ ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
          intro z j T hz
          apply Finset.prod_nonneg
          intro i _
          split_ifs
          · exact (hz i).1
          · linarith [(hz i).2]
        have mono : ∀ (g : Finset E → ℝ), (∀ S T : Finset E, S ⊆ T → g T ≤ g S) →
            ∀ x y : E → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, x i ≤ y i) →
            F g y ≤ F g x := by
          intro g hg x y hx hy hxy
          have key : ∀ s : Finset E, F g (fun i => if i ∈ s then y i else x i) ≤ F g x := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hj ih =>
              refine le_trans ?_ ih
              rw [decomp g _ j, decomp g (fun i => if i ∈ s then y i else x i) j]
              apply Finset.sum_le_sum
              intro T hT
              have hP : ∏ i ∈ Finset.univ.erase j,
                  (if i ∈ T then (fun i => if i ∈ insert j s then y i else x i) i
                    else 1 - (fun i => if i ∈ insert j s then y i else x i) i)
                  = ∏ i ∈ Finset.univ.erase j,
                  (if i ∈ T then (fun i => if i ∈ s then y i else x i) i
                    else 1 - (fun i => if i ∈ s then y i else x i) i) := by
                apply Finset.prod_congr rfl
                intro i hi
                have : i ≠ j := Finset.ne_of_mem_erase hi
                simp [Finset.mem_insert, this]
              rw [hP]
              have hzb : ∀ i, 0 ≤ (fun i => if i ∈ s then y i else x i) i ∧
                  (fun i => if i ∈ s then y i else x i) i ≤ 1 := by
                intro i; simp only; split_ifs
                · exact hy i
                · exact hx i
              have := Pnn _ j T hzb
              apply mul_le_mul_of_nonneg_right _ this
              simp only [Finset.mem_insert_self, if_true, hj, if_false]
              have h1 := hg T (insert j T) (Finset.subset_insert j T)
              nlinarith [mul_nonneg (sub_nonneg.2 (hxy j)) (sub_nonneg.2 h1)]
          simpa using key Finset.univ
        have hD : ∀ (z : E → ℝ) (e : E), F f (Function.update z e 1) - F f (Function.update z e 0)
            = F (fun S => f (insert e S) - f (S.erase e)) z := by
          intro z e
          rw [decomp f (Function.update z e 1) e, decomp f (Function.update z e 0) e,
            decomp _ z e, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mem_powerset] at hT
          have hjT : e ∉ T := fun h => by simpa using hT h
          have hP : ∀ a : ℝ, ∏ i ∈ Finset.univ.erase e,
              (if i ∈ T then Function.update z e a i else 1 - Function.update z e a i)
              = ∏ i ∈ Finset.univ.erase e, (if i ∈ T then z i else 1 - z i) := by
            intro a
            apply Finset.prod_congr rfl
            intro i hi
            have : i ≠ e := Finset.ne_of_mem_erase hi
            simp [Function.update_of_ne this]
          rw [hP, hP]
          simp only [Function.update_self, Finset.erase_insert hjT, Finset.erase_eq_of_notMem hjT,
            Finset.insert_eq_of_mem (Finset.mem_insert_self e T)]
          ring
        have hanti : ∀ e : E, ∀ S T : Finset E, S ⊆ T →
            (fun S => f (insert e S) - f (S.erase e)) T ≤ (fun S => f (insert e S) - f (S.erase e)) S := by
          intro e S T hST
          have h := hf (insert e S) (T.erase e)
          have h1 : insert e S ∪ T.erase e = insert e T := by
            ext a
            have := @hST a
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hae : a = e <;> simp_all <;> tauto
          have h2 : insert e S ∩ T.erase e = S.erase e := by
            ext a
            have := @hST a
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            by_cases hae : a = e <;> simp_all <;> tauto
          rw [h1, h2] at h
          simp only
          linarith
        have hpd : ∀ (z : E → ℝ) (e : E), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
            partialDeriv f z e = F f (Function.update z e 1) - F f (Function.update z e 0) := by
          intro z e hz
          unfold partialDeriv
          congr 2
          · funext i
            by_cases h : i = e
            · subst h; simp [ind, (hz i).2]
            · simp [ind, h, Function.update_of_ne h, (hz i).1]
          · funext i
            by_cases h : i = e
            · subst h; simp [ind, (hz i).1]
            · simp [ind, h, Function.update_of_ne h, (hz i).2]
        have hl1upd : ∀ (x : E → ℝ) (m : ℝ) (a : E), l1 (fun i => x i + m * ind {a} i) = l1 x + m := by
          intro x m a
          unfold l1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [ind]
        have inv : ∀ (L : List E) (x0 : E → ℝ), L.Nodup → (∀ i, 0 ≤ x0 i ∧ x0 i ≤ 1) →
            (∀ i ∈ L, x0 i = 0) → l1 x0 ≤ k →
            (∀ i, 0 ≤ L.foldl (alg3Step f k p c τ) x0 i ∧ L.foldl (alg3Step f k p c τ) x0 i ≤ 1) ∧
            (∀ i, x0 i ≤ L.foldl (alg3Step f k p c τ) x0 i) ∧
            l1 x0 ≤ l1 (L.foldl (alg3Step f k p c τ) x0) ∧ l1 (L.foldl (alg3Step f k p c τ) x0) ≤ k ∧
            (∀ e ∈ L, L.foldl (alg3Step f k p c τ) x0 e ≤ 0 → l1 (L.foldl (alg3Step f k p c τ) x0) < k →
              ∃ z : E → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, z i ≤ L.foldl (alg3Step f k p c τ) x0 i) ∧
                partialDeriv f z e < c * τ / k) := by
          intro L
          induction L with
          | nil =>
            intro x0 _ h0 _ hl
            simp only [List.foldl_nil]
            refine ⟨h0, fun i => le_refl _, le_refl _, hl, ?_⟩
            intro e he; simp at he
          | cons a L ih =>
            intro x0 hnd h0 hz hl
            simp only [List.foldl_cons]
            obtain ⟨haL, hndL⟩ := List.nodup_cons.1 hnd
            have hza : x0 a = 0 := hz a List.mem_cons_self
            set m := min p ((k : ℝ) - l1 x0) with hm
            have hm0 : 0 ≤ m := le_min hp0.le (by linarith)
            have hmp : m ≤ p := min_le_left _ _
            have hstep : (alg3Step f k p c τ x0 a = x0 ∧ partialDeriv f x0 a < c * τ / k) ∨
                (alg3Step f k p c τ x0 a = fun i => x0 i + m * ind {a} i) := by
              unfold alg3Step
              split_ifs with h
              · right; rfl
              · left; exact ⟨rfl, lt_of_not_ge h⟩
            set x1 := alg3Step f k p c τ x0 a with hx1
            have hx1b : (∀ i, 0 ≤ x1 i ∧ x1 i ≤ 1) ∧ (∀ i, x0 i ≤ x1 i) ∧ l1 x0 ≤ l1 x1 ∧
                l1 x1 ≤ k ∧ (∀ i ∈ L, x1 i = 0) := by
              rcases hstep with ⟨h1, _⟩ | h1
              · rw [h1]
                exact ⟨h0, fun i => le_refl _, le_refl _, hl, fun i hi => hz i (List.mem_cons_of_mem a hi)⟩
              · rw [h1, hl1upd]
                refine ⟨?_, ?_, by linarith, by linarith [min_le_right p ((k : ℝ) - l1 x0)], ?_⟩
                · intro i
                  by_cases hia : i = a
                  · subst hia; simp [ind, hza]; constructor <;> linarith
                  · simp [ind, hia]; exact h0 i
                · intro i
                  have : 0 ≤ ind {a} i := by unfold ind; split_ifs <;> norm_num
                  nlinarith
                · intro i hi
                  have hia : i ≠ a := fun h => haL (h ▸ hi)
                  simp [ind, hia]; exact hz i (List.mem_cons_of_mem a hi)
            obtain ⟨hb1, hle1, hl1a, hl1b, hz1⟩ := hx1b
            obtain ⟨hb', hle', hl1a', hl1b', hd'⟩ := ih x1 hndL hb1 hz1 hl1b
            refine ⟨hb', fun i => le_trans (hle1 i) (hle' i), le_trans hl1a hl1a', hl1b', ?_⟩
            intro e he hxe hlt
            rcases List.mem_cons.1 he with rfl | heL
            · rcases hstep with ⟨h1, hlt'⟩ | h1
              · exact ⟨x0, h0, fun i => le_trans (hle1 i) (hle' i), hlt'⟩
              · exfalso
                have : x1 e ≤ 0 := le_trans (hle' e) hxe
                rw [h1] at this
                simp [ind, hza] at this
                have hmz : m = 0 := le_antisymm this hm0
                have : (k : ℝ) - l1 x0 ≤ 0 := by
                  rcases min_choice p ((k : ℝ) - l1 x0) with h | h
                  · rw [hm, h] at hmz; linarith
                  · rw [hm, h] at hmz; linarith
                linarith
            · exact hd' e heL hxe hlt
        have hxh : xh = σ.foldl (alg3Step f k p c τ) (fun _ => 0) := rfl
        have hl10 : l1 (fun _ : E => (0 : ℝ)) = 0 := by simp [l1]
        obtain ⟨hxb, -, -, -, hdx⟩ := inv σ (fun _ => 0) hσ.1 (fun i => by norm_num)
          (fun i _ => rfl) (by rw [hl10]; exact Nat.cast_nonneg k)
        rw [← hxh] at hxb hdx
        set Z := O \ supp xh with hZ
        have hZ0 : ∀ e ∈ Z, xh e = 0 := by
          intro e he
          rw [hZ, Finset.mem_sdiff] at he
          have : ¬ 0 < xh e := by simpa [supp] using he.2
          linarith [(hxb e).1]
        have hbound : ∀ e ∈ Z, F f (Function.update xh e 1) - F f (Function.update xh e 0)
            < c * τ / k := by
          intro e he
          obtain ⟨z, hzb, hzle, hzlt⟩ := hdx e (hσ.2 e) (le_of_eq (hZ0 e he)) hl1
          rw [hpd z e hzb, hD] at hzlt
          rw [hD]
          exact lt_of_le_of_lt (mono _ (hanti e) z xh hzb hxb hzle) hzlt
        have tele : ∀ A : Finset E, A ⊆ Z → F f (fun i => xh i + ind A i) - F f xh ≤
            ∑ e ∈ A, (F f (Function.update xh e 1) - F f (Function.update xh e 0)) := by
          intro A
          induction A using Finset.induction_on with
          | empty => intro _; simp [ind]
          | insert e A heA ih =>
            intro hsub
            have hA : A ⊆ Z := fun i hi => hsub (Finset.mem_insert_of_mem hi)
            have heZ : e ∈ Z := hsub (Finset.mem_insert_self e A)
            have hxe := hZ0 e heZ
            rw [Finset.sum_insert heA]
            have hyb : ∀ i, 0 ≤ xh i + ind A i ∧ xh i + ind A i ≤ 1 := by
              intro i
              by_cases hi : i ∈ A
              · simp [ind, hi, hZ0 i (hA hi)]
              · simp [ind, hi]; exact hxb i
            have h1 : (fun i => xh i + ind (insert e A) i) =
                Function.update (fun i => xh i + ind A i) e 1 := by
              funext i
              by_cases hi : i = e
              · subst hi; simp [ind, heA, hxe]
              · simp [ind, hi, Function.update_of_ne hi]
            have h2 : (fun i => xh i + ind A i) =
                Function.update (fun i => xh i + ind A i) e 0 := by
              funext i
              by_cases hi : i = e
              · subst hi; simp [ind, heA, hxe]
              · simp [Function.update_of_ne hi]
            have h3 : F f (fun i => xh i + ind (insert e A) i) - F f (fun i => xh i + ind A i)
                ≤ F f (Function.update xh e 1) - F f (Function.update xh e 0) := by
              rw [h1]
              conv_lhs => rw [h2]
              rw [Function.update_idem, hD, hD]
              apply mono _ (hanti e) xh _ hxb hyb
              intro i
              have : 0 ≤ ind A i := by unfold ind; split_ifs <;> norm_num
              linarith
            linarith [ih hA]
        have hsum : ∑ e ∈ Z, (F f (Function.update xh e 1) - F f (Function.update xh e 0))
            ≤ ∑ e ∈ Z, c * τ / k := Finset.sum_le_sum fun e he => (hbound e he).le
        have := tele Z (le_refl _)
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hb : b * c * τ = (Z.card : ℝ) * (c * τ / k) := by
          simp only [b, hZ]; ring
        rw [hb]
        linarith
