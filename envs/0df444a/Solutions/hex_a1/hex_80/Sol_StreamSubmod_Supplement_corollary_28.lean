-- Prove2me | solution 1 for StreamSubmod.Supplement.corollary_28
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:01:22.560544+00:00
-- url     : https://prove2.me/submissions/e85b1945-f475-4cd4-b317-2db6a69f7a07

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_c9.hex_fd.Def_StreamSubmod_IsApproxOffline
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_8d.hex_bf.Def_StreamSubmod_Supplement_IsRounding
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Corollary 28 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.26): if `‖x̂‖₁ < k` and
`c` is set to `α(1 − p)/(α + 1)`, then `E[max{f(S₁), f(S₂)}] ≥ (1 − p)ατ/(α + 1)`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. The output of Algorithm 3 is the better of `S₁ = R ω' x̂` (rounding with seed `ω'`, law
`ν`) and `S₂ = Off ω (supp x̂)` (OfflineAlg with seed `ω`, law `μ`); the two seeds are
independent, and the expectation is `Σ_ω Σ_ω' μ(ω) ν(ω') f(output)`. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (Off : Ω → Finset E → Finset E) (hOff : IsApproxOffline f k α μ Off)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (R : Ω' → (E → ℝ) → Finset E)
    (hR : IsRounding f k ν R)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ) :
    let c := α * (1 - p) / (α + 1)
    l1 (alg3Run f k p c τ σ) < (k : ℝ) →
      (1 - p) * α * τ / (α + 1) ≤
        ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
          intro c hl1
          obtain ⟨Q, hQ⟩ : ∃ Q : (Finset E → ℝ) → Finset E → ℝ → ℝ, ∀ g T q, Q g T q =
              ∑ S ∈ T.powerset, g S * q ^ S.card * (1 - q) ^ (T.card - S.card) := ⟨_, fun _ _ _ => rfl⟩
          have Q0 : ∀ g g' T q, 0 ≤ q → q ≤ 1 → (∀ S ⊆ T, g S ≤ g' S) → Q g T q ≤ Q g' T q := by
            intro g g' T q h0 h1 h
            rw [hQ, hQ]
            apply Finset.sum_le_sum
            intro S hS
            have := h S (Finset.mem_powerset.1 hS)
            have h2 : 0 ≤ q ^ S.card * (1 - q) ^ (T.card - S.card) :=
              mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
            nlinarith
          have Qeq : ∀ g g' T q, (∀ S ⊆ T, g S = g' S) → Q g T q = Q g' T q := by
            intro g g' T q h
            rw [hQ, hQ]
            apply Finset.sum_congr rfl
            intro S hS
            rw [h S (Finset.mem_powerset.1 hS)]
          have Qlin : ∀ (g g' : Finset E → ℝ) (a a' : ℝ) T q,
              Q (fun S => a * g S + a' * g' S) T q = a * Q g T q + a' * Q g' T q := by
            intro g g' a a' T q
            rw [hQ, hQ, hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro S _
            ring
          have Qconst : ∀ (a : ℝ) T q, Q (fun _ => a) T q = a := by
            intro a T q
            rw [hQ]
            have := Finset.sum_pow_mul_eq_add_pow q (1 - q) T
            simp only [add_sub_cancel, one_pow] at this
            calc ∑ S ∈ T.powerset, a * q ^ S.card * (1 - q) ^ (T.card - S.card)
                = a * ∑ S ∈ T.powerset, q ^ S.card * (1 - q) ^ (T.card - S.card) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
              _ = a := by rw [this, mul_one]
          have Qempty : ∀ g q, Q g ∅ q = g ∅ := by
            intro g q
            rw [hQ]; simp
          have Q1 : ∀ g T q e, e ∉ T →
              Q g (insert e T) q = q * Q (fun S => g (insert e S)) T q + (1 - q) * Q g T q := by
            intro g T q e he
            rw [hQ, Finset.sum_powerset_insert he, hQ, hQ, Finset.mul_sum, Finset.mul_sum, add_comm,
              Finset.card_insert_of_notMem he]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro S hS
            · have h1 := Finset.card_le_card (Finset.mem_powerset.1 hS)
              have heS : e ∉ S := fun h => he (Finset.mem_powerset.1 hS h)
              rw [Finset.card_insert_of_notMem heS,
                show T.card + 1 - (S.card + 1) = T.card - S.card by omega]
              ring
            · have h1 := Finset.card_le_card (Finset.mem_powerset.1 hS)
              rw [show T.card + 1 - S.card = T.card - S.card + 1 by omega]
              ring
          have Q3 : ∀ q, 0 ≤ q → q ≤ 1 → ∀ T (g : Finset E → ℝ),
              (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) → (1 - q) * g ∅ + q * g T ≤ Q g T q := by
            intro q h0 h1 T
            induction T using Finset.induction_on with
            | empty => intro g _; rw [Qempty]; exact le_of_eq (by ring)
            | insert e T he ih =>
              intro g hg
              rw [Q1 g T q e he]
              have i1 := ih (fun S => g (insert e S)) (by
                intro X Y
                have := hg (insert e X) (insert e Y)
                rwa [← Finset.insert_union_distrib, ← Finset.insert_inter_distrib] at this)
              have i2 := ih g hg
              have key := hg {e} T
              rw [← Finset.insert_eq, Finset.singleton_inter_of_notMem he] at key
              rw [insert_empty_eq] at i1
              have hq : 0 ≤ q * (1 - q) := mul_nonneg h0 (by linarith)
              nlinarith [mul_le_mul_of_nonneg_left i1 h0, mul_le_mul_of_nonneg_left i2 (by linarith : (0:ℝ) ≤ 1 - q),
                mul_le_mul_of_nonneg_left key hq]
          have Q4 : ∀ q, 0 ≤ q → q ≤ 1 → ∀ D : Finset E → ℝ, (∀ X Y, X ⊆ Y → D Y ≤ D X) →
              ∀ W T', Q D (T' ∪ W) q ≤ Q D T' q := by
            intro q h0 h1 D hD W
            induction W using Finset.induction_on with
            | empty => intro T'; simp
            | insert j W hj ih =>
              intro T'
              rw [Finset.union_insert]
              by_cases hm : j ∈ T' ∪ W
              · rw [Finset.insert_eq_of_mem hm]; exact ih T'
              · rw [Q1 _ _ _ _ hm]
                have hm := Q0 (fun S => D (insert j S)) D (T' ∪ W) q h0 h1
                  (fun S _ => hD _ _ (Finset.subset_insert _ _))
                have := ih T'
                linarith [mul_le_mul_of_nonneg_left hm h0]
          have Q4' : ∀ q, 0 ≤ q → q ≤ 1 → ∀ D : Finset E → ℝ, (∀ X Y, X ⊆ Y → D Y ≤ D X) →
              ∀ T T', T' ⊆ T → Q D T q ≤ Q D T' q := by
            intro q h0 h1 D hD T T' h
            have := Q4 q h0 h1 D hD T T'
            rwa [Finset.union_eq_right.2 h] at this
          have Q5 : ∀ q, 0 ≤ q → q ≤ 1 → ∀ U (D : Finset E → ℝ), (∀ X Y, X ⊆ Y → D Y ≤ D X) →
              ∀ V, Disjoint V U → Q (fun S => D (S ∪ U)) V q ≤ Q D (V ∪ U) q := by
            intro q h0 h1 U
            induction U using Finset.induction_on with
            | empty => intro D _ V _; simp
            | insert u U hu ih =>
              intro D hD V hV
              have hV' : Disjoint V U := Disjoint.mono_right (Finset.subset_insert _ _) hV
              have huV : u ∉ V ∪ U := by
                rw [Finset.mem_union, not_or]
                exact ⟨fun h => Finset.disjoint_left.1 hV h (Finset.mem_insert_self _ _), hu⟩
              rw [Finset.union_insert, Q1 D (V ∪ U) q u huV]
              have i := ih (fun S => D (insert u S))
                (fun X Y h => hD _ _ (Finset.insert_subset_insert _ h)) V hV'
              have e1 : Q (fun S => D (S ∪ insert u U)) V q = Q (fun S => D (insert u (S ∪ U))) V q :=
                Qeq _ _ _ _ (fun S _ => by rw [Finset.union_insert])
              have m := Q0 (fun S => D (insert u S)) D (V ∪ U) q h0 h1
                  (fun S _ => hD _ _ (Finset.subset_insert _ _))
              rw [e1]
              linarith [mul_le_mul_of_nonneg_left m (by linarith : (0:ℝ) ≤ 1 - q)]
          have Q6 : ∀ b q C (g : Finset E → ℝ), Q g C (b * q) = Q (fun S => Q g S b) C q := by
            intro b q C
            induction C using Finset.induction_on with
            | empty => intro g; rw [Qempty, Qempty, Qempty]
            | insert e C he ih =>
              intro g
              rw [Q1 g C (b * q) e he, Q1 _ C q e he, ih, ih,
                Qeq (fun S => Q g (insert e S) b)
                  (fun S => b * Q (fun S' => g (insert e S')) S b + (1 - b) * Q g S b) C q
                  (fun S hS => Q1 g S b e (fun h => he (hS h))), Qlin]
              ring
          have Q7 : ∀ b q, 0 ≤ b → b ≤ 1 → 0 ≤ q → q ≤ 1 → ∀ C (g : Finset E → ℝ),
              (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) →
              (1 - b) * g ∅ + b * Q g C q ≤ Q g C (b * q) := by
            intro b q hb0 hb1 hq0 hq1 C g hg
            rw [Q6]
            calc (1 - b) * g ∅ + b * Q g C q = Q (fun S => (1 - b) * (fun _ => g ∅) S + b * g S) C q := by
                  rw [Qlin, Qconst]
              _ ≤ Q (fun S => Q g S b) C q :=
                  Q0 _ _ _ _ hq0 hq1 (fun S _ => by dsimp only; exact Q3 b hb0 hb1 S g hg)
          have CV : ∀ (U V : Finset E) (q : ℝ), Disjoint U V →
              F f (fun i => if i ∈ U then 1 else if i ∈ V then q else 0) =
                Q (fun S => f (S ∪ U)) V q := by
            intro U V q hUV
            set x : E → ℝ := fun i => if i ∈ U then 1 else if i ∈ V then q else 0 with hx
            have hinj : Set.InjOn (fun S => S ∪ U) (V.powerset : Set (Finset E)) := by
              intro S1 h1 S2 h2 h
              have d1 : Disjoint S1 U := Disjoint.mono_left (Finset.mem_powerset.1 h1) hUV.symm
              have d2 : Disjoint S2 U := Disjoint.mono_left (Finset.mem_powerset.1 h2) hUV.symm
              have := congrArg (fun S => S \ U) h
              simp only at this
              rwa [Finset.union_sdiff_cancel_right d1, Finset.union_sdiff_cancel_right d2] at this
            have hprod : ∀ S' ⊆ V, (∏ i, (if i ∈ S' ∪ U then x i else 1 - x i)) =
                q ^ S'.card * (1 - q) ^ (V.card - S'.card) := by
              intro S' hS'
              have hw : ∀ i, (if i ∈ S' ∪ U then x i else 1 - x i) =
                  (if i ∈ S' then q else 1) * (if i ∈ V \ S' then 1 - q else 1) := by
                intro i
                by_cases h1 : i ∈ U
                · have h2 : i ∉ V := Finset.disjoint_left.1 hUV h1
                  have h3 : i ∉ S' := fun h => h2 (hS' h)
                  simp [hx, h1, h2, h3]
                · by_cases h2 : i ∈ S'
                  · have h3 : i ∈ V := hS' h2
                    simp [hx, h1, h2, h3]
                  · by_cases h3 : i ∈ V <;> simp [hx, h1, h2, h3]
              rw [Finset.prod_congr rfl (fun i _ => hw i), Finset.prod_mul_distrib, Finset.prod_ite_mem,
                Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.prod_const,
                Finset.prod_const, Finset.card_sdiff_of_subset hS']
            have hzero : ∀ S ∉ V.powerset.image (fun S => S ∪ U),
                (∏ i, (if i ∈ S then x i else 1 - x i)) = 0 := by
              intro S hS
              by_cases hU : U ⊆ S
              · by_cases hV : S ⊆ U ∪ V
                · exfalso; apply hS
                  rw [Finset.mem_image]
                  refine ⟨S \ U, ?_, Finset.sdiff_union_of_subset hU⟩
                  rw [Finset.mem_powerset]
                  intro i hi
                  rw [Finset.mem_sdiff] at hi
                  exact (Finset.mem_union.1 (hV hi.1)).resolve_left hi.2
                · obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.1 hV
                  apply Finset.prod_eq_zero (Finset.mem_univ i)
                  rw [Finset.mem_union, not_or] at hi2
                  simp [hx, hi1, hi2.1, hi2.2]
              · obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.1 hU
                apply Finset.prod_eq_zero (Finset.mem_univ u)
                simp [hx, hu1, hu2]
            rw [hQ, F, ← Finset.sum_subset (Finset.subset_univ (V.powerset.image (fun S => S ∪ U)))
              (fun S _ hS => by rw [hzero S hS, mul_zero]), Finset.sum_image hinj]
            apply Finset.sum_congr rfl
            intro S hS
            rw [hprod S (Finset.mem_powerset.1 hS), mul_assoc]
          have hl1vec : ∀ T : Finset E, l1 (fun i => if i ∈ T then p else 0) = p * T.card := by
            intro T
            unfold l1
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            ring
          have hl1add : ∀ (x : E → ℝ) (m : ℝ) e, l1 (fun i => x i + m * ind {e} i) = l1 x + m := by
            intro x m e
            unfold l1
            rw [Finset.sum_add_distrib]
            simp [ind]
          obtain ⟨P, hP⟩ : ∃ P : (E → ℝ) → Finset E → Prop, ∀ x D, P x D ↔
              ((k : ℝ) ≤ l1 x ∨ ∃ T ⊆ D, x = (fun i => if i ∈ T then p else 0) ∧
                ∀ e ∈ D, e ∉ T → ∃ T' ⊆ T, e ∉ T' ∧
                  partialDeriv f (fun i => if i ∈ T' then p else 0) e < c * τ / k) :=
            ⟨_, fun _ _ => Iff.rfl⟩
          have step : ∀ x D e, P x D → e ∉ D → P (alg3Step f k p c τ x e) (insert e D) := by
            intro x D e hx he
            rw [hP] at hx ⊢
            rcases hx with hge | ⟨T, hTD, rfl, hrej⟩
            · left
              unfold alg3Step
              split_ifs
              · rw [hl1add, min_eq_right (by linarith)]
                linarith
              · exact hge
            · unfold alg3Step
              split_ifs with htest
              · have heT : e ∉ T := fun h => he (hTD h)
                rw [hl1vec]
                by_cases hm : p ≤ k - p * T.card
                · right
                  rw [min_eq_left hm]
                  refine ⟨insert e T, Finset.insert_subset_insert e hTD, ?_, ?_⟩
                  · funext i
                    by_cases hi : i = e
                    · subst hi; simp [ind, heT]
                    · simp [ind, hi]
                  · intro e' he' he'T
                    rw [Finset.mem_insert, not_or] at he'T
                    rw [Finset.mem_insert] at he'
                    obtain ⟨T', h1, h2, h3⟩ := hrej e' (he'.resolve_left he'T.1) he'T.2
                    exact ⟨T', h1.trans (Finset.subset_insert _ _), h2, h3⟩
                · left
                  push_neg at hm
                  rw [min_eq_right hm.le, hl1add, hl1vec]
                  linarith
              · right
                refine ⟨T, hTD.trans (Finset.subset_insert _ _), rfl, ?_⟩
                intro e' he' he'T
                rw [Finset.mem_insert] at he'
                rcases he' with rfl | he'
                · exact ⟨T, subset_rfl, he'T, lt_of_not_ge htest⟩
                · exact hrej e' he' he'T
          have fold : ∀ L : List E, ∀ x D, P x D → L.Nodup → (∀ e ∈ L, e ∉ D) →
              P (L.foldl (alg3Step f k p c τ) x) (D ∪ L.toFinset) := by
            intro L
            induction L with
            | nil => intro x D h _ _; simpa using h
            | cons a L ih =>
              intro x D h hnd hdis
              rw [List.foldl_cons]
              have := ih (alg3Step f k p c τ x a) (insert a D)
                (step x D a h (hdis a (by simp))) (List.nodup_cons.1 hnd).2 (by
                  intro e he
                  rw [Finset.mem_insert]
                  rintro (rfl | h')
                  · exact (List.nodup_cons.1 hnd).1 he
                  · exact hdis e (List.mem_cons_of_mem _ he) h')
              rwa [List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
          have hinit : P (fun _ => 0) ∅ := by
            rw [hP]; right
            exact ⟨∅, subset_rfl, by funext i; simp, by simp⟩
          have hfin := fold σ (fun _ => 0) ∅ hinit hσ.1 (by simp)
          have huniv : (∅ : Finset E) ∪ σ.toFinset = Finset.univ := by
            rw [Finset.empty_union, Finset.eq_univ_iff_forall]
            intro e; rw [List.mem_toFinset]; exact hσ.2 e
          rw [huniv, hP] at hfin
          have hrun : alg3Run f k p c τ σ = σ.foldl (alg3Step f k p c τ) (fun _ => 0) := rfl
          rw [← hrun] at hfin
          obtain ⟨T, -, hxT, hrej⟩ := hfin.resolve_left (not_le.2 hl1)
          set xh := alg3Run f k p c τ σ with hxh
          clear_value xh
          have hcdef : c = α * (1 - p) / (α + 1) := rfl
          clear_value c
          have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
          obtain ⟨De, hDe⟩ : ∃ De : E → Finset E → ℝ, ∀ e S, De e S = f (insert e S) - f (S.erase e) :=
            ⟨_, fun _ _ => rfl⟩
          have hDanti : ∀ e, ∀ X Y : Finset E, X ⊆ Y → De e Y ≤ De e X := by
            intro e X Y hXY
            have u1 : insert e X ∪ Y.erase e = insert e Y := by
              ext i; by_cases hi : i = e
              · simp [hi]
              · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, hi, false_or, ne_eq,
                  not_false_eq_true, true_and]
                exact ⟨fun h => h.elim (fun h => hXY h) id, fun h => Or.inr h⟩
            have u2 : insert e X ∩ Y.erase e = X.erase e := by
              ext i; by_cases hi : i = e
              · simp [hi]
              · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hi, false_or, ne_eq,
                  not_false_eq_true, true_and]
                exact ⟨fun h => h.1, fun h => ⟨h, hXY h⟩⟩
            have := hf (insert e X) (Y.erase e)
            rw [u1, u2] at this
            rw [hDe, hDe]; linarith
          have subW : ∀ W : Finset E, ∀ X Y : Finset E,
              f ((X ∪ Y) ∪ W) + f ((X ∩ Y) ∪ W) ≤ f (X ∪ W) + f (Y ∪ W) := by
            intro W X Y
            have e1 : (X ∪ W) ∪ (Y ∪ W) = (X ∪ Y) ∪ W := (Finset.union_union_distrib_right X Y W).symm
            have e2 : (X ∪ W) ∩ (Y ∪ W) = (X ∩ Y) ∪ W := (Finset.inter_union_distrib_right X Y W).symm
            have := hf (X ∪ W) (Y ∪ W)
            rwa [e1, e2] at this
          have rejQ : ∀ e, e ∉ T → ∃ T' ⊆ T, e ∉ T' ∧ Q (De e) T' p < c * τ / k := by
            intro e heT
            obtain ⟨T', hT'T, heT', hlt⟩ := hrej e (Finset.mem_univ e) heT
            refine ⟨T', hT'T, heT', ?_⟩
            have hmax : (fun i => max ((fun i => if i ∈ T' then p else 0) i) (ind {e} i)) =
                (fun i => if i ∈ ({e} : Finset E) then 1 else if i ∈ T' then p else 0) := by
              funext i
              by_cases hi : i = e
              · subst hi; simp [ind, heT']
              · simp only [ind, Finset.mem_singleton, hi, if_false]
                split_ifs <;> simp [hp0.le]
            have hmin : (fun i => min ((fun i => if i ∈ T' then p else 0) i)
                  (ind (Finset.univ \ {e}) i)) =
                (fun i => if i ∈ (∅ : Finset E) then 1 else if i ∈ T' then p else 0) := by
              funext i
              by_cases hi : i = e
              · subst hi; simp [ind, heT']
              · simp only [ind, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, hi,
                  not_false_eq_true, and_self, if_true, Finset.notMem_empty, if_false]
                split_ifs <;> simp [hp1.le]
            unfold partialDeriv at hlt
            rw [hmax, hmin, CV _ _ _ (Finset.disjoint_singleton_left.2 heT'),
              CV _ _ _ (Finset.disjoint_empty_left _)] at hlt
            have hq := Qlin (fun S => f (S ∪ {e})) (fun S => f (S ∪ ∅)) 1 (-1) T' p
            have hq2 : Q (De e) T' p = Q (fun S => 1 * f (S ∪ {e}) + (-1) * f (S ∪ ∅)) T' p := by
              apply Qeq
              intro S hS
              have heS : e ∉ S := fun h => heT' (hS h)
              rw [hDe, Finset.erase_eq_of_notMem heS]
              simp only [Finset.union_empty, Finset.union_singleton]
              ring
            rw [hq2, hq]; linarith
          have L25 : ∀ U V : Finset E, Disjoint V U → V ∪ U = T → ∀ B' : Finset E, (∀ e ∈ B', e ∉ T) →
              Q (fun S => f (S ∪ (U ∪ B'))) V p ≤ Q (fun S => f (S ∪ U)) V p + B'.card * (c * τ / k) := by
            intro U V hVU hVUT B'
            induction B' using Finset.induction_on with
            | empty => intro _; simp
            | insert e B' he ih =>
              intro hB
              have heT : e ∉ T := hB e (Finset.mem_insert_self _ _)
              have ih' := ih (fun x hx => hB x (Finset.mem_insert_of_mem hx))
              obtain ⟨T', hT'T, heT', hlt⟩ := rejQ e heT
              have hUT : U ⊆ T := hVUT ▸ Finset.subset_union_right
              have hVT : V ⊆ T := hVUT ▸ Finset.subset_union_left
              have hpt : ∀ S ⊆ V, f (S ∪ (U ∪ insert e B')) ≤
                  1 * f (S ∪ (U ∪ B')) + 1 * De e (S ∪ U) := by
                intro S hS
                have hnot : e ∉ S ∪ (U ∪ B') := by
                  simp only [Finset.mem_union, not_or]
                  exact ⟨fun h => heT (hVT (hS h)), fun h => heT (hUT h), he⟩
                have h1 : S ∪ (U ∪ insert e B') = insert e (S ∪ (U ∪ B')) := by
                  rw [Finset.union_insert, Finset.union_insert]
                have h2 := hDanti e (S ∪ U) (S ∪ (U ∪ B'))
                  (Finset.union_subset_union (le_refl S) Finset.subset_union_left)
                rw [hDe e (S ∪ (U ∪ B')), Finset.erase_eq_of_notMem hnot] at h2
                rw [h1]; linarith
              have hq := Qlin (fun S => f (S ∪ (U ∪ B'))) (fun S => De e (S ∪ U)) 1 1 V p
              beta_reduce at hq
              have s1 := Q0 _ _ V p hp0.le hp1.le hpt
              rw [hq] at s1
              have s2 := Q5 p hp0.le hp1.le U (De e) (hDanti e) V hVU
              rw [hVUT] at s2
              have s3 := Q4' p hp0.le hp1.le (De e) (hDanti e) T T' hT'T
              rw [Finset.card_insert_of_notMem he]
              push_cast
              linarith
          obtain ⟨O, hOmem, hOeq⟩ := Finset.exists_mem_eq_sup'
            (s := Finset.univ.filter fun S : Finset E => S.card ≤ k) ⟨∅, by simp⟩ f
          have hOk : O.card ≤ k := (Finset.mem_filter.1 hOmem).2
          have hτO : τ ≤ f O := by
            have := hτ1; unfold optVal at this; rw [hOeq] at this; exact this
          set A := O ∩ T with hA
          set B := O \ T with hB
          set C := T \ O with hC
          clear_value A B C
          have hBT : ∀ e ∈ B, e ∉ T := fun e he => by rw [hB] at he; exact (Finset.mem_sdiff.1 he).2
          have hAB : A ∪ B = O := by rw [hA, hB, Finset.union_comm]; exact Finset.sdiff_union_inter O T
          have hABi : A ∩ B = ∅ := by rw [hA, hB]; ext; simp
          have hcardO : A.card + B.card = O.card := by
            rw [← hAB, Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hABi)]
          -- chain (1)
          have hxvec : xh = (fun i => if i ∈ (∅ : Finset E) then 1 else if i ∈ T then p else 0) := by
            rw [hxT]; funext i; simp
          have hFx : F f xh = Q (fun S => f (S ∪ ∅)) T p := by
            rw [hxvec]; exact CV _ _ _ (Finset.disjoint_empty_left _)
          have l1a := L25 ∅ T (Finset.disjoint_empty_right _) (Finset.union_empty _) B hBT
          have l1b := Q3 p hp0.le hp1.le T (fun S => f (S ∪ (∅ ∪ B))) (subW (∅ ∪ B))
          beta_reduce at l1b
          simp only [Finset.empty_union] at l1b l1a
          have hF1 : (1 - p) * f B - B.card * (c * τ / k) ≤ F f xh := by
            rw [hFx]
            have := mul_nonneg hp0.le (hf0 (T ∪ B))
            linarith
          -- chain (2)
          have hCA : Disjoint C A := by
            rw [hC, hA, Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T O
          have hCAT : C ∪ A = T := by rw [hC, hA, Finset.inter_comm]; exact Finset.sdiff_union_inter T O
          have l2a := L25 A C hCA hCAT B hBT
          have l2b := Q3 p hp0.le hp1.le C (fun S => f (S ∪ (A ∪ B))) (subW (A ∪ B))
          beta_reduce at l2b
          rw [Finset.empty_union, hAB] at l2b
          have hG : (1 - p) * f O - B.card * (c * τ / k) ≤ Q (fun S => f (S ∪ A)) C p := by
            have := mul_nonneg hp0.le (hf0 (C ∪ O))
            rw [hAB] at l2a
            linarith
          obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (B.card : ℝ) / k := ⟨_, rfl⟩
          have hb0 : 0 ≤ b := by rw [hbdef]; exact div_nonneg (Nat.cast_nonneg _) hkpos.le
          have hBk : B.card ≤ k := by omega
          have hb1 : b ≤ 1 := by
            rw [hbdef, div_le_one hkpos]; exact_mod_cast hBk
          have hBc : (B.card : ℝ) * (c * τ / k) = b * c * τ := by rw [hbdef]; ring
          rw [hBc] at hG hF1
          have hconc := Q7 b p hb0 hb1 hp0.le hp1.le C (fun S => f (S ∪ A)) (subW A)
          beta_reduce at hconc
          rw [Finset.empty_union] at hconc
          obtain ⟨y, hy⟩ : ∃ y : E → ℝ, y = fun i => if i ∈ A then 1 else if i ∈ C then b * p else 0 :=
            ⟨_, rfl⟩
          have hFy : F f y = Q (fun S => f (S ∪ A)) C (b * p) := by rw [hy]; exact CV A C (b * p) hCA.symm
          have hFy2 : (1 - b) * f A + b * ((1 - p) * f O - b * c * τ) ≤ F f y := by
            rw [hFy]; linarith [mul_le_mul_of_nonneg_left hG hb0]
          -- rounding / offline
          have hbp1 : b * p ≤ 1 := by
            calc b * p ≤ 1 * 1 := mul_le_mul hb1 hp1.le hp0.le zero_le_one
              _ = 1 := one_mul 1
          have hy0 : ∀ i, 0 ≤ y i := by
            intro i; rw [hy]; dsimp only; split_ifs
            · exact zero_le_one
            · exact mul_nonneg hb0 hp0.le
            · exact le_rfl
          have hy1 : ∀ i, y i ≤ 1 := by
            intro i; rw [hy]; dsimp only; split_ifs <;> linarith
          have hpT : p * T.card < k := by rw [← hl1vec, ← hxT]; exact hl1
          have hl1y : l1 y ≤ k := by
            have : l1 y = A.card + b * p * C.card := by
              unfold l1
              have hsplit : ∀ i, y i = (if i ∈ A then (1:ℝ) else 0) + (if i ∈ C then b * p else 0) := by
                intro i; rw [hy]; dsimp only
                by_cases h1 : i ∈ A
                · have : i ∉ C := fun h => Finset.disjoint_left.1 hCA h h1
                  simp [h1, this]
                · simp [h1]
              rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_ite_mem,
                Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.sum_const,
                Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
              ring
            rw [this]
            have hCT : (C.card : ℝ) ≤ T.card := by
              exact_mod_cast Finset.card_le_card (by rw [hC]; exact Finset.sdiff_subset)
            have h1 : b * p * C.card ≤ b * k := by
              have : p * C.card ≤ k := by
                have := mul_le_mul_of_nonneg_left hCT hp0.le
                linarith
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hb0
            have h2 : b * k = B.card := by rw [hbdef]; exact div_mul_cancel₀ _ hkpos.ne'
            have h3 : ((A.card : ℝ) + B.card) ≤ k := by exact_mod_cast (hcardO ▸ hOk)
            linarith
          have hsuppy : supp y ⊆ T := by
            intro i hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hy] at hi; dsimp only at hi
            split_ifs at hi with h1 h2
            · rw [hA] at h1; exact (Finset.mem_inter.1 h1).2
            · rw [hC] at h2; exact (Finset.mem_sdiff.1 h2).1
            · exact absurd hi (lt_irrefl 0)
          have hsuppx : supp xh = T := by
            rw [hxT]; ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h <;> simp [h, hp0]
          have hxi : ∀ i, xh i = if i ∈ T then p else 0 := fun i => by rw [hxT]
          have hx0 : ∀ i, 0 ≤ xh i := by intro i; rw [hxi]; exact ite_nonneg hp0.le le_rfl
          have hx1 : ∀ i, xh i ≤ 1 := by
            intro i; rw [hxi]
            by_cases h : i ∈ T
            · rw [if_pos h]; exact hp1.le
            · rw [if_neg h]; exact zero_le_one
          have hRx := hR.approx xh hx0 hx1 hl1.le
          have hRy := hR.approx y hy0 hy1 hl1y
          obtain ⟨M, hM⟩ : ∃ M, M = ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') :=
            ⟨_, rfl⟩
          have hbet : ∀ X Y : Finset E, f X ≤ f (better f X Y) ∧ f Y ≤ f (better f X Y) := by
            intro X Y; unfold better; split_ifs with h
            · exact ⟨h.le, le_rfl⟩
            · exact ⟨le_rfl, le_of_not_gt h⟩
          have hout : ∀ ω ω', alg3Out f k p c τ Off R σ ω ω' = better f (R ω' xh) (Off ω (supp xh)) := by
            intro ω ω'; unfold alg3Out; rw [← hxh]
          have E1 : ∑ ω', ν ω' * f (R ω' xh) ≤ M := by
            calc ∑ ω', ν ω' * f (R ω' xh) = ∑ ω, ∑ ω', μ ω * ν ω' * f (R ω' xh) := by
                  simp only [mul_assoc, ← Finset.mul_sum]
                  rw [← Finset.sum_mul, hOff.prob_sum, one_mul]
              _ ≤ M := by
                rw [hM]
                exact Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
                  mul_le_mul_of_nonneg_left (by rw [hout]; exact (hbet _ _).1)
                    (mul_nonneg (hOff.prob_nonneg ω) (hR.prob_nonneg ω'))
          have E2 : ∑ ω, μ ω * f (Off ω T) ≤ M := by
            calc ∑ ω, μ ω * f (Off ω T) = ∑ ω, ∑ ω', μ ω * ν ω' * f (Off ω T) := by
                  apply Finset.sum_congr rfl; intro ω _
                  rw [← Finset.sum_mul, ← Finset.mul_sum, hR.prob_sum, mul_one]
              _ ≤ M := by
                rw [hM]
                exact Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
                  mul_le_mul_of_nonneg_left (by rw [hout, hsuppx]; exact (hbet _ _).2)
                    (mul_nonneg (hOff.prob_nonneg ω) (hR.prob_nonneg ω'))
          obtain ⟨X, hX⟩ : ∃ X, X = ∑ ω, μ ω * f (Off ω T) := ⟨_, rfl⟩
          have E3 : α * F f y ≤ X := by
            have h1 : α * F f y ≤ α * ∑ ω', ν ω' * f (R ω' y) := mul_le_mul_of_nonneg_left hRy hα0.le
            have h2 : α * (∑ ω' : Ω', ν ω' * f (R ω' y)) ≤ ∑ ω' : Ω', ν ω' * X := by
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro ω' _
              have h3 := hOff.approx T (R ω' y) ((hR.subset_supp y hy0 hy1 hl1y ω').trans hsuppy)
                (hR.card_le y hy0 hy1 hl1y ω')
              rw [← hX] at h3
              have h4 := mul_le_mul_of_nonneg_left h3 (hR.prob_nonneg ω')
              linarith
            have h5 : ∑ ω' : Ω', ν ω' * X = X := by
              rw [← Finset.sum_mul, hR.prob_sum, one_mul]
            linarith
          rw [← hX] at E2
          have hM1 : F f xh ≤ M := hRx.trans E1
          have hM2 : α * F f y ≤ M := E3.trans E2
          have hsubAB : f O ≤ f A + f B := by
            have := hf A B; rw [hAB, hABi] at this; have := hf0 ∅; linarith
          have hF1' := hF1.trans hM1
          have hFy' := le_trans (mul_le_mul_of_nonneg_left hFy2 hα0.le) hM2
          have hw1 : 0 ≤ α * (1 - b) := mul_nonneg hα0.le (by linarith)
          have s1 := mul_le_mul_of_nonneg_left hF1' hw1
          have s2 := mul_le_mul_of_nonneg_left hFy' (by linarith : (0:ℝ) ≤ 1 - p)
          have hw3 : 0 ≤ α * (1 - b) * (1 - p) := mul_nonneg hw1 (by linarith)
          have s3 := mul_le_mul_of_nonneg_left (by linarith : f O - f A ≤ f B) hw3
          have hw4 : 0 ≤ α * (1 - b) * (1 - p) + (1 - p) ^ 2 * α * b := by
            have : 0 ≤ (1 - p) ^ 2 * α * b := by positivity
            linarith
          have s4 := mul_le_mul_of_nonneg_left hτO hw4
          have hexpr : (α * (1 - b) * (1 - p) + (1 - p) ^ 2 * α * b) * τ
              - α * b * c * τ * (1 - b + (1 - p) * b) - (α * (1 - b) + (1 - p)) * (c * τ)
              = τ * α * (1 - p) * p * (1 - b) * (1 - b * α) / (α + 1) := by
            rw [hcdef]; field_simp; ring
          have hnn : 0 ≤ τ * α * (1 - p) * p * (1 - b) * (1 - b * α) / (α + 1) := by
            have h1 : 0 ≤ 1 - b := by linarith
            have h2 : 0 ≤ 1 - b * α := by
              have := mul_le_mul hb1 hα1 hα0.le zero_le_one
              linarith
            have h3 : 0 ≤ 1 - p := by linarith
            positivity
          have hpos : 0 < α * (1 - b) + (1 - p) := by linarith
          have key : (α * (1 - b) + (1 - p)) * (c * τ) ≤ (α * (1 - b) + (1 - p)) * M := by
            linarith
          have := le_of_mul_le_mul_left key hpos
          have hgoal : (1 - p) * α * τ / (α + 1) = c * τ := by rw [hcdef]; ring
          rw [hgoal, ← hM]
          exact this
