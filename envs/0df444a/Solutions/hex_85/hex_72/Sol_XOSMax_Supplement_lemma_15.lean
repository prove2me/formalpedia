-- Prove2me | solution 1 for XOSMax.Supplement.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:53:30.378284+00:00
-- url     : https://prove2.me/submissions/c4143e2c-4bd0-4bfd-8f38-dbbe8b784cf7

import Mathlib
import Definitions.hex_d5.hex_66.Def_XOSMax_Represents
import Definitions.hex_4d.hex_60.Def_XOSMax_OracleProg
import Definitions.hex_4a.hex_c9.Def_XOSMax_cliqueWrt
import Definitions.hex_4b.hex_bb.Def_XOSMax_Supplement_alg5

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Lemma 15.** One deterministic value-oracle algorithm, not given the width, returns exactly all
inclusion-wise maximal cliques of every positive-singleton `k`-XOS representation in
`O(n^(k+1))` time (Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3,
Lemma 15, pp.9–10).

**Formalization Note** The program is chosen from the enumeration before `k`, `w`, and `f`.
Membership in its finite output family is equivalent to being a clique not strictly contained in
another clique; duplicate clauses therefore do not create duplicate family members. The cost is the
published charged running time, and its constant may depend on `k` only. -/
theorem solution :
    ∀ k : ℕ, 2 ≤ k → ∃ C : ℕ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (L : List E),
        L.Nodup → L.toFinset = Finset.univ →
        ∀ (w : Fin k → E → ℝ) (f : Finset E → ℝ),
          Represents w f → (∀ v : E, 0 < f {v}) →
          (∀ X : Finset E, X ∈ (run f (alg5 L)).1 ↔
            ∃ i : Fin k, X = cliqueWrt Finset.univ w f i ∧
              ∀ j : Fin k, ¬ cliqueWrt Finset.univ w f i ⊂ cliqueWrt Finset.univ w f j) ∧
          (run f (alg5 L)).2 ≤ C * Fintype.card E ^ (k + 1) := by
            intro k hk
            refine ⟨11 * k, by omega, ?_⟩
            intro E _ _ _ L hnd hL w f hR hpos
            classical
            -- basic facts
            have hle : ∀ i v, w i v ≤ f {v} := by
              intro i v
              have := (hR {v}).2 ⟨i, rfl⟩
              simpa using this
            have hsum_le : ∀ i (X : Finset E), ∑ v ∈ X, w i v ≤ f X := fun i X => (hR X).2 ⟨i, rfl⟩
            have hex : ∀ X : Finset E, ∃ i, ∑ v ∈ X, w i v = f X := fun X => (hR X).1
            set P : Finset E → Prop := fun X => ∃ i, X ⊆ cliqueWrt Finset.univ w f i with hP
            have hmem : ∀ i v, v ∈ cliqueWrt Finset.univ w f i ↔ w i v = f {v} := by
              intro i v; simp [cliqueWrt]
            have hseed : ∀ X : Finset E, f X = ∑ v ∈ X, f {v} ↔ P X := by
              intro X
              constructor
              · intro h
                obtain ⟨i, hi⟩ := hex X
                refine ⟨i, fun v hv => (hmem i v).2 ?_⟩
                have := (Finset.sum_eq_sum_iff_of_le (s := X) (f := fun v => w i v) (g := fun v => f {v})
                  (fun v _ => hle i v)).1 (by rw [hi, h])
                exact this v hv
              · rintro ⟨i, hi⟩
                have h1 : ∑ v ∈ X, w i v = ∑ v ∈ X, f {v} :=
                  Finset.sum_congr rfl fun v hv => (hmem i v).1 (hi hv)
                obtain ⟨j, hj⟩ := hex X
                have h2 : ∑ v ∈ X, w j v ≤ ∑ v ∈ X, f {v} := Finset.sum_le_sum fun v _ => hle j v
                have h3 := hsum_le i X
                linarith
            have hPmono : ∀ X Y : Finset E, X ⊆ Y → P Y → P X := by
              rintro X Y hXY ⟨i, hi⟩; exact ⟨i, hXY.trans hi⟩
            have hgrowcond : ∀ (X : Finset E) (u : E), P X → u ∉ X →
                (f (insert u X) = f X + f {u} ↔ P (insert u X)) := by
              intro X u hX hu
              rw [← hseed, Finset.sum_insert hu, (hseed X).2 hX]
              constructor <;> intro h <;> linarith
            -- program semantics
            have hss : ∀ l : List E, run f (singletonSum l) = ((l.map fun v => f {v}).sum, 2 * l.length) := by
              intro l
              induction l with
              | nil => rfl
              | cons v rest ih =>
                simp only [singletonSum, bind_eq_bind, run_bind, ih, pure_eq_ret, ask, tick, run]
                simp; ring_nf
            have hisSeed : ∀ X : Finset E, run f (isAlg5Seed X) = (decide (P X), 2 + 2 * X.card) := by
              intro X
              simp only [isAlg5Seed, bind_eq_bind, run_bind, hss, pure_eq_ret, ask, tick, run]
              simp [Finset.sum_map_toList, hseed]
              omega
            have hstep : ∀ (X : Finset E) (u : E), P X →
                P (run f (alg5GrowStep X u)).1 ∧ X ⊆ (run f (alg5GrowStep X u)).1 ∧
                (u ∈ (run f (alg5GrowStep X u)).1 ∨ ¬ P (insert u X)) ∧ (run f (alg5GrowStep X u)).2 ≤ 5 := by
              intro X u hX
              by_cases hu : u ∈ X
              · simp only [alg5GrowStep, bind_eq_bind, run_bind, pure_eq_ret, ask, tick, run, hu, if_true]
                simp [hX, hu]
              · have hc := hgrowcond X u hX hu
                by_cases hc2 : P (insert u X)
                · have : f (insert u X) = f X + f {u} := hc.2 hc2
                  simp only [alg5GrowStep, bind_eq_bind, run_bind, pure_eq_ret, ask, tick, run, hu, if_false, this, if_true]
                  simp [hc2, Finset.subset_insert]
                · have : ¬ f (insert u X) = f X + f {u} := fun h => hc2 (hc.1 h)
                  simp only [alg5GrowStep, bind_eq_bind, run_bind, pure_eq_ret, ask, tick, run, hu, if_false, this]
                  simp [hX, hc2]
            have hgrow : ∀ (l : List E) (X : Finset E), P X →
                P (run f (alg5Grow l X)).1 ∧ X ⊆ (run f (alg5Grow l X)).1 ∧
                (∀ u ∈ l, P (insert u (run f (alg5Grow l X)).1) → u ∈ (run f (alg5Grow l X)).1) ∧
                (run f (alg5Grow l X)).2 ≤ 5 * l.length := by
              intro l
              induction l with
              | nil => intro X hX; simp [alg5Grow, List.foldlM, hX]
              | cons u rest ih =>
                intro X hX
                have e : alg5Grow (u :: rest) X = OracleProg.bind (alg5GrowStep X u) (fun X' => alg5Grow rest X') := by
                  simp [alg5Grow, List.foldlM_cons]
                rw [e, run_bind]
                obtain ⟨h1, h2, h3, h4⟩ := hstep X u hX
                obtain ⟨i1, i2, i3, i4⟩ := ih _ h1
                refine ⟨i1, h2.trans i2, ?_, ?_⟩
                · intro u' hu' hP'
                  rcases List.mem_cons.1 hu' with rfl | hu'
                  · rcases h3 with h3 | h3
                    · exact i2 h3
                    · exact absurd (hPmono _ _ (Finset.insert_subset_insert _ (h2.trans i2)) hP') h3
                  · exact i3 u' hu' hP'
                · simp only [List.length_cons]; omega
            set n := Fintype.card E with hn
            have hLlen : L.length = n := by
              rw [← List.toFinset_card_of_nodup hnd, hL, Finset.card_univ]
            have hn1 : 1 ≤ n := Fintype.card_pos
            set MaxC : Finset E → Prop := fun X => ∃ i, X = cliqueWrt Finset.univ w f i ∧
                ∀ j, ¬ cliqueWrt Finset.univ w f i ⊂ cliqueWrt Finset.univ w f j with hMaxC
            have hgrowMax : ∀ X, P X → MaxC (run f (alg5Grow L X)).1 ∧ X ⊆ (run f (alg5Grow L X)).1 ∧
                (run f (alg5Grow L X)).2 ≤ 5 * n := by
              intro X hX
              obtain ⟨h1, h2, h3, h4⟩ := hgrow L X hX
              set Y := (run f (alg5Grow L X)).1
              have hall : ∀ u, P (insert u Y) → u ∈ Y := fun u hu =>
                h3 u (by rw [← List.mem_toFinset, hL]; exact Finset.mem_univ u) hu
              obtain ⟨i, hi⟩ := h1
              have hYeq : Y = cliqueWrt Finset.univ w f i := by
                refine le_antisymm hi fun u hu => hall u ⟨i, Finset.insert_subset hu hi⟩
              refine ⟨⟨i, hYeq, ?_⟩, h2, hLlen ▸ h4⟩
              intro j hij
              apply hij.2
              intro u hu
              rw [← hYeq]
              exact hall u ⟨j, Finset.insert_subset hu (hYeq ▸ hij.1)⟩
            have hfold : ∀ (g : Finset (Finset E) → Finset E → OracleProg E (Finset (Finset E))),
                (∀ fam X, (∀ Y ∈ (run f (g fam X)).1, Y ∈ fam ∨ MaxC Y) ∧ fam ⊆ (run f (g fam X)).1 ∧
                  (P X → ∃ Y ∈ (run f (g fam X)).1, X ⊆ Y ∧ MaxC Y) ∧ (run f (g fam X)).2 ≤ 10 * n) →
                ∀ (l : List (Finset E)) init,
                  (∀ Y ∈ (run f (l.foldlM g init)).1, Y ∈ init ∨ MaxC Y) ∧ init ⊆ (run f (l.foldlM g init)).1 ∧
                  (∀ X ∈ l, P X → ∃ Y ∈ (run f (l.foldlM g init)).1, X ⊆ Y ∧ MaxC Y) ∧
                  (run f (l.foldlM g init)).2 ≤ l.length * (10 * n) := by
              intro g hg l
              induction l with
              | nil => intro init; exact ⟨fun Y h => Or.inl h, fun _ h => h, by simp, by simp [List.foldlM]⟩
              | cons X rest ih =>
                intro init
                have e : (X :: rest).foldlM g init = OracleProg.bind (g init X) (fun s => rest.foldlM g s) := by
                  simp [List.foldlM_cons]
                rw [e, run_bind]
                obtain ⟨h1, h2, h3, h4⟩ := hg init X
                obtain ⟨i1, i2, i3, i4⟩ := ih (run f (g init X)).1
                refine ⟨?_, h2.trans i2, ?_, ?_⟩
                · intro Y hY
                  rcases i1 Y hY with h | h
                  · exact h1 Y h
                  · exact Or.inr h
                · intro X' hX' hP'
                  rcases List.mem_cons.1 hX' with rfl | hX'
                  · obtain ⟨Y, hY, hXY, hM⟩ := h3 hP'
                    exact ⟨Y, i2 hY, hXY, hM⟩
                  · exact i3 X' hX' hP'
                · simp only [List.length_cons]; nlinarith
            obtain ⟨g0, hg0⟩ : ∃ g0 : Finset (Finset E) → Finset E → OracleProg E (Finset (Finset E)),
                g0 = fun family X => (do
                  tick
                  let d ← isAlg5Seed X
                  if d = true then do
                      let VX ← alg5Grow L X
                      pure (insert VX family)
                    else pure family) := ⟨_, rfl⟩
            have hg0spec : ∀ fam X, (∀ Y ∈ (run f (g0 fam X)).1, Y ∈ fam ∨ MaxC Y) ∧ fam ⊆ (run f (g0 fam X)).1 ∧
                  (P X → ∃ Y ∈ (run f (g0 fam X)).1, X ⊆ Y ∧ MaxC Y) ∧ (run f (g0 fam X)).2 ≤ 10 * n := by
              intro fam X
              have hXn : X.card ≤ n := Finset.card_le_univ X
              subst hg0
              by_cases hPX : P X
              · obtain ⟨g1, g2, g3⟩ := hgrowMax X hPX
                simp only [bind_eq_bind, run_bind, pure_eq_ret, tick, run, hisSeed, hPX, decide_true, if_true]
                refine ⟨?_, Finset.subset_insert _ _, fun _ => ⟨_, Finset.mem_insert_self _ _, g2, g1⟩, by omega⟩
                intro Y hY
                rcases Finset.mem_insert.1 hY with rfl | hY
                · exact Or.inr g1
                · exact Or.inl hY
              · simp only [bind_eq_bind, run_bind, pure_eq_ret, tick, run, hisSeed, hPX, decide_false]
                simp only [Bool.false_eq_true, if_false, run]
                refine ⟨fun Y hY => Or.inl hY, fun _ h => h, fun h => h.elim, by omega⟩
            have hlevel : ∀ ℓ init,
                (∀ Y ∈ (run f (alg5Level L ℓ init)).1, Y ∈ init ∨ MaxC Y) ∧ init ⊆ (run f (alg5Level L ℓ init)).1 ∧
                (∀ X : Finset E, X.card = ℓ → P X → ∃ Y ∈ (run f (alg5Level L ℓ init)).1, X ⊆ Y ∧ MaxC Y) ∧
                (run f (alg5Level L ℓ init)).2 ≤ n ^ ℓ * (10 * n) := by
              intro ℓ init
              have e : alg5Level L ℓ init = List.foldlM g0 init (L.toFinset.powersetCard ℓ).toList := by
                rw [hg0]; rfl
              rw [e]
              obtain ⟨h1, h2, h3, h4⟩ := hfold g0 hg0spec ((L.toFinset.powersetCard ℓ).toList) init
              refine ⟨h1, h2, ?_, ?_⟩
              · intro X hX hPX
                exact h3 X (by simp [hL, hX]) hPX
              · refine h4.trans (Nat.mul_le_mul_right _ ?_)
                rw [Finset.length_toList, Finset.card_powersetCard, hL, Finset.card_univ]
                exact Nat.choose_le_pow _ _
            set M : Finset (Finset E) := Finset.univ.filter MaxC with hMdef
            have hMmem : ∀ Y, Y ∈ M ↔ MaxC Y := by intro Y; simp [hMdef]
            have hMk : M.card ≤ k := by
              have : M ⊆ Finset.univ.image (cliqueWrt Finset.univ w f) := by
                intro Y hY
                obtain ⟨i, rfl, _⟩ := (hMmem Y).1 hY
                exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
              simp
            have hM2 : M.card ≤ 2 ^ n := by
              rw [hn, ← Fintype.card_finset]; exact Finset.card_le_univ M
            have hcov : ∀ e : E, ∃ i, e ∈ cliqueWrt Finset.univ w f i := by
              intro e
              obtain ⟨i, hi⟩ := hex {e}
              exact ⟨i, (hmem i e).2 (by simpa using hi)⟩
            have hMne : ∀ Y, MaxC Y → Y.Nonempty := by
              rintro Y ⟨i, rfl, hi⟩
              rw [Finset.nonempty_iff_ne_empty]
              intro h0
              obtain ⟨j, hj⟩ := hcov (Classical.arbitrary E)
              apply hi j
              rw [h0]
              exact Finset.empty_ssubset.2 ⟨_, hj⟩
            have hM0 : 0 < M.card := by
              have hk0 : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
                (fun i => (cliqueWrt Finset.univ w f i).card) hk0
              apply Finset.card_pos.2
              refine ⟨cliqueWrt Finset.univ w f i, (hMmem _).2 ⟨i, rfl, fun j hj => ?_⟩⟩
              have := Finset.card_lt_card hj
              have := hi j (Finset.mem_univ j)
              omega
            have hMeq : ∀ Y Z, MaxC Y → MaxC Z → Y ⊆ Z → Y = Z := by
              rintro Y Z ⟨i, rfl, hi⟩ ⟨j, rfl, _⟩ hYZ
              by_contra hne
              exact hi j (Finset.ssubset_iff_subset_ne.2 ⟨hYZ, hne⟩)
            have hMP : ∀ Y, MaxC Y → P Y := by
              rintro Y ⟨i, rfl, _⟩; exact ⟨i, le_rfl⟩
            have hcomplete : ∀ (F : Finset (Finset E)) (ℓ : ℕ), F ⊆ M → 1 ≤ ℓ → F.card ≤ ℓ →
                (∀ X, P X → 1 ≤ X.card → X.card ≤ ℓ → ∃ Y ∈ F, X ⊆ Y) → F = M := by
              intro F ℓ hFM hℓ hFc hInv
              refine Finset.Subset.antisymm hFM fun Mx hMx => ?_
              by_contra hMxF
              have hMxC := (hMmem Mx).1 hMx
              have hdiff : ∀ Fj, ∃ v, Fj ∈ F → v ∈ Mx ∧ v ∉ Fj := by
                intro Fj
                by_cases hFj : Fj ∈ F
                · have : ¬ Mx ⊆ Fj := by
                    intro hsub
                    have := hMeq Mx Fj hMxC ((hMmem Fj).1 (hFM hFj)) hsub
                    exact hMxF (this ▸ hFj)
                  obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.1 this
                  exact ⟨v, fun _ => ⟨hv1, hv2⟩⟩
                · exact ⟨Classical.arbitrary E, fun h => absurd h hFj⟩
              choose v hv using hdiff
              by_cases hFe : F = ∅
              · obtain ⟨x0, hx0⟩ := hMne Mx hMxC
                obtain ⟨Y, hY, _⟩ := hInv {x0} (hPmono _ _ (Finset.singleton_subset_iff.2 hx0) (hMP _ hMxC))
                  (by simp) (by simpa using hℓ)
                simp [hFe] at hY
              · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hFe
                have hXsub : F.image v ⊆ Mx := by
                  intro x hx
                  obtain ⟨Fj, hFj, rfl⟩ := Finset.mem_image.1 hx
                  exact (hv Fj hFj).1
                obtain ⟨Y, hY, hXY⟩ := hInv (F.image v) (hPmono _ _ hXsub (hMP _ hMxC))
                  (Finset.card_pos.2 (hFne.image v)) (Finset.card_image_le.trans hFc)
                exact (hv Y hY).2 (hXY (Finset.mem_image_of_mem v hY))
            have hloop : ∀ (r j : ℕ) (fam : Finset (Finset E)), fam ⊆ M →
                (∀ X, P X → 1 ≤ X.card → X.card ≤ j → ∃ Y ∈ fam, X ⊆ Y) → j < M.card → M.card ≤ j + r →
                (run f (alg5Loop L fam ((List.range r).map (fun x => x + j + 1)))).1 = M ∧
                (run f (alg5Loop L fam ((List.range r).map (fun x => x + j + 1)))).2 ≤
                  (M.card - j) * (n ^ k * (10 * n) + 1) := by
              intro r
              induction r with
              | zero => intro j fam _ _ h1 h2; omega
              | succ r ih =>
                intro j fam hfamM hInv hj hjr
                have e : (List.range (r+1)).map (fun x => x + j + 1) =
                    (j+1) :: (List.range r).map (fun x => x + (j+1) + 1) := by
                  rw [List.range_succ_eq_map]
                  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.succ_eq_add_one]
                  congr 1
                  · omega
                  · congr 1; funext x; omega
                rw [e]
                simp only [alg5Loop, bind_eq_bind, run_bind, pure_eq_ret, tick, run]
                obtain ⟨l1, l2, l3, l4⟩ := hlevel (j+1) fam
                set fam' := (run f (alg5Level L (j + 1) fam)).1 with hfam'
                have hfam'M : fam' ⊆ M := by
                  intro Y hY
                  rcases l1 Y hY with h | h
                  · exact hfamM h
                  · exact (hMmem Y).2 h
                have hInv' : ∀ X, P X → 1 ≤ X.card → X.card ≤ j + 1 → ∃ Y ∈ fam', X ⊆ Y := by
                  intro X hPX h1 h2
                  rcases Nat.lt_or_ge X.card (j+1) with h | h
                  · obtain ⟨Y, hY, hXY⟩ := hInv X hPX h1 (by omega)
                    exact ⟨Y, l2 hY, hXY⟩
                  · obtain ⟨Y, hY, hXY, _⟩ := l3 X (by omega) hPX
                    exact ⟨Y, hY, hXY⟩
                have hcostlev : (run f (alg5Level L (j + 1) fam)).2 ≤ n ^ k * (10 * n) :=
                  l4.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn1 (by omega)))
                by_cases hc : fam'.card = j + 1
                · simp only [hc, if_true, run]
                  have := hcomplete fam' (j+1) hfam'M (by omega) hc.le hInv'
                  refine ⟨this, ?_⟩
                  have : 1 ≤ M.card - j := by omega
                  nlinarith
                · simp only [hc, if_false]
                  have hlt : j + 1 < M.card := by
                    by_contra hge
                    have := hcomplete fam' (j+1) hfam'M (by omega)
                      ((Finset.card_le_card hfam'M).trans (by omega)) hInv'
                    apply hc; rw [this]; omega
                  obtain ⟨i1, i2⟩ := ih (j+1) fam' hfam'M hInv' hlt (by omega)
                  refine ⟨i1, ?_⟩
                  have : M.card - j = (M.card - (j+1)) + 1 := by omega
                  rw [this]
                  nlinarith
            obtain ⟨r1, r2⟩ := hloop (2 ^ n) 0 ∅ (Finset.empty_subset _) (fun X _ h1 h2 => by omega) hM0
              (by omega)
            have ealg : alg5 L = alg5Loop L ∅ ((List.range (2 ^ n)).map (fun x => x + 0 + 1)) := by
              simp [alg5, hLlen]
            rw [ealg, r1]
            refine ⟨fun X => hMmem X, ?_⟩
            refine r2.trans ?_
            have hp : 1 ≤ n ^ (k+1) := Nat.one_le_pow _ _ hn1
            have e2 : n ^ k * (10 * n) = 10 * n ^ (k+1) := by ring
            rw [e2, Nat.sub_zero]
            calc M.card * (10 * n ^ (k + 1) + 1) ≤ k * (11 * n ^ (k+1)) := Nat.mul_le_mul hMk (by omega)
              _ = 11 * k * n ^ (k+1) := by ring
