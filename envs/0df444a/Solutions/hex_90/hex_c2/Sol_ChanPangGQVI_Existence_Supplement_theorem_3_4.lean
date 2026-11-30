-- Prove2me | solution 1 for ChanPangGQVI.Existence.Supplement.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:22.596465+00:00
-- url     : https://prove2.me/submissions/71de9708-a846-40fc-b904-68cd1b088da4

import Mathlib
import Definitions.hex_5f.hex_bd.Def_ChanPangGQVI_Existence_Supplement_AbstractEconomy

open ChanPangGQVI
open ChanPangGQVI.Existence
open ChanPangGQVI.Existence.Supplement

/-- Chan and Pang 1982, p. 217, Theorem 3.4. Given an abstract economy `{(X^j, S^j, u^j)}_{j ∈ N}`
(`N` finite) which satisfies, for each `j ∈ N`:
(i) `X^j` is a nonempty compact convex subset of `ℝ^{n_j}`;
(ii) `S^j : X → X^j` is a nonempty continuous convex-valued point-to-set mapping;
(iii) `u^j : X × X^j → ℝ` is continuous;
(iv) the function `ψ(y, x) = ∑_{j ∈ N} u^j(x, y_j)` is quasi-concave in `y ∈ X` for each fixed
`x ∈ X`.
Then there exists an equilibrium.

Implicit hypothesis made explicit: each `S^j(x)`, `x ∈ X`, is closed (`hS_closed`, Berge's
compact values; it is a subset of the compact `X^j`). "Continuous" for `S^j` is upper and lower
hemicontinuity relative to `X`; continuity of `u^j` is relative to `X × X^j`. Profiles carry the
product topology. -/
theorem solution {N : Type*} [Fintype N] {d : N → ℕ} (G : AbstractEconomy N d)
    (hX_ne : ∀ j, (G.X j).Nonempty) (hX_cpt : ∀ j, IsCompact (G.X j))
    (hX_conv : ∀ j, Convex ℝ (G.X j))
    (hS_ne : ∀ j, ∀ x ∈ G.profiles, (G.S j x).Nonempty)
    (hS_usc : ∀ j, UpperHemicontinuousOn (G.S j) G.profiles)
    (hS_lsc : ∀ j, LowerHemicontinuousOn (G.S j) G.profiles)
    (hS_conv : ∀ j, ∀ x ∈ G.profiles, Convex ℝ (G.S j x))
    (hS_closed : ∀ j, ∀ x ∈ G.profiles, IsClosed (G.S j x))
    (hu : ∀ j, ContinuousOn (fun p : Profile d × EuclideanSpace ℝ (Fin (d j)) => G.u j p.1 p.2)
      (G.profiles ×ˢ G.X j))
    (hψ : ∀ x ∈ G.profiles, QuasiconcaveOn ℝ G.profiles (fun y => ∑ j, G.u j x (y j))) :
    ∃ x : Profile d, G.IsEquilibriumPoint x := by
      /-
      The cubical Brouwer argument is adapted from
      [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4).
      Copyright (c) 2026 harfe

      Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:
      The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.
      THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
      -/
      classical
      let X := G.profiles
      let S : Profile d → Set (Profile d) := fun x => Set.univ.pi (fun j => G.S j x)
      let ψ : Profile d → Profile d → ℝ := fun x y => ∑ j, G.u j x (y j)
      have hXmem (x : Profile d) : x ∈ X ↔ ∀ j, x j ∈ G.X j := by
        simp [X, AbstractEconomy.profiles, Set.mem_pi]
      have hSmem (x y : Profile d) : y ∈ S x ↔ ∀ j, y j ∈ G.S j x := by
        simp [S, Set.mem_pi]
      have hXnonempty : X.Nonempty := by
        choose x hx using hX_ne
        exact ⟨x, (hXmem x).2 hx⟩
      have hXcompact : IsCompact X := by
        exact isCompact_univ_pi hX_cpt
      have hXconvex : Convex ℝ X := by
        exact convex_pi (fun j _ => hX_conv j)
      have hSsubset : ∀ x ∈ X, S x ⊆ X := by
        intro x hx y hy
        exact (hXmem y).2 (fun j => G.S_subset j x hx ((hSmem x y).1 hy j))
      have hSnonempty : ∀ x ∈ X, (S x).Nonempty := by
        intro x hx
        choose y hy using fun j => hS_ne j x hx
        exact ⟨y, (hSmem x y).2 hy⟩
      have hScompact : ∀ x ∈ X, IsCompact (S x) := by
        intro x hx
        exact isCompact_univ_pi (fun j => (hX_cpt j).of_isClosed_subset
          (hS_closed j x hx) (G.S_subset j x hx))
      have hSconvex : ∀ x ∈ X, Convex ℝ (S x) := by
        intro x hx
        exact convex_pi (fun j _ => hS_conv j x hx)
      have hψcontinuous : ContinuousOn (fun p : Profile d × Profile d => ψ p.1 p.2) (X ×ˢ X) := by
        apply continuousOn_finsetSum
        intro j _
        apply (hu j).comp
          (continuousOn_fst.prodMk (continuous_apply j |>.comp continuous_snd |>.continuousOn))
        intro p hp
        exact ⟨hp.1, (hXmem p.2).1 hp.2 j⟩
      have hψslice : ∀ x ∈ X, ContinuousOn (ψ x) X := by
        intro x hx
        exact hψcontinuous.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
      let B : Profile d → Set (Profile d) := fun x =>
        {y ∈ S x | ∀ z ∈ S x, ψ x z ≤ ψ x y}
      have hBsubset : ∀ x ∈ X, B x ⊆ X := by
        intro x hx y hy
        exact hSsubset x hx hy.1
      have hBnonempty : ∀ x ∈ X, (B x).Nonempty := by
        intro x hx
        obtain ⟨y, hy, hym⟩ := (hScompact x hx).exists_isMaxOn (hSnonempty x hx)
          ((hψslice x hx).mono (hSsubset x hx))
        exact ⟨y, hy, fun z hz => hym hz⟩
      have hBconvex : ∀ x ∈ X, Convex ℝ (B x) := by
        intro x hx y hy z hz a b ha hb hab
        refine ⟨hSconvex x hx hy.1 hz.1 ha hb hab, ?_⟩
        intro w hw
        exact ((hψ x hx (ψ x w)) ⟨hBsubset x hx hy, hy.2 w hw⟩
          ⟨hBsubset x hx hz, hz.2 w hw⟩ ha hb hab).2
      have hBfixed_equilibrium : ∀ x ∈ X, x ∈ B x → G.IsEquilibriumPoint x := by
        intro x hx hxb
        refine ⟨hx, fun j => ⟨(hSmem x x).1 hxb.1 j, ?_⟩⟩
        intro ξ hξ
        have hupdate : Function.update x j ξ ∈ S x := by
          apply (hSmem x _).2
          intro i
          by_cases hij : i = j
          · subst i
            simpa using hξ
          · simpa [Function.update_of_ne hij] using (hSmem x x).1 hxb.1 i
        have hle := hxb.2 _ hupdate
        have hsum : ψ x (Function.update x j ξ) =
            G.u j x ξ + ∑ i ∈ Finset.univ.erase j, G.u i x (x i) := by
          dsimp [ψ]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp only [Function.update_self]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hsum' : ψ x x = G.u j x (x j) + ∑ i ∈ Finset.univ.erase j, G.u i x (x i) := by
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        rw [hsum, hsum'] at hle
        exact (add_le_add_iff_right _).1 hle
      have hBgraph : ∀ (xs ys : ℕ → Profile d) (x y : Profile d), (∀ n, xs n ∈ X) → x ∈ X →
          (∀ n, ys n ∈ B (xs n)) → Filter.Tendsto xs Filter.atTop (nhds x) →
          Filter.Tendsto ys Filter.atTop (nhds y) → y ∈ B x := by
        intro xs ys x y hxs hx hys hxl hyl
        let xs' : ℕ → X := fun n => ⟨xs n, hxs n⟩
        have hxl' : Filter.Tendsto xs' Filter.atTop (nhds (⟨x, hx⟩ : X)) := by
          rw [tendsto_subtype_rng]; exact hxl
        have hyS : y ∈ S x := by
          apply (hSmem x y).2
          intro j
          have husc := (upperHemicontinuousOn_iff_restrict.2 (hS_usc j)) ⟨x, hx⟩
          exact UpperHemicontinuousAt.mem_of_tendsto (f := X.domRestrict (G.S j)) husc
            (hS_closed j x hx) hxl'
            (Filter.Frequently.of_forall (fun n => (hSmem _ _).1 (hys n).1 j))
            ((continuous_apply j).continuousAt.tendsto.comp hyl)
        refine ⟨hyS, ?_⟩
        intro z hz
        have hz' : ∀ j, ∃ w : ℕ → EuclideanSpace ℝ (Fin (d j)),
            (∀ᶠ n in Filter.atTop, w n ∈ G.S j (xs n)) ∧ Filter.Tendsto w Filter.atTop (nhds (z j)) := by
          intro j
          have hlsc := (lowerHemicontinuous_restrict_iff.2 (hS_lsc j)) ⟨x, hx⟩
          exact LowerHemicontinuousAt.exists_seq_tendsto (f := X.domRestrict (G.S j)) hlsc hxl'
            ((hSmem x z).1 hz j)
        choose w hwS hwl using hz'
        let zs : ℕ → Profile d := fun n j => w j n
        have hzsS : ∀ᶠ n in Filter.atTop, zs n ∈ S (xs n) := by
          have := Filter.eventually_all.2 hwS
          filter_upwards [this] with n hn
          exact (hSmem _ _).2 hn
        have hzl : Filter.Tendsto zs Filter.atTop (nhds z) := tendsto_pi_nhds.2 hwl
        have hle : ∀ᶠ n in Filter.atTop, ψ (xs n) (zs n) ≤ ψ (xs n) (ys n) := by
          filter_upwards [hzsS] with n hn
          exact (hys n).2 _ hn
        have hzX : z ∈ X := hSsubset x hx hz
        have hyX : y ∈ X := hSsubset x hx hyS
        have t1 : Filter.Tendsto (fun n => ψ (xs n) (zs n)) Filter.atTop (nhds (ψ x z)) := by
          have hc := (hψcontinuous (x, z) ⟨hx, hzX⟩).tendsto
          refine (hc.comp (f := fun n => (xs n, _)) ?_ :)
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hxl.prodMk_nhds hzl, ?_⟩
          filter_upwards [hzsS] with n hn
          exact ⟨hxs n, hSsubset _ (hxs n) hn⟩
        have t2 : Filter.Tendsto (fun n => ψ (xs n) (ys n)) Filter.atTop (nhds (ψ x y)) := by
          have hc := (hψcontinuous (x, y) ⟨hx, hyX⟩).tendsto
          refine (hc.comp (f := fun n => (xs n, _)) ?_ :)
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hxl.prodMk_nhds hyl, ?_⟩
          exact Filter.Eventually.of_forall (fun n => ⟨hxs n, hBsubset _ (hxs n) (hys n)⟩)
        exact le_of_tendsto_of_tendsto t1 t2 hle
      have hKakutani : ∀ F : Profile d → Set (Profile d),
          (∀ x ∈ X, (F x).Nonempty ∧ Convex ℝ (F x) ∧ F x ⊆ X) →
          (∀ (xs ys : ℕ → Profile d) (x y : Profile d), (∀ n, xs n ∈ X) → x ∈ X →
            (∀ n, ys n ∈ F (xs n)) → Filter.Tendsto xs Filter.atTop (nhds x) →
            Filter.Tendsto ys Filter.atTop (nhds y) → y ∈ F x) →
          ∃ x ∈ X, x ∈ F x := by
        have hBrouwer : ∀ f : Profile d → Profile d, Continuous f → Set.MapsTo f X X →
            ∃ x ∈ X, f x = x := by
          let SpernerCube := Σ n : ℕ, Σ p : ℕ, {RL : (Fin n → Fin (p+1)) → ℕ //
            ∀ I, RL I ≤ n ∧ ∀ k : Fin n, (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)}
          let cubeG (SC : SpernerCube) := Fin SC.1 → Fin (SC.2.1+1)
          let simplex (SC : SpernerCube) (m:ℕ ) (I : Fin (m+1)→ (cubeG SC)) := Function.Injective I
              ∧ ∀ i < m, ∀ j : Fin SC.1, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
              ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1
          let complete_simplex (SC : SpernerCube) (m:ℕ ) (I : Fin (m+1) → (cubeG SC) ) := simplex SC m I
              ∧ Set.range (fun (i:Fin (m+1))↦ SC.2.2.1 (I i)) = {j : ℕ | j ≤ m}
          let is_face (SC : SpernerCube) {n1 : ℕ} I J :=
              simplex SC n1 I ∧ simplex SC SC.1 J ∧ Set.range I ⊆ Set.range J
          let is_boundary_face (SC : SpernerCube) {n1 : ℕ} I := ∃! J, @is_face SC n1 I J
          let complete_boundary_face (SC : SpernerCube) {n1 : ℕ} I := is_boundary_face SC I ∧ complete_simplex SC n1 I
          let case_A (SC : SpernerCube) {n1 : ℕ} (I : Fin (n1 +1) → (cubeG SC)) := ∃ j, ∀ k, I k j = 0
          let case_B (SC : SpernerCube) {n1 : ℕ} (I : Fin (n1 +1) → (cubeG SC)) := ∃ j, ∀ k, I k j = Fin.last SC.2.1
          let case_C (SC : SpernerCube) {n1 : ℕ} (I : Fin (n1 +1) → (cubeG SC)) :=
              ∃ j, ∃ (q : Fin (SC.2.1 + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.2.1 ) ∧ ∀ k, I k j = q
          let case_D (SC : SpernerCube) {n1 : ℕ} (I : Fin (n1 +1) → (cubeG SC)) := ∀ j, ∀ q, ∃ k,I k j ≠ q
          have one_of_ABCD (SC : SpernerCube) {n1 : ℕ} (I : Fin (n1 +1) → (cubeG SC)) :
              case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
            by_cases h1 : case_D SC I
            exact Or.inr (Or.inr (Or.inr h1))
            unfold case_D at h1
            push Not at h1
            obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
            by_cases q0 : q = 0
            {
              apply Or.inl
              use j
              rwa [← q0]
            }
            by_cases qp : q = Fin.last SC.2.1
            {
              apply Or.inr (Or.inl _)
              use j
              intro k
              rwa [h2 k]
            }
            suffices h3 : case_C SC I by {
              simp only [h3, true_or, or_true]
            }
            use j, q
          }
          have monotone_1_of_simplex (SC : SpernerCube) {m:ℕ } (I : Fin (m+1)→ (cubeG SC)) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
              (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
            intro j
            let f := fun i ↦ I i j
            have h2 := @Fin.monotone_iff_le_succ m _ _ f
            suffices h3 : Monotone f by exact (h3 h1)
            rw [h2]
            clear i1 i2 h1
            intro i1
            have h3 := (hs.2 i1.1 i1.2 j).1
            simp only [Fin.val_fin_le] at h3
            convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
          }
          have monotone_2_of_simplex (SC : SpernerCube) {m:ℕ } (I : Fin (m+1)→ (cubeG SC)) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
              i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
            apply Iff.intro
            {
              intro h1 j
              apply monotone_1_of_simplex _ I hs i1 i2 h1
            }
            {
              intro h1
              by_contra h2
              have h3 : i1 ≠ i2 := ne_of_not_le h2
              apply h3
              apply hs.1
              apply funext
              intro j
              apply le_antisymm (h1 j)
              apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
            }
          }
          have last_of_simplex (SC : SpernerCube) {m: ℕ} I (hs : simplex SC m I) j :
              (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
            cases m
            simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
            rename_i m
            have h3 : 0 < m + 1 := by omega
            exact (hs.2 0 h3 j).2
          }
          have le_add_one_of_simplex (SC : SpernerCube) {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
              (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
            have h1 := last_of_simplex SC I hs j
            apply le_trans _ (le_trans h1 _)
            apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
            apply Nat.add_le_add_right
            apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
          }
          have p_ne_zero_of_cube (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1}: Fin.last SC.2.1 ≠ 0 := by {
            simp only [ne_eq, Fin.last_eq_zero_iff]
            intro h1
            let v : Fin SC.1 → Fin (SC.2.1 + 1) := fun _ ↦ 0
            have h3 : NeZero SC.1 := by {
              rw [←hn1]
              exact instNeZeroNatHAdd_1
            }
            have h4 : v 0 = 0 := by {rfl}
            have h2 := (SC.2.2.2 v).2 0
            simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
            exact h2.1 h4 (h2.2 h4)
          }
          let insert_index (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (j : Fin (SC.1+1)) (a: Fin (n1 +1 )) : Fin (SC.1+1) :=
          { val := if a.val < j.val then a.val else a.val+1,
            isLt := by {
              by_cases hlt : a.val < j.val
              {
                simp only [hlt, ↓reduceIte]
                exact Nat.lt_trans hlt j.2
              }
              {
                simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
                rw [← hn1]
                exact a.2
              }
          } }
          let delete_vertex (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (j: Fin (SC.1+1)) (I : Fin (SC.1+1)→ (cubeG SC)) : Fin (n1 + 1) → (cubeG SC) :=
            fun a ↦ I (@insert_index SC n1 hn1 j a)
          have insert_index_ne (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} j a : @insert_index SC n1 hn1 j a ≠ j := by {
            apply Fin.ne_of_val_ne
            unfold insert_index
            by_cases hlt : a.val < j.val
            {
              simp only [hlt, ↓reduceIte]
              omega
            }
            {
              simp only [hlt, ↓reduceIte, ne_eq]
              omega
            }
          }
          have almost_surjective_of_insert_index (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (j : Fin (SC.1+1)) (a : Fin (SC.1+1)) (h : a ≠ j)
              : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
            unfold insert_index
            by_cases hlt : a.1 < j.1
            {
              use (Fin.ofNat _ a.1)
              have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
                rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
                rw [hn1]
                apply lt_of_lt_of_le hlt
                exact Fin.is_le j
              }
              simp only [← h2, hlt]
              try rfl
            }
            {
              have h2 : j.1 < a.1 := by {
                have := Fin.val_ne_of_ne (id (Ne.symm h))
                omega
              }
              let a1 := a.1 - 1
              have h3 : a1 + 1 = a.1 := by {
                show a.1 - 1 + 1 = a.1
                omega
              }
              let a1f := Fin.ofNat (n1 + 1) a1
              use a1f
              ext
              have h4 : a1 < n1 +1 := by {
                have h5 := a.2
                show a.1 - 1 < n1 + 1
                omega
              }
              have h6 : a1f.1 = a1 := by {
                unfold a1f
                simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
                exact h4
              }
              have h5 : ¬ (a1f < j.1) := by {
                simp only [not_lt, h6]
                show j.1 ≤ a.1 - 1
                omega
              }
              simp only [h5, ↓reduceIte]
              rw [← h3, h6]
            }
          }
          have insert_index_strict_mono (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} j : StrictMono (@insert_index SC n1 hn1 j) := by {
            intro a b h1
            have h2 : a.1 < b.1 := by {exact h1}
            have h21 : a.1 < b.1 + 1 := by omega
            unfold insert_index
            by_cases h3 : a.1 < j.1
            {
              by_cases h4 : b.1 < j.1
              repeat {
                simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
                assumption
              }
            }
            {
              by_cases h4 : b.1 < j.1
              {
                simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
                omega
              }
              {
                simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
                omega
              }
            }
          }
          have insert_index_inj (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} j : Function.Injective (@insert_index SC n1 hn1 j) := by {
            apply StrictMono.injective
            apply insert_index_strict_mono (hn1 := hn1)
          }
          have delete_vertex_inj (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J {hs : simplex SC SC.1 J} i1 i2
              (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
            by_contra h2
            obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
            apply @insert_index_ne SC n1 hn1 i1 k
            apply hs.1
            nth_rewrite 2 [h3]
            exact (congrFun h1) k
          }
          have delete_vertex_simplex (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J {hs : simplex SC SC.1 J} i :
              simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
            apply And.intro
            {
              intro k1 k2 h2
              apply insert_index_inj (hn1 := hn1) SC i
              apply hs.1 h2
            }
            {
              intro i2 hi2 j
              unfold delete_vertex
              apply And.intro
              {
                apply monotone_1_of_simplex SC J hs
                rw [StrictMono.le_iff_le]
                {
                  simp only [Fin.ofNat_eq_cast]
                  apply Fin.natCast_mono hi2
                  exact Nat.le_add_right i2 1
                }
                apply insert_index_strict_mono (hn1 := hn1)
              }
              apply le_add_one_of_simplex SC J hs
            }
          }
          have delete_vertex_is_face (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J {hs : simplex SC SC.1 J} i :
              is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
            apply And.intro
            {
              apply delete_vertex_simplex (hn1 := hn1)
              exact hs
            }
            {
              apply And.intro hs
              intro c hc
              obtain ⟨ i2, hi2 ⟩ := hc
              use @insert_index SC n1 hn1 i i2
              try exact hi2
            }
          }
          have is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
              : ∀ k, f k = k := by {
            suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
              intro k
              exact h1 m k k.2
            }
            intro a
            induction' a with a ha
            {
              intro k h1
              omega
            }
            {
              have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
              have h2 : Function.Surjective f := Finite.surjective_of_injective h1
              intro k hk
              have h3 j : j < k → f j = j := by {
                intro hj
                apply ha
                omega
              }
              by_cases h4 : f k < k
              apply h1 (h3 (f k) h4)
              simp only [not_lt] at h4
              apply le_antisymm _ h4
              obtain ⟨l, h9⟩ := h2 k
              suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
              by_contra! h6
              have h7 := h3 l h6
              rw [h9] at h7
              rw [h7] at h6
              exact (lt_self_iff_false l).mp h6
            }
          }
          have is_insert_index_of_strict_mono (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} f (hsm : StrictMono f)
              : ∃ j, f = @insert_index SC n1 hn1 j := by {
            have h31 : Function.Injective f := by {exact hsm.injective}
            have hns : ∃ j, ∀ i, f i ≠ j := by {
              by_contra! h1
              have h2 : Function.Surjective f := by {exact h1 }
              have h5 : Function.Bijective f := And.intro h31 h2
              have h4 := Nat.card_eq_of_bijective f h5
              simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
              rw [h4] at hn1
              simp only [Nat.add_eq_left, one_ne_zero] at hn1
            }
            obtain ⟨ j, hj⟩ := hns
            use j
            have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
              intro k1
              apply almost_surjective_of_insert_index (hn1 := hn1)
              exact hj k1
            }
            obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
            have h2 : StrictMono g := by {
              intro k1 k2
              contrapose!
              intro h4
              rw [←hsm.le_iff_le, hg k1, hg k2]
              have h5 := @insert_index_strict_mono SC n1 hn1 j
              rw [h5.le_iff_le]
              exact h4
            }
            have h3 := is_id_of_strict_mono _ g h2
            ext1 k
            rw [hg k, h3 k]
          }
          have child_simplex_char (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (I : Fin (n1 +1) → (cubeG SC)) J {hs : simplex SC SC.1 J}
              : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
            apply Iff.intro
            {
              intro h1
              have h2 : ∃ (f : Fin (n1+1) → Fin (SC.1+1)), ∀ k, I k = J (f k) := by {
                have h2 := h1.2.2
                have h3 : ∀ k, ∃ j, I k = J j := by {
                  intro k
                  have h4 : I k ∈ Set.range I := by {
                    exact Set.mem_range_self k
                  }
                  have h3 := h2 h4
                  obtain ⟨j, hj⟩ := h2 h4
                  use j
                  exact hj.symm
                }
                apply Classical.axiom_of_choice h3
              }
              obtain ⟨f, hf ⟩ := h2
              have h31 : Function.Injective f := by {
                intro k1 k2 h2
                apply h1.1.1
                rw [hf k1, hf k2, h2]
              }
              have h3 : StrictMono f := by {
                apply Monotone.strictMono_of_injective _ h31
                intro k1 k2 h2
                rw [monotone_2_of_simplex SC J hs]
                rw [← hf k1, ← hf k2]
                rwa [←monotone_2_of_simplex SC I h1.1]
              }
              obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono (hn1 := hn1) SC f h3
              use j
              ext k
              unfold delete_vertex
              rw [hf k, hj]
            }
            {
              intro h1
              obtain ⟨ i, hi⟩ := h1
              rw [hi]
              apply @delete_vertex_is_face SC n1 hn1 J hs
            }
          }
          have insert_vertex (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (v : (cubeG SC)) j :
              ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
            have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
                ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
              intro j2
              by_cases h1 : j2 = j
              {
                use v
                simp only [implies_true, true_and]
                intro i
                have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne (hn1 := hn1)}
                simp only [h1, h3, IsEmpty.forall_iff]
              }
              {
                have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
                  apply almost_surjective_of_insert_index (hn1 := hn1)
                  exact h1
                }
                obtain ⟨ i, hi⟩ := h3
                use (I i)
                simp only [h1, IsEmpty.forall_iff, true_and]
                intro i2 h2
                congr!
                apply insert_index_inj (hn1 := hn1) SC j
                rw [h2, hi]
              }
            }
            obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
            use J
            apply And.intro
            {
              ext1 i
              exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
            }
            exact (h2 j).1 rfl
          }
          have surround_index (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (j : Fin (SC.1 + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
              (hj1 : j ≠ Fin.last SC.1): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
              ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
            unfold insert_index
            have h2 : i.1 < j.1 := by omega
            have h3 : (i+1).1 = i.1 + 1 := by {
              refine Fin.val_add_one_of_lt ?_
              simp only [Nat.succ_eq_add_one]
              show i.1 < n1
              have h6 := Fin.val_lt_last hj1
              omega
            }
            apply And.intro
            {
              simp only [h2, ↓reduceIte]
              exact hij
            }
            simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
          }
          have parent_injective (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) J j
              (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
              : Function.Injective J := by {
            have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
              := by {apply almost_surjective_of_insert_index (hn1 := hn1)}
            intro j1 j2 h4
            have h7 j3 : J j3 = J j → j3 = j := by {
                intro h7
                by_contra h51
                apply h2
                obtain ⟨i3, hi3⟩ := h5 j3 h51
                use i3
                rw [←h7,h1,hi3]
                try rfl
            }
            by_cases h8 : j1 = j
            {
              rw [h8, h7 j2]
              rw [←h8,h4]
            }
            by_cases h9 : j2 = j
            {
              rw [h9, h7 j1]
              rw [←h9,h4]
            }
            obtain ⟨i1, hi1⟩ := h5 j1 h8
            obtain ⟨i2, hi2⟩ := h5 j2 h9
            suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
            apply hs.1
            rw [h1]
            unfold delete_vertex
            rw [← hi1,← hi2, h4]
          }
          have parent_simplex_case_BC (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) J
              (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
              (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
            suffices h4 : simplex SC SC.1 J by {
              rw [child_simplex_char (hn1 := hn1)]
              use 0
              exact h4
            }
            have h4 : J 0 ∉ Set.range I := by {
              intro h5
              obtain ⟨i1, hi1⟩ := h5
              apply h2
              apply funext
              intro k
              apply le_antisymm (h3 k).1
              rw [←hi1]
              apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
            }
            apply And.intro (parent_injective (hn1 := hn1) SC I hs J 0 h1 h4)
            have h5 j2 : j2 < n1 + 1 → J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
              rw [h1]
              unfold delete_vertex insert_index
              congr! with h7
              simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
              rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
              omega
            }
            intro j1 hj1 k1
            apply And.intro
            {
              rw [←hn1] at hj1
              rw [h5 j1 hj1]
              cases j1
              {
                simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
                exact (h3 k1).1
              }
              rename_i j2
              rw [h5 j2]
              apply monotone_1_of_simplex SC I hs
              simp only [Fin.ofNat_eq_cast]
              apply Fin.natCast_mono
              exact Nat.le_of_lt_succ hj1
              exact Nat.le_add_right j2 1
              exact Nat.lt_of_succ_lt hj1
            }
            {
              have h6 := h5 n1 (lt_add_one n1)
              have e1 : (Fin.ofNat (SC.1 + 1) (n1 + 1) : Fin (SC.1 + 1)) = Fin.last SC.1 := by
                rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
              have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
                simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
              rw [e1, e2] at h6
              rw [congrFun h6 k1]
              exact (h3 k1).2
            }
          }
          have parent_simplex_case_AC (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.1)
              (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
              (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
            suffices h4 : simplex SC SC.1 J by {
              rw [child_simplex_char (hn1 := hn1)]
              use j
              exact h4
            }
            have h4 : J j ∉ Set.range I := by {
              intro h5
              obtain ⟨i1, hi1⟩ := h5
              apply h2
              apply funext
              intro k
              apply le_antisymm _ (h3 k).1
              rw [←hi1]
              apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
            }
            have h5 j2 : j2 < SC.1 → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
              intro h6
              rw [h1,hj]
              unfold delete_vertex insert_index
              congr!
              have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.1).1 := by {
                simp only [Fin.ofNat_eq_cast, Fin.val_last]
                rw [Fin.val_cast_of_lt]
                exact h6
                rwa [←hn1] at h6
              }
              simp only [h7,↓reduceIte]
              simp only [Fin.ofNat_eq_cast]
              rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
              rwa [←hn1] at h6
              exact Nat.lt_add_right 1 h6
            }
            apply And.intro (parent_injective (hn1 := hn1) SC I hs J j h1 h4)
            intro j1 hj1 k1
            apply And.intro
            {
              rw [h5 _ hj1]
              by_cases h12 : j1 + 1 < SC.1
              {
                rw [h5 _ h12]
                apply monotone_1_of_simplex SC I hs
                simp only [Fin.ofNat_eq_cast]
                apply Fin.natCast_mono
                apply Nat.le_of_lt_add_one
                rwa [hn1]
                exact Nat.le_add_right j1 1
              }
              have h16 : j1+1 = SC.1 := by omega
              have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
                suffices h15 : j1 = n1 by {
                  simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
                }
                omega
              }
              have h14 : Fin.ofNat _ (j1+1) = j := by {
                rw [hj]
                simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
              }
              rw [h13,h14]
              exact (h3 k1).1
            }
            {
              have h7 : J 0 = I 0 := by {
                have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
                simp only [Fin.ofNat_eq_cast] at h6
                exact h6
              }
              rw [h7,←hj]
              exact (h3 k1).2
            }
          }
          have parent_simplex_case_D (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) J j i
              (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
              (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
            suffices h4 : simplex SC SC.1 J by {
              rw [child_simplex_char (hn1 := hn1)]
              use j
              exact h4
            }
            have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
              apply almost_surjective_of_insert_index (hn1 := hn1)
            }
            have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
              intro h7
              obtain ⟨i3, hi3⟩ := h5 j3 h7
              use i3
              rw [h1, hi3]
              try rfl
            }
            apply And.intro (parent_injective (hn1 := hn1) SC I hs J j h1 h2)
            intro i2 h4 k2
            have h5 := h3 k2
            apply And.intro
            {
              simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
              rw [h1] at h5
              unfold delete_vertex at h5
              have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
                unfold insert_index
                have h7 : i.1 < j.1 := by omega
                simp only [h7, ↓reduceIte]
                exact hij
              }
              by_cases h8 : i2 = j.1
              {
                convert h5.2
                simp only [h8, Fin.cast_val_eq_self]
                have h11 : j ≠ Fin.last SC.1 := by {
                  suffices h12 : j.1 ≠ SC.1 by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
                  rw [←h8]
                  exact Nat.ne_of_lt h4
                }
                have h9 := @surround_index SC n1 hn1 j i hij h11
                rw [h8, h9.2]
                exact Fin.cast_val_eq_self (insert_index (hn1 := hn1) SC j (i + 1))
              }
              by_cases h9 : i2 + 1 = j.1
              {
                rw [←h9] at h6
                simp only [Nat.add_right_cancel_iff] at h6
                convert h5.1
                rw [←h6]
                simp only [Fin.cast_val_eq_self]
                rw [h9]
                simp only [Fin.cast_val_eq_self]
              }
              have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
                apply almost_surjective_of_insert_index (hn1 := hn1)
                intro h12
                apply h8
                rw [← h12]
                simp only [Fin.ofNat_eq_cast]
                rw [Fin.val_cast_of_lt]
                apply lt_trans h4 (lt_add_one SC.1)
              }
              have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
                apply almost_surjective_of_insert_index (hn1 := hn1)
                intro h12
                apply h9
                rw [← h12]
                simp only [Fin.ofNat_eq_cast]
                rw [Fin.val_cast_of_lt]
                omega
              }
              simp only [Fin.ofNat_eq_cast] at h11 h12
              obtain ⟨i3, hi3⟩ := h11
              obtain ⟨i4, hi4⟩ := h12
              rw [hi3, hi4]
              suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
              apply monotone_1_of_simplex SC I hs
              have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
                apply insert_index_strict_mono (hn1 := hn1)
              }
              rw [←h21.le_iff_le]
              rw [←hi3, ← hi4]
              refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
              exact Nat.le_of_succ_le h4
              exact Nat.le_succ i2
            }
            {
              have h11 : (J (Fin.last SC.1) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
                simp only [Fin.val_fin_le]
                by_cases h12 : Fin.last SC.1 = j
                {
                  rw [h12]
                  apply le_trans h5.2
                  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
                }
                obtain ⟨ i3, hi3⟩ := h6 _ h12
                rw [←hi3]
                apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
              }
              have h13 := last_of_simplex SC I hs k2
              apply le_trans h11 (le_trans h13 _)
              simp only [add_le_add_iff_right, Fin.val_fin_le]
              by_cases h14 : 0 = j
              {
                rw [h14]
                apply le_trans _ h5.1
                apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
              }
              {
                obtain ⟨i3, hi3⟩ := h6 _ h14
                rw [← hi3]
                apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
              }
            }
          }
          let coord_change_count (SC : SpernerCube) (v1 v2 : (cubeG SC)) := Finset.card {i | v1 i ≠ v2 i}
          have ccc_add (SC : SpernerCube) {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
              coord_change_count SC (I i1) (I i3) =
              coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
            unfold coord_change_count
            rw [←Finset.card_union_of_disjoint]
            congr
            apply Finset.ext_iff.mpr
            intro k2
            simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            rw [←Decidable.not_and_iff_not_or_not]
            apply Iff.intro
            {
              intro h3 h4
              apply h3
              rw [h4.1, h4.2]
            }
            {
              intro h2 h3
              apply h2
              have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
              have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
              rw [h3] at h4 ⊢
              suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
              exact Fin.le_antisymm h4 h5
            }
            {
              apply Finset.disjoint_filter.mpr
              intro k1 hk1 h2 h3
              apply h3
              have h4 : ∀ k, I i1 k ≤ I i2 k := monotone_1_of_simplex SC I hs i1 i2 h1.1
              have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
              have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
                apply le_add_one_of_simplex _ _ hs
              }
              apply le_antisymm (monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
              apply le_trans h6 h5
            }
          }
          have ccc_pos (SC : SpernerCube) {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
              : 0 < coord_change_count SC (I i1) (I i2) := by {
            unfold coord_change_count
            by_contra! h2
            apply h1
            apply hs.1
            simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
            apply funext
            intro k
            rw [Finset.filter_eq_empty_iff] at h2
            simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
            apply h2
          }
          let ccc_fun (SC : SpernerCube) {m} (I : Fin (m+1)→ (cubeG SC)) (i : Fin (m+1)) : Fin (SC.1 + 1 )
              := ⟨coord_change_count SC (I 0) (I i), by {
                refine Nat.lt_succ_of_le ?_
                exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
              }⟩
          have ccc_fun_strict_mono (SC : SpernerCube) {m} I (hs : simplex SC m I) :
              StrictMono (ccc_fun SC I) := by {
            intro i1 i2 h1
            unfold ccc_fun
            simp only [Fin.mk_lt_mk]
            have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨(Fin.zero_le i1), (Fin.le_of_lt h1)⟩
            rw [ccc_add SC I hs 0 i1 i2 h3]
            simp only [lt_add_iff_pos_right, gt_iff_lt]
            apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
          }
          have ccc_fun_is_insert_index (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) :
              ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
            apply is_insert_index_of_strict_mono (hn1 := hn1)
            apply ccc_fun_strict_mono SC I hs
          }
          have ccc_fun_case_D_iff (SC : SpernerCube) {m} I (hs : simplex SC m I) :
              case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.1 := by {
            have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.1) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k := by {
              unfold ccc_fun coord_change_count
              rw [Fin.mk.inj_iff]
              have h3 : SC.1 = Fintype.card (Fin SC.1) := by {exact Eq.symm (Fintype.card_fin SC.1)}
              simp only [ne_eq, Fin.val_last]
              conv_lhs => rhs; rw [h3]
              rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            }
            apply Iff.trans _ h1.symm
            unfold case_D
            apply Iff.intro
            {
              intro h2 k1
              obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
              intro h3
              apply hi2
              apply le_antisymm
              {
                rw [h3]
                apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
              }
              exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
            }
            {
              contrapose!
              intro h2
              obtain ⟨k2, ⟨q, hq⟩⟩ := h2
              use k2
              rw [hq, hq]
            }
          }
          have last_eq_first_add_one (SC : SpernerCube) J (hs : simplex SC SC.1 J)
              : ∀ k, (J (Fin.last SC.1) k).1 = (J 0 k).1 + 1 := by {
            have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
              apply is_id_of_strict_mono
              apply ccc_fun_strict_mono SC J hs
            }
            have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
            unfold case_D at h2
            intro k
            apply le_antisymm (last_of_simplex SC J hs k)
            apply Nat.add_one_le_of_lt
            obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
            have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
            apply lt_of_lt_of_le _ h4
            apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
          }
          have delete_vertex_ccc_fun_match (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J (hs : simplex SC SC.1 J) j1 j2
              (h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
              : (j1 = 0 → j2 = Fin.last SC.1) ∧ (j1 ≠ 0 → j1 = j2) := by {
            let I := @delete_vertex SC n1 hn1 j1 J
            have hsI : simplex SC n1 I := by {
              suffices h2 : is_face SC I J by {exact h2.1}
              rw [@child_simplex_char SC n1 hn1 I J hs]
              use j1
            }
            have scnpos : 0 < SC.1 := by omega
            by_cases h4 : j1 = 0
            {
              simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
              have h5 : I 0 = J 1 := by {
                unfold I delete_vertex insert_index
                congr!
                rw [h4]
                simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
                simp only [Fin.val_one']
                refine Eq.symm (Nat.mod_eq_of_lt ?_)
                exact Nat.lt_add_of_pos_left scnpos
              }
              symm
              by_contra h6
              obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
              have h8 : (ccc_fun SC I i1).1 = SC.1 := by {
                unfold I
                rw [h1, ← hi1]
                simp only [Fin.val_last]
              }
              unfold ccc_fun at h8
              simp only [h5] at h8
              unfold I delete_vertex at h8
              let c2 := coord_change_count SC (J 0) (J 1)
              have c2pos : 0 < c2 := by {
                apply ccc_pos _ _ hs
                simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
                omega
              }
              let j3 := @insert_index SC n1 hn1 j1 i1
              have h9 : (ccc_fun SC J j3).1 = c2 + SC.1 := by {
                simp only [← h8]
                apply ccc_add SC J hs
                simp only [Fin.zero_le, true_and]
                suffices h9 : j3 ≠ j1 by {
                  rw [h4] at h9
                  exact Fin.one_le_of_ne_zero h9
                }
                apply insert_index_ne (hn1 := hn1)
              }
              have h10 : c2 + SC.1 ≤ SC.1 := by {
                rw [←h9]
                exact Fin.is_le (ccc_fun SC J j3)
              }
              simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
              omega
            }
            simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
            have h2 : I 0 = J 0 := by {
              unfold I delete_vertex
              congr!
              unfold insert_index
              simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
                  ite_eq_left_iff, not_lt, Fin.le_zero_iff, one_ne_zero, imp_false]
            }
            have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
              apply is_id_of_strict_mono
              apply ccc_fun_strict_mono SC J hs
            }
            symm
            by_contra h5
            obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
            have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
              unfold ccc_fun
              simp [h2]
              congr
              rw [hi1]
              try rfl
            }
            rw [h1, h3 j2] at h6
            contrapose h6
            apply insert_index_ne (hn1 := hn1)
          }
          have case_D_iff_not_end_1 (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) j
              (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
              case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.1 := by {
            rw [ccc_fun_case_D_iff SC I hs, h1]
            have h2 : j ≠ 0 := by {
              intro h3
              apply @insert_index_ne SC n1 hn1 j 0
              rw [←h1, h3]
              unfold ccc_fun coord_change_count
              simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
            }
            simp only [ne_eq, h2, not_false_eq_true, true_and]
            apply Iff.intro
            {
              intro h3 h4
              apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
              rw [h3,h4]
            }
            {
              intro h3
              have h32 : Fin.last SC.1 ≠ j := fun a ↦ h3 (Eq.symm a)
              obtain ⟨i2, hi2⟩ := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.1) h32
              apply le_antisymm
              exact Fin.le_last (insert_index (hn1 := hn1) SC j (Fin.last n1))
              rw [hi2]
              have h4 := @insert_index_strict_mono SC n1 hn1 j
              rw [h4.le_iff_le]
              exact Fin.le_last i2
            }
          }
          have case_D_iff_not_end_2 (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J (hs : simplex SC SC.1 J) j :
              case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.1 := by {
            let I := @delete_vertex SC n1 hn1 j J
            have hsI : simplex SC n1 I := by {
              suffices h2 : is_face SC I J by exact h2.1
              rw [@child_simplex_char SC n1 hn1 I J hs]
              use j
            }
            obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
            have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
            by_cases h2 : j = 0
            {
              rw [ccc_fun_case_D_iff SC I hsI]
              simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
              rw [←h1.1 h2, hj2]
              apply insert_index_ne (hn1 := hn1)
            }
            rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
            rw [hj2, ← h1.2 h2]
          }
          have same_delete_index_eq_iff (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J1 J2 j
              (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
              : J1 = J2 ↔ J1 j = J2 j := by {
            apply Iff.intro (fun a ↦ congrFun a j)
            intro h2
            ext1 j2
            by_cases h3 : j2 = j
            rw [h3,h2]
            obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
            rw [hi1]
            exact congrFun h1 i1
          }
          have case_D_parent_count (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) (h1 : case_D SC I )
              : Finset.card {J : Fin (SC.1 + 1) → (cubeG SC) | is_face SC I J} = 2 := by {
            obtain ⟨j1, hj1⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
            have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.1 := by {
              rw [←case_D_iff_not_end_1 (hn1 := hn1) SC I hs j1 hj1]
              exact h1
            }
            have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
              obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
              rw [← ha]
              simp only [Fin.val_succ, Nat.add_right_cancel_iff]
              use ⟨a.1, by {rw [hn1]; exact a.2}⟩
            }
            obtain ⟨i1, hi1⟩ := h3
            have h32 : i1 ≤ i1 + 1 := by {
              refine Fin.le_of_lt ?_
              refine Fin.lt_add_one_iff.mpr ?_
              show i1.1 < n1
              have h3 := Fin.val_lt_last h2.2
              omega
            }
            have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
            have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
              rw [Fin.le_def, Fin.le_def, ←h11.2]
              apply And.intro
              rw [←h11.1]
              apply Nat.le_add_right
              apply Nat.le_add_right
            }
            have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
              have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
                  = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
                rw [← h11.2, ←h11.1]
              }
              have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
                  + coord_change_count SC (I i1) (I (i1 + 1)) := by {
                apply ccc_add SC I hs
                simp only [Fin.zero_le, true_and, h32]
              }
              rw [← hj1, h4] at h3
              simp only [Nat.add_left_cancel_iff] at h3
              exact h3.symm
            }
            have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
              unfold coord_change_count at h3
              rw [Finset.card_eq_two] at h3
              convert h3
              simp only [ne_eq]
              rw [←Finset.coe_eq_pair]
              simp only [Finset.coe_filter, Finset.mem_univ, true_and]
            }
            obtain ⟨k1, ⟨k2, h4⟩⟩ := h4
            have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
              have h5 := Set.mem_insert k1 {k2}
              rwa [←h4.2] at h5
            }
            have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
              have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
              rwa [←h4.2] at h5
            }
            have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
                I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
              intro h21
              let ins : (cubeG SC) := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
              obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
              have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
                intro k
                unfold ins
                have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
                by_cases h12 : k = k3
                simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
                exact monotone_1_of_simplex SC I hs _ _ h32 k3
                simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
                exact monotone_1_of_simplex SC I hs _ _ h32 k
              }
              have h22 : J3 j1 k3 ≠ I i1 k3 := by {
                rw [hJ3.2]
                unfold ins
                simp only [↓reduceIte, ne_eq]
                exact h21.symm
              }
              have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
                by_cases h24 : k3 = k1
                use k2
                rw [h24]
                apply And.intro h4.1 hk2
                use k1
              }
              have h7 : ins ∉ Set.range I := by {
                intro h9
                obtain ⟨i2,hi2⟩ := h9
                rw [forall_and, ← hi2] at h6
                rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
                have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
                  refine (WCovBy.le_and_le_iff ?_).mp h6
                  apply And.intro h32
                  intro i3 h33
                  simp only [not_lt]
                  exact Fin.add_one_le_of_lt h33
                }
                cases' h13 with h13 h13
                apply h22
                rw [hJ3.2, ←hi2, h13]
                obtain ⟨k4, hk4⟩ := h23
                apply hk4.2
                rw [←h13, hi2]
                unfold ins
                simp only [right_eq_ite_iff]
                intro h33
                exact False.elim $ hk4.1 h33.symm
              }
              use J3
              apply And.intro hJ3.1 (And.intro _ h22)
              apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
              rwa [hJ3.2]
              rwa [hJ3.2]
            }
            obtain ⟨J1, hJ1⟩ := h5 k1 hk1
            obtain ⟨J2, hJ2⟩ := h5 k2 hk2
            have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
              → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
              intro h14 h13 k3
              rw [h14]
              apply And.intro
              apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
              apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
            }
            have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
                → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
              intro h9
              have h6 := h6 J3 h9.1 h9.2.1
              have h31 := h3
              rw [h9.1] at h31
              have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
              unfold delete_vertex at h31
              rw [h31] at h21
              have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
              have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
                rw [h9.1]
                apply h22 _ _ h21
                apply ccc_pos SC
                exact h9.2.1.2.1
                symm
                apply insert_index_ne (hn1 := hn1)
              }
              apply And.intro
              {
                apply le_antisymm (h6 k3).2
                rw [Fin.le_def]
                have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
                apply le_trans h24
                apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
              }
              intro k4 hk4
              contrapose! h23
              refine Finset.one_lt_card_iff.mpr ?_
              use k3, k4
              simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
              exact And.intro h9.2.2.symm (And.intro h23.symm hk4)
            }
            refine Finset.card_eq_two.mpr ?_
            use J1, J2
            apply And.intro
            {
              have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
              intro h9
              apply hJ2.2.2
              rw [←h9, h71]
            }
            apply subset_antisymm
            {
              intro J3
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              intro hJ3
              have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
              obtain ⟨j2, hj2⟩ := h14
              rw [hj2] at hj1
              have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
              have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
              rw [←hj2] at h15
              have h16 : j2 = j1 := h13.2 (h15.mp h1).1
              rw [h16] at hj2
              rw [same_delete_index_eq_iff (hn1 := hn1) SC J3 J1 j1, same_delete_index_eq_iff (hn1 := hn1) SC J3 J2 j1]
              have h71 := h7 J1 k1 hJ1
              have h72 := h7 J2 k2 hJ2
              have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
                suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
                intro h19
                apply @insert_index_ne SC n1 hn1 j1 i1
                apply hJ3.2.1.1
                rw [h19, hj2]
                try rfl
              }
              obtain ⟨k5, hk5⟩ := h18
              have h73 := h7 J3 k5 ⟨hj2, ⟨hJ3, hk5⟩⟩
              clear h15 h13
              have h19 : k5 = k1 ∨ k5 = k2 := by {
                have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
                  rw [←h73.1]
                  exact hk5.symm
                }
                exact h4.2.subset h21
              }
              have h20 (J4 : _ → (cubeG SC)) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
                  → J3 j1 = J4 j1 := by {
                intro h21
                apply funext
                intro k6
                by_cases h22 : k5 = k6
                rw [←h22,h21.1,h73.1]
                rw [h21.2 k6 h22, h73.2 k6 h22]
              }
              cases h19
              left
              rename_i h21
              apply h20
              rwa [h21]
              right
              rename_i h21
              apply h20
              rwa [h21]
              rw [←hJ2.1, ←hj2]
              try (any_goals exact hn1)
              rw [←hJ1.1, ←hj2]
            }
            {
              refine Finset.insert_subset ?_ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hJ1.2.1
              simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hJ2.2.1
            }
          }
          have unique_const_ABC (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) k1 q1
              (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
            intro k2 h3 h2
            let s : Finset (Fin SC.1) := {i | I 0 i ≠ I (Fin.last n1) i}
            have h4 : n1 ≤ s.card := by {
              obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
              show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
              rw [hj]
              unfold insert_index
              simp only [Fin.val_last]
              by_cases h11 : n1 < j.1
              simp only [h11, ↓reduceIte, le_refl]
              simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
            }
            have h6 : 2 ≤ sᶜ.card := by {
              show 1 < sᶜ.card
              rw [Finset.one_lt_card]
              use k2
              unfold s
              simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
                  Finset.mem_univ,h2, and_self, true_and]
              use k1
              apply And.intro _ h3.symm
              rw [h1,h1]
            }
            have h7 := add_le_add h4 h6
            simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
            rw [←hn1,add_le_add_iff_left] at h7
            simp only [Nat.not_ofNat_le_one] at h7
          }
          have case_AC_ex_unique (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) k1 q
              (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.2.1)
              : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.1) J ∧ is_face SC I J := by {
            have h1 k2 : I 0 k2 ≠ Fin.last SC.2.1 := by {
              intro h11
              have h12 : k1 ≠ k2 := by {
                intro h13
                apply hAC
                rw [←hABC 0,h13,h11]
              }
              apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
              apply le_antisymm
              apply monotone_1_of_simplex SC I hs
              exact Fin.zero_le (Fin.last n1)
              rw [h11]
              exact Fin.le_last (I (Fin.last n1) k2)
            }
            let ins2 : (cubeG SC) := fun k ↦ (I 0 k) + 1
            have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
              apply Fin.val_add_one_of_lt
              rw [Fin.lt_last_iff_ne_last]
              exact h1 k
            }
            obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.1)
            have h3 : J1 (Fin.last SC.1) ≠ I (Fin.last n1) := by {
              intro h12
              have h11 : I 0 k1 = I 0 k1 + 1 := by {
                show I 0 k1 = ins2 k1
                rw [←hJ1.2, h12,hABC,hABC]
              }
              simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
              apply @p_ne_zero_of_cube SC n1 hn1
              simp only [Fin.last_eq_zero_iff, h11]
            }
            have h4 : is_face SC I J1 := by {
              apply parent_simplex_case_AC (hn1 := hn1) SC I hs J1 (Fin.last SC.1) rfl hJ1.1 h3
              intro k2
              rw [hJ1.2]
              apply And.intro
              {
                rw [Fin.le_def, h2 k2]
                apply le_add_one_of_simplex SC I hs
              }
              rw [h2 k2]
            }
            use J1
            simp only
            apply And.intro (And.intro hJ1.1 h4)
            intro J2 hJ2
            rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
            rw [hJ1.2]
            apply funext
            intro k1
            ext
            have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
            rw [h5, h2 k1]
            suffices h6 : I 0 = J2 0 by {rw [h6]}
            rw [hJ2.1]
            unfold delete_vertex insert_index
            congr!
            simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
              not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
            rw [←hn1]
            omega
          }
          have case_B_not_last (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (h1 : case_B SC I) J
              (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.1) J ∧ is_face SC I J) : False := by {
            have h3 := last_eq_first_add_one SC J h2.2.2.1
            obtain ⟨k1, hk1⟩ := h1
            have h4 : I 0 = J 0 := by {
              rw [h2.1]
              unfold delete_vertex insert_index
              congr!
              simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
                  not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
              rw [←hn1]
              omega
            }
            have h5 := (J (Fin.last SC.1) k1).is_le
            rw [h3 k1,←h4,hk1 0] at h5
            contrapose! h5
            exact lt_add_one SC.2.1
          }
          have case_BC_ex_unique (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) k1 q
              (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
              : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
            have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
              intro h11
              have h12 : k1 ≠ k2 := by {
                intro h13
                apply hBC
                rw [←hABC (Fin.last n1),h13,h11]
              }
              apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
              apply le_antisymm
              apply monotone_1_of_simplex SC I hs
              exact Fin.zero_le (Fin.last n1)
              rw [h11]
              exact Fin.zero_le (I 0 k2)
            }
            let ins2 : (cubeG SC) := fun k ↦ (I (Fin.last n1) k) - 1
            have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
            have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1 := by {
              rw [h22]
              apply Nat.sub_one_add_one (Fin.val_ne_zero_iff.mpr (h1 k))
            }
            obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
            have h3 : J1 0 ≠ I 0 := by {
              intro h12
              have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
                rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
              }
              simp only [Nat.add_eq_left, one_ne_zero] at h11
            }
            have h4 : is_face SC I J1 := by {
              apply parent_simplex_case_BC (hn1 := hn1) SC I hs J1 hJ1.1 h3
              intro k2
              rw [hJ1.2]
              apply And.intro
              rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
              exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
              rw [h21 k2]
            }
            use J1
            simp only
            apply And.intro (And.intro hJ1.1 h4)
            intro J2 hJ2
            rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
            apply funext
            intro k1
            ext
            have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
            have h6 : I (Fin.last n1) = J2 (Fin.last SC.1) := by {
              rw [hJ2.1]
              unfold delete_vertex insert_index
              simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
              congr!
            }
            rw [←h6, ←h21 k1] at h5
            omega
          }
          have zero_ne_last (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} : 0 ≠ Fin.last SC.1 := by {
            simp only [ne_eq, Fin.zero_eq_last_iff]
            rw [←hn1]
            omega
          }
          have case_A_not_zero (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (h1 : case_A SC I) J
              (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
            have h3 := last_eq_first_add_one SC J h2.2.2.1
            obtain ⟨k1, hk1⟩ := h1
            have h4 : I (Fin.last n1) = J (Fin.last SC.1) := by {
              rw [h2.1]
              unfold delete_vertex insert_index
              simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
              congr!
            }
            apply Nat.zero_ne_add_one (J 0 k1).1
            rw [←h3 k1,← h4,hk1]
            try rfl
          }
          have case_ABC_count_disj (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I k1 q
              (hABC : ∀ i, I i k1 = q) : Finset.card {J | is_face SC I J}
              = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
              + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.1) J ∧ is_face SC I J} := by {
            have hnd : ¬ case_D SC I := by {
              contrapose! hABC
              exact hABC k1 q
            }
            rw [←Finset.card_union_of_disjoint]
            congr
            ext J
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            apply Iff.intro
            {
              intro h1
              simp only [h1, and_true]
              have hsJ := h1.2.1
              rw [child_simplex_char (hn1 := hn1) (hs := hsJ)] at h1
              obtain ⟨j1, hj1⟩ := h1
              have h2 := @case_D_iff_not_end_2 SC n1 hn1 J hsJ j1
              rw [hj1,h2] at hnd
              have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
              cases' h3 with h3 h3
              rw [hj1,h3]
              exact Or.inl rfl
              rw [hj1,h3]
              exact Or.inr rfl
            }
            {
              intro h1
              rw [←or_and_right] at h1
              exact h1.2
            }
            apply Finset.disjoint_filter.mpr
            intro J h1 h2 h3
            apply @zero_ne_last SC n1 hn1
            apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
            rw [←h2.1,←h3.1]
          }
          have case_C_parent_count (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) (h1 : case_C SC I )
              : Finset.card {J : Fin (SC.1 + 1) → (cubeG SC) | is_face SC I J} = 2 := by {
            obtain ⟨k1,q, h1⟩ := h1
            have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
            have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
            rw [Fintype.existsUnique_iff_card_one] at h2 h3
            rw [case_ABC_count_disj (hn1 := hn1) SC I k1 q h1.2,h2,h3]
            try exact hn1
          }
          have case_B_parent_count (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) (h2 : case_B SC I )
              : Finset.card {J : Fin (SC.1 + 1) → (cubeG SC) | is_face SC I J} = 1 := by {
            obtain ⟨k1, h1⟩ := id h2
            have h4 : Fin.last SC.2.1 ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
            have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
            rw [Fintype.existsUnique_iff_card_one] at h3
            rw [case_ABC_count_disj (hn1 := hn1) SC I k1 (Fin.last SC.2.1) h1, h3]
            simp only [Nat.add_eq_left]
            apply Finset.card_filter_eq_zero_iff.mpr
            intro J h5
            apply case_B_not_last (hn1 := hn1) SC I h2
            try exact hn1
          }
          have case_A_parent_count (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) (h2 : case_A SC I )
              : Finset.card {J : Fin (SC.1 + 1) → (cubeG SC) | is_face SC I J} = 1 := by {
            obtain ⟨k1, h1⟩ := id h2
            have h4 : Fin.last SC.2.1 ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
            have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
            rw [Fintype.existsUnique_iff_card_one] at h3
            rw [case_ABC_count_disj (hn1 := hn1) SC I k1 0 h1, h3]
            simp only [Nat.add_eq_right]
            apply Finset.card_filter_eq_zero_iff.mpr
            intro J h5
            apply case_A_not_zero (hn1 := hn1) SC I h2
            try exact hn1
          }
          have boundary_is_A_or_B (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hbf : @is_boundary_face SC n1 I)
              : case_A SC I ∨ case_B SC I := by {
            have hs : simplex SC n1 I := by {
              obtain ⟨J,hJ⟩ := hbf
              exact hJ.1.1
            }
            unfold is_boundary_face at hbf
            rw [Fintype.existsUnique_iff_card_one] at hbf
            have h1 := one_of_ABCD SC I
            rw [←or_assoc] at h1
            cases' h1 with h1 h1
            assumption
            cases' h1 with h1 h1
            rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
            simp only [OfNat.ofNat_ne_one] at hbf
            rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
            simp only [OfNat.ofNat_ne_one] at hbf
          }
          have case_B_boundary (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I)
              (h1 : case_B SC I) : is_boundary_face SC I :=
            (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)
          have parent_count (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I (hs : simplex SC n1 I) :
              Finset.card {J : Fin (SC.1 + 1) → (cubeG SC) | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
            simp only [Set.mem_setOf_eq]
            have h1 := one_of_ABCD SC I
            rw [←or_assoc] at h1
            cases' h1 with h1 h1
            left
            cases' h1 with h2 h2
            exact @case_A_parent_count SC n1 hn1 I hs h2
            exact @case_B_parent_count SC n1 hn1 I hs h2
            right
            cases' h1 with h2 h2
            exact @case_C_parent_count SC n1 hn1 I hs h2
            exact @case_D_parent_count SC n1 hn1 I hs h2
          }
          have complete_simplex_iff {SC : SpernerCube} m I(hs : simplex SC m I) :
              complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.2.2.1 (I i) = c := by {
            apply Iff.intro
            {
              intro h1 c hc
              rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
            }
            {
              intro c1
              apply And.intro hs
              refine Set.toFinset_inj.mp ?_
              refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
              {
                simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
                  Set.image_univ]
                intro c hc
                simp only [Set.mem_range, c1 c hc]
              }
              let f1 := fun (j : ℕ) ↦ SC.2.2.1 (I (Fin.ofNat _ j))
              apply Finset.card_le_card_of_surjOn f1
              intro j h1
              simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
                Set.mem_range] at h1
              obtain ⟨i, hi⟩ := h1
              use i
              simp only [Set.coe_toFinset, Set.mem_setOf_eq]
              apply And.intro (Fin.is_le i)
              unfold f1
              rw [← hi]
              simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
            }
          }
          have rl_inj_of_complete {SC : SpernerCube} m I (hcs : complete_simplex SC m I):
              ∀ i1 i2, SC.2.2.1 (I i1) = SC.2.2.1 (I i2) → i1 = i2 := by {
            let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.2.2.1 (I j))
            suffices h1 : Function.Injective f1 by {
              intro i1 i2 h2
              apply h1
              unfold f1
              rw [h2]
            }
            have h2 := hcs.2
            apply Function.Surjective.injective_of_finite
            try rfl
            rw [complete_simplex_iff _ _ hcs.1] at hcs
            intro c
            obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
            use a
            unfold f1
            rw [ha]
            exact Fin.cast_val_eq_self c
          }
          have char_complete_face {SC : SpernerCube} {n1 : ℕ} {hn1 : n1 + 1 = SC.1} I J (hs : simplex SC SC.1 J) :
              complete_simplex SC n1 I ∧ is_face SC I J
              ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
              ∧ ∀ (c:ℕ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.2.2.1 (J i2) = c := by {
            apply Iff.intro
            {
              rw [child_simplex_char (hn1 := hn1)]
              intro h1
              obtain ⟨i, hi1⟩ := h1.2
              use i
              apply And.intro hi1
              intro c hc
              have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
              obtain ⟨j, hj⟩ := h2
              rw [← hj, hi1]
              unfold delete_vertex
              use @insert_index SC n1 hn1 i j
              apply And.intro _ rfl
              apply insert_index_ne (hn1 := hn1)
              exact hs
            }
            {
              intro h1
              obtain ⟨i, hi1⟩ := h1
              have hface : is_face SC I J := by {
                rw [child_simplex_char (hn1 := hn1)]
                use i
                exact hi1.1
                exact hs
              }
              apply And.intro _ hface
              rw [complete_simplex_iff n1 I hface.1]
              intro c hc
              obtain ⟨i2, hi2⟩ := hi1.2 c hc
              have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
              obtain ⟨j, hj⟩ := h3
              use j
              rw [hi1.1, ← hi2.2, hj]
              try rfl
            }
          }
          have complete_child_uniq {SC : SpernerCube} {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J (hcs : complete_simplex SC SC.1 J) :
              ∃! (I : Fin (n1+1) → (cubeG SC)), complete_simplex SC n1 I ∧ is_face SC I J := by {
            have h4 : ∃ i, SC.2.2.1 (J i) = SC.1 := by {
              rw [← Set.mem_range, hcs.2]
              simp only [Set.mem_setOf_eq, le_refl]
            }
            obtain ⟨i, hi⟩ := h4
            let I := @delete_vertex SC n1 hn1 i J
            have hs2 : simplex SC n1 I := by {
              apply delete_vertex_simplex (hn1 := hn1)
              exact hcs.1
            }
            use I
            have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
            {
              rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
              use i
              apply And.intro rfl
              rw [complete_simplex_iff] at hcs
              {
                intro c hc
                have h3 : c ≤ SC.1 := by omega
                obtain ⟨i2, hi2⟩ := hcs c h3
                use i2
                apply And.intro _ hi2
                intro h4
                rw [h4, hi, ← hn1] at hi2
                rw [← hi2] at hc
                revert hc
                simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
              }
              {
                exact hcs.1
              }
            }
            simp only
            apply And.intro h1
            intro I2 h2
            rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
            obtain ⟨i2, hi2⟩ := h2
            have h2 : SC.2.2.1 (J i2) = SC.1 := by {
              let c2 := SC.2.2.1 (J i2)
              suffices h3 : ¬ (c2 ≤ n1) by {
                apply le_antisymm (SC.2.2.2 (J i2)).1
                omega
              }
              intro h2
              obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
              apply hi3.1
              apply rl_inj_of_complete SC.1 J hcs
              exact hi3.2
            }
            suffices h3 : i2 = i by {
              rw [hi2.1, h3]
            }
            apply rl_inj_of_complete SC.1 J hcs
            rw [h2]
            exact (Eq.symm hi)
          }
          have incomplete_childs {SC : SpernerCube} {n1 : ℕ} {hn1 : n1 + 1 = SC.1} J (hs : simplex SC SC.1 J)
              (hnc : ¬ complete_simplex SC SC.1 J):
              Even (Finset.card {I : Fin (n1 + 1) → (cubeG SC) | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
            let S : Finset _ := {I : Fin (n1 + 1) → (cubeG SC) | complete_simplex SC n1 I ∧ is_face SC I J}
            let c := S.card
            suffices h1 : c > 0 → c = 2 by {
              suffices h2 : Even c by {exact h2}
              by_cases h3 : c > 0
              rw [h1 h3]
              exact even_two
              use 0
              omega
            }
            intro cpos
            have h1 : Finset.Nonempty S := by {
              apply Finset.card_ne_zero.mp
              omega
            }
            obtain ⟨I1, h1⟩ := h1
            have hI1S := h1
            unfold S at h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
            obtain ⟨i1, hi1⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
            apply Finset.card_eq_two.mpr
            have h2 : SC.2.2.1 (J i1) ≤ n1 := by {
              by_contra h3
              apply hnc
              rw [complete_simplex_iff _ _ hs]
              intro c hc
              by_cases h4 : c ≤ n1
              {
                obtain ⟨i2, hi2⟩ := hi1.2 c h4
                use i2
                exact hi2.2
              }
              {
                use i1
                have h6 : c = SC.1 := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
                rw [h6]
                apply le_antisymm (SC.2.2.2 (J i1)).1
                exact le_of_eq_of_le hn1.symm (not_le.mp h3)
              }
            }
            obtain ⟨i2, hi2⟩ := hi1.2 (SC.2.2.1 (J i1)) h2
            let I2 := @delete_vertex SC n1 hn1 i2 J
            have hI2S : I2 ∈ S := by {
              unfold S
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [@char_complete_face SC n1 hn1 I2 J hs]
              use i2
              apply And.intro rfl
              intro c hc
              obtain ⟨i3, hi3⟩ := hi1.2 c hc
              by_cases h4 : i3 = i2
              {
                use i1
                rw [← hi3.2,h4, hi2.2]
                exact And.intro hi2.1.symm rfl
              }
              {
                use i3
                exact And.imp_left (fun a ↦ h4) hi3
              }
            }
            use I1, I2
            apply And.intro
            {
              intro h3
              apply hi2.1
              apply @delete_vertex_inj SC n1 hn1 J hs
              rw [← hi1.1, h3]
            }
            ext I3
            simp only [Finset.mem_insert, Finset.mem_singleton]
            apply Iff.intro
            {
              intro h3
              unfold S at h3
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
              have h31 := h3
              rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
              obtain ⟨i3, hi3⟩ := h3
              by_contra h4
              simp only [not_or] at h4
              rw [hi1.1] at h4
              have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
                intro i4 h8 h9
                apply h8
                rw [hi3.1, h9]
              }
              have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
              obtain ⟨k1, hk1⟩ := h5 i1 (h7 i1 h4.1)
              obtain ⟨k2, hk2⟩ := h5 i2 (h7 i2 h4.2)
              apply hi2.1
              suffices h7 : k1 = k2 by {
                rw [hk1, hk2, h7]
              }
              apply rl_inj_of_complete n1 I3 h31.1
              rw [hi3.1]
              unfold delete_vertex
              rw [← hk1, ← hk2]
              exact hi2.2.symm
            }
            {
              intro h5
              cases h5
              rename_i h9
              rwa [h9]
              rename_i h9
              rwa [h9]
            }
          }
          have complete_boundary_face_last {SC : SpernerCube} {n1 : ℕ} {hn1 : n1 + 1 = SC.1} (I : Fin (n1 + 1) → (cubeG SC))
              (hcbf : complete_boundary_face SC I) :
              ∀ i, ∀ j, j.1 + 1 = SC.1 → (I i j).1 = SC.2.1 := by {
            intro i j hj
            revert i
            have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
            have h1 : j.1 = n1 := by omega
            have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.2.2.1 (I i) = n2 := by {
              intro n2 hn2
              rw [← Set.mem_range, hcbf.2.2]
              simp only [Set.mem_setOf_eq, hn2]
            }
            have h6 (j2 : Fin SC.1) : j2.1 ≤ n1 := by omega
            cases h3
            {
              rename_i h1
              obtain ⟨j2, hj2⟩ := h1
              exfalso
              obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
              have h5 := ((SC.2.2.2 (I i)).2 j2).1 (hj2 i)
              exact h5 hi
            }
            {
              rename_i h1
              obtain ⟨j2, hj2⟩ := h1
              have hj3 i : (I i j2).1 = SC.2.1 := by {
                rw [hj2 i]
                exact Fin.val_last SC.2.1
              }
              suffices h3 : j = j2 by {
                intro i
                rw [h3, hj3 i]
              }
              have h3 := SC.2.2.2
              obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
              have h5 := ((SC.2.2.2 (I i)).2 j2).2 (hj3 i)
              rw [hi] at h5
              ext
              rw [h1]
              exact Nat.le_antisymm h5 (h6 j2)
            }
          }
          have handshake_3 {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop) (c : A → Prop)
              (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
              : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
            rw [Finset.odd_sum_iff_odd_card_odd]
            rw [iff_eq_eq]
            congr
            ext a
            exact h1 a
          }
          have handshake_2 {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop)
              (c : A → Prop) (d : B → Prop)
              (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
              (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
              Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
            intro h3
            have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
              apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            }
            let r2 b a := r a b
            rw [handshake_3 r2 d h2, ←h5]
            rwa [←handshake_3 r c h1]
          }
          have handshake_1 {A B : Type} [Fintype A] [Fintype B] (r : A → B → Prop)
              (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
              (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
              (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card {a | c2 a ∧ r a b}))
              (h3 : ∀ a, c3 a → Finset.card {b | r a b} ∈ {c | c = 1 ∨ c = 2})
              (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
              (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
              : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
            let r2 a b := c2 a ∧ r a b
            apply handshake_2 r2
            {
              intro a
              rw [h5]
              by_cases p1 : c2 a
              unfold r2
              simp only [p1, and_true, true_and]
              rw [Fintype.existsUnique_iff_card_one]
              apply Iff.intro
              {
                intro p2
                use 0
                rwa [mul_zero, zero_add]
              }
              {
                intro p2
                have p3 := h3 a (h6 a p1)
                simp only [Set.mem_setOf_eq] at p3
                cases p3
                rename_i p4
                exact p4
                rename_i p4
                rw [p4] at p2
                exfalso
                revert p2
                simp only [imp_false, Nat.not_odd_iff_even, even_two]
              }
              {
                unfold r2
                simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
              }
            }
            {
              intro b
              by_cases p1 : d1 b
              {
                simp only [p1, true_iff]
                use 0
                rw [mul_zero, zero_add]
                rw [← Fintype.existsUnique_iff_card_one]
                exact h1 b p1
              }
              {
                simp only [p1, false_iff]
                intro p2
                have p5 : Finset.Nonempty {a | r2 a b} := by {
                  have p3 : Odd (Finset.card {a | r2 a b}) := by {
                    convert p2
                  }
                  apply Finset.card_ne_zero.mp
                  intro p4
                  revert p3
                  rw [p4]
                  simp only [Nat.not_odd_zero, imp_self]
                }
                have p3 : d2 b := by {
                  obtain ⟨a, p6⟩ := p5
                  apply h7 b a
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
                  exact p6.2
                }
                revert p2
                have p4 := h2 b p3 p1
                simp only [imp_false, Nat.not_odd_iff_even]
                convert p4
              }
            }
          }
          have odd_of_boundary_faces (SC : SpernerCube) {n1} {hn1 : n1 + 1 = SC.1}:
              Odd (Finset.card {I : Fin (n1 + 1) → (cubeG SC) | complete_boundary_face SC I})
              → Odd (Finset.card {I | complete_simplex SC SC.1 I}) := by
            intro hodd
            have hh := handshake_1 (@is_face SC n1) (@complete_boundary_face SC n1)
              (complete_simplex SC n1) (simplex SC n1) (complete_simplex SC SC.1) (simplex SC SC.1)
              (@complete_child_uniq SC n1 hn1) (fun J hJ hnc => by
                convert @incomplete_childs SC n1 hn1 J hJ hnc using 1
                congr 1
                ext I
                simp only [Finset.mem_filter, Finset.mem_univ, true_and])
              (fun I hI => by
                convert @parent_count SC n1 hn1 I hI using 1
                congr 1
                ext J
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun _ => Iff.rfl) (fun _ h => h.1) (fun _ _ h => h.2.1)
            have hodd' : Odd (Finset.card {a : Fin (n1+1) → (cubeG SC) | complete_boundary_face SC a}) := hodd
            have hh' := hh (by
              convert hodd' using 1
              congr 1
              ext I
              simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            convert hh' using 1
            congr 1
            ext I
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          let child_map (SC : SpernerCube) {n1 : ℕ} (v : Fin n1 → Fin (SC.2.1+1)) : (cubeG SC) := fun i ↦
            match n1 with
            | 0 => Fin.last SC.2.1
            | Nat.succ _ => if i.1 + 1 = SC.1 then Fin.last SC.2.1 else v (Fin.ofNat _ i.1)
          have child_map_last (SC : SpernerCube) {n1 : ℕ} (v : Fin n1 → Fin (SC.2.1 +1))
              : ∀ j, j.1 + 1 = SC.1 → child_map SC v j = SC.2.1 := by {
            intro j hj
            unfold child_map
            cases n1
            try rfl
            simp only [hj, ↓reduceIte, Fin.val_last]
          }
          have child_map_applied (SC : SpernerCube) {n1 : ℕ} [NeZero SC.1] {hn1 : n1 + 1 = SC.1} (v : Fin n1 → Fin (SC.2.1 + 1))
              : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
            intro i
            dsimp only [child_map]
            cases n1
            exact Fin.elim0 i
            rename_i n2
            simp only [Nat.succ_eq_add_one]
            have h5 : i.1 + 1 < SC.1 := by omega
            have h2 : i.1 < SC.1 := by omega
            have h3 := Fin.val_cast_of_lt h2
            rw [Fin.ofNat_eq_cast, h3]
            have h6 : i.1 + 1 ≠ SC.1 := by omega
            simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
          }
          have child_map_inj (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1}: Function.Injective (@child_map SC n1) := by
            intro v1 v2 h1
            funext i
            haveI : NeZero SC.1 := ⟨by omega⟩
            rw [← child_map_applied (hn1 := hn1) SC v1 i, ← child_map_applied (hn1 := hn1) SC v2 i]
            exact congrFun h1 _
          have child_map_surj_on (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1} w
              (h1 : ∀ j, j.1 + 1 = SC.1 → w j = SC.2.1)
              : ∃ v, @child_map SC n1 v = w := by {
            have h0 : NeZero SC.1 := by {
              rw [← hn1]
              exact instNeZeroNatHAdd_1
            }
            let v2 : Fin n1 → Fin (SC.2.1 +1) := fun i ↦ w (Fin.ofNat _ i.1)
            use v2
            apply funext
            intro i
            unfold child_map
            cases n1
            {
              simp only
              have h2 := h1 0
              simp only [Fin.val_zero, zero_add] at h2 hn1
              have h3 : i = 0 := by {
                have h4 := i.2
                simp only [← hn1] at h4
                ext
                simp only [Fin.val_zero]
                exact Nat.lt_one_iff.mp h4
              }
              rw [h3]
              exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
            }
            {
              rename_i n2
              have h2 := h1 i
              by_cases h3 : i.1 +1 = SC.1
              {
                simp only [h3, ↓reduceIte]
                exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
              }
              simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
              unfold v2
              congr
              simp only [Fin.ofNat_eq_cast]
              rw [Fin.val_cast_of_lt]
              exact Fin.cast_val_eq_self i
              have h4 := i.2
              simp only [← hn1] at h3 h4
              omega
            }
          }
          let child_cube (SC : SpernerCube) {n1 : ℕ} {hn1 : n1 + 1 = SC.1}: SpernerCube := ⟨n1, SC.2.1, ⟨fun v ↦ SC.2.2.1 (child_map SC v), by {
              intro v
              have h0 : NeZero SC.1 := by {
                rw [← hn1]
                exact instNeZeroNatHAdd_1
              }
              have h1 := child_map_last SC v
              have h2 := SC.2.2.2 (child_map SC v)
              apply And.intro
              {
                have h3 := (h2.2 (Fin.ofNat _ n1)).2
                have h4 : n1 < SC.1 := by omega
                simp only [Fin.ofNat_eq_cast] at h3
                rw [Fin.val_cast_of_lt h4] at h3
                apply h3
                apply child_map_last
                rw [Fin.val_cast_of_lt h4]
                try exact hn1
              }
              intro i
              have h3 := h2.2 (Fin.ofNat _ i.1)
              rw [child_map_applied (hn1 := hn1)] at h3
              have h4 : (Fin.ofNat SC.1 i.1).1 = i.1 := by {
                apply Fin.val_cast_of_lt
                omega
              }
              rwa [h4] at h3
              try exact hn1
            }⟩⟩
          have induction_start (SC : SpernerCube) (h0 : 0 = SC.1)
              : Odd (Finset.card {I | complete_simplex SC SC.1 I}) := by {
            use 0
            simp only [mul_zero, zero_add]
            rw [←Fintype.existsUnique_iff_card_one]
            let b : (cubeG SC) := fun _ ↦ 0
            let a : Fin (SC.1 + 1) → (cubeG SC) := fun _ ↦ b
            use a
            simp only
            have h1 (x : Fin (SC.1+1)) : x = 0 := by {
              ext
              simp only [Fin.val_zero]
              rw [← Nat.lt_one_iff]
              apply Fin.val_lt_of_le x
              rw [←h0]
            }
            have hf (j : Fin SC.1) : False := by {
              apply Fin.elim0
              rwa [h0]
            }
            apply And.intro
            apply And.intro
            apply And.intro
            {
              intro x1 x2 _
              rw [h1 x1, h1 x2]
            }
            {
              intro i hi j
              exact False.elim (hf j)
            }
            {
              ext1 i
              simp only [← h0]
              simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
              have h3 : ∀ c, SC.2.2.1 (a c) = 0 := by {
                intro c
                have h2 := (SC.2.2.2 (a c)).1
                simp only [← h0] at h2
                omega
              }
              apply Iff.intro
              {
                intro h2
                cases h2
                rename_i c hc
                rw [h3 c] at hc
                exact (Eq.symm hc)
              }
              {
                intro hi0
                use 0
                rw [hi0]
                exact h3 0
              }
            }
            {
              intro a2 h2
              ext1 i
              apply funext
              intro j
              exact False.elim (hf j)
            }
          }
          have strong_cubical_sperner (k: ℕ) : ∀ (SC : SpernerCube), k = SC.1 →
              Odd (Finset.card {I | complete_simplex SC SC.1 I}) := by {
            induction' k with k hind
            {
              intro SC hk
              exact induction_start SC hk
            }
            {
              intro SC1 hk1
              apply @odd_of_boundary_faces SC1 k hk1
              let SC2 := @child_cube SC1 k hk1
              have hnz : NeZero SC1.1 := by {
                rw [← hk1]
                exact instNeZeroNatHAdd_1
              }
              have h2 := hind SC2 rfl
              apply Eq.mpr _ h2
              apply congrArg
              let f1 : (cubeG SC2) → (cubeG SC1) := child_map SC1
              let f2 : (Fin (k+1)→ (cubeG SC2)) → (Fin (k+1)→ (cubeG SC1)) := fun a ↦ fun b ↦ f1 (a b)
              have hf1inj : Function.Injective f1 := by {
                apply child_map_inj SC1
                rw [← hk1]
                try rfl
              }
              symm
              have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.1 I := by {
                unfold complete_boundary_face complete_simplex
                have h_last j k: j.1 + 1 = SC1.1 → f2 I k j = SC1.2.1 := by {
                  apply child_map_last
                }
                have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I) := by {
                  simp only [iff_and_self]
                  intro hs
                  apply @case_B_boundary SC1 k hk1
                  exact hs
                  use (Fin.ofNat _ k)
                  intro i
                  ext
                  apply h_last
                  simp [← hk1]
                }
                rw [← and_assoc, ←h_bf]
                have h3 : SC2.1 = k := rfl
                apply and_congr
                apply and_congr
                {
                  apply Iff.intro
                  {
                    intro h4 i1 i2 h5
                    exact h4 (congrArg f1 h5)
                  }
                  {
                    intro h4 i1 i2 h5
                    apply h4
                    apply hf1inj h5
                  }
                }
                {
                  simp only [h3]
                  apply forall₂_congr
                  intro i hi1
                  apply Iff.intro
                  {
                    intro h4 j
                    have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
                      unfold f2
                      apply child_map_applied
                      rw [← hk1]
                      try rfl
                    }
                    rw [← h6, ← h6, ←h6, ← h6]
                    exact h4 (Fin.ofNat _ j.1)
                  }
                  {
                    intro h4 j
                    by_cases h5 : j.1 + 1 = SC1.1
                    {
                      rw [h_last, h_last, h_last, h_last]
                      simp only [le_refl, le_add_iff_nonneg_right, zero_le, and_self]
                      repeat' exact h5
                    }
                    {
                      have h7 : j.1 < SC2.1 := by {
                        rw [h3]
                        have h6 := j.2
                        simp only [← hk1] at h5 h6
                        omega
                      }
                      have hn02 : NeZero SC2.1 := by {
                        exact NeZero.of_gt hi1
                      }
                      let j2 : Fin SC2.1 := (Fin.ofNat _ j.1)
                      have h8 : j = (Fin.ofNat _ j2.1) := by {
                        unfold j2
                        simp only [Fin.ofNat_eq_cast,]
                        rw [Fin.val_cast_of_lt]
                        exact Eq.symm (Fin.cast_val_eq_self j)
                        exact h7
                      }
                      have h6 k : (f2 I k j) = (I k j2) := by {
                        unfold f2
                        rw [h8]
                        apply child_map_applied
                        exact hk1
                      }
                      rw [h6, h6, h6, h6]
                      exact h4 j2
                    }
                  }
                }
                exact Eq.congr_right rfl
              }
              apply Finset.card_nbij f2
              {
                intro I hI
                have hI' : complete_simplex SC2 SC2.1 I :=
                  (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
                exact Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
              }
              {
                intro I1 h41 I2 h42 h5
                ext1 i
                apply hf1inj
                exact congrFun h5 i
              }
              {
                simp only [Finset.coe_filter, Finset.mem_univ, true_and]
                intro J
                simp only [Set.mem_setOf_eq, Set.mem_image]
                intro h3
                have h4 : ∃ I, f2 I = J := by {
                  suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
                    obtain ⟨I, h5⟩ := Classical.axiomOfChoice h6
                    use I
                    ext1 i
                    exact h5 i
                  }
                  intro i
                  have h5 := @child_map_surj_on SC1 k hk1
                  apply h5
                  exact @complete_boundary_face_last SC1 k hk1 J h3 i
                }
                obtain ⟨I, h4⟩ := h4
                use I
                simp only [h4, and_true]
                exact (hcomp I).mp (h4 ▸ h3)
              }
            }
          }
          have weaker_cubical_sperner (SC : SpernerCube) : ∃ I, complete_simplex SC SC.1 I := by {
            have h1 := strong_cubical_sperner SC.1 SC rfl
            obtain ⟨k1, hk1⟩ := h1
            have h2 : 0 < 2 * k1 + 1 := by omega
            rw [←hk1, Finset.card_pos] at h2
            obtain ⟨I, hI1⟩ := h2
            use I
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
            exact hI1
          }
          let unit_cube {n : ℕ} := {v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1}
          let rl_point {n : ℕ} {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
            match (Finset.min {i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
              | some k => k.1
              | none => n
          have reduced_label_props_1 {n : ℕ} (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
              : @rl_point n f x ≤ n ∧ ∀ k,
              (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
              ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
            let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
            let minval := Finset.min s
            let rlp := match minval with
              | some k => k.1
              | none => n
            by_cases he : s = ∅
            {
              have h1 : @rl_point n f x = n := by {
                show rlp = n
                unfold rlp minval
                rw [he]
                simp only [Finset.min_empty]
              }
              rw [h1]
              simp only [le_refl, true_and]
              intro k
              have h2 : n ≠ k.1 := by omega
              simp only [h2, IsEmpty.forall_iff, true_and]
              intro h3
              have h4 : k ∈ s := by {
                unfold s
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact h3
              }
              rw [he] at h4
              simp only [Finset.notMem_empty] at h4
            }
            have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
            obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
            have h1 : @rl_point n f x = m.1 := by {
              show rlp = m.1
              unfold rlp minval
              rw [hm]
            }
            rw [h1]
            simp only [Fin.is_le', Fin.val_fin_le, true_and]
            intro k1
            apply And.intro
            {
              intro h2
              suffices h3 : k1 ∈ s by {
                unfold s at h3
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
                exact h3
              }
              apply Finset.mem_of_min
              rw [hm]
              simp only [WithTop.coe_eq_coe]
              ext
              exact h2
            }
            {
              intro h2
              have h3 : k1 ∈ s := by {
                unfold s
                simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
              }
              exact Finset.min_le_of_eq h3 hm
            }
          }
          have reduced_label_props_2 {n : ℕ} (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
              : @rl_point n f x ≤ n ∧
              ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
            have h1 := reduced_label_props_1 f x
            apply And.intro h1.1
            intro k
            apply And.intro
            {
              intro h2 h3
              have h4 := (h1.2 k).1 h3
              rw [h2] at h4
              simp only [zero_ne_one, or_false] at h4
              contrapose! h4
              exact (f x).2.1 k
            }
            {
              intro h2
              apply (h1.2 k).2
              exact Or.inr h2
            }
          }
          have reduced_label_props_3 {n : ℕ} (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
              : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
            have h1 := (reduced_label_props_1 f x).2 k
            apply And.intro
            {
              intro h2
              cases h1.1 h2
              (expose_names; exact le_of_lt h)
              rename_i h3
              rw [h3]
              exact (f x).2.2 k
            }
            {
              contrapose!
              intro h2
              apply h1.2
              exact Or.inl h2
            }
          }
          let discrete_map {n : ℕ} (p : ℕ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
            ⟨fun i ↦ ((v i).1 : ℝ) / p, by {
              unfold unit_cube
              simp only [Set.mem_ofPred_eq]
              rw [Pi.le_def, Pi.le_def, ←forall_and]
              intro i
              simp only [Pi.zero_apply, Pi.one_apply]
              apply And.intro
              exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
              apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
              simp only [Nat.cast_le]
              exact Fin.is_le (v i)
            }⟩
          let sperner_cube_of_function {n : ℕ} (f : @unit_cube n → @unit_cube n)
            (p : ℕ) {ppos : 0 < p} : SpernerCube := ⟨n, p, ⟨fun v ↦ @rl_point _ f (discrete_map p v), by {
              intro v
              let x := discrete_map p v
              have h1 := reduced_label_props_2 f x
              apply And.intro h1.1
              intro k
              apply And.intro
              {
                intro h2
                apply (h1.2 k).1
                unfold x discrete_map
                simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
                exact Or.inl h2
              }
              {
                intro h2
                apply (h1.2 k).2
                unfold x discrete_map
                simp only [h2]
                refine (div_eq_one_iff_eq ?_).mpr rfl
                simp only [ne_eq, Nat.cast_eq_zero]
                omega
              }
            }⟩⟩
          have dist_discrete_map {n : ℕ} p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
              (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
              dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
            let x1 := (discrete_map p v1).1
            let x2 := (discrete_map p v2).1
            show dist x1 x2 ≤ 1 / p
            refine (dist_pi_le_iff ?_).mpr ?_
            simp only [one_div, inv_nonneg, Nat.cast_nonneg]
            intro k
            have hx1 : x1 k = (v1 k).1 / p := by {rfl}
            have hx2 : x2 k = (v2 k).1 / p := by {rfl}
            rw [hx1, hx2]
            rw [Real.dist_eq, abs_sub_le_iff]
            have h1k := (h1 k).1
            have h2k := (h1 k).2
            apply And.intro
            repeat {
              rw [sub_le_iff_le_add', ← add_div]
              have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
              rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
            }
          }
          have nearby_points {n : ℕ} (f : @unit_cube n → @unit_cube n) (p0:ℕ):
              ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
              ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
            let p := p0 + 1
            have ppos : 0 < p := by omega
            let SC := @sperner_cube_of_function n f p ppos
            obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
            have h4 j : j ≤ n → ∃ i, SC.2.2.1 (I i) = j := by {
              intro h4
              exact h3.2.symm.subset h4
            }
            obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
            let x0 := discrete_map SC.2.1 (I i0)
            use x0
            intro k
            apply And.intro
            {
              apply (reduced_label_props_3 f x0 k).2
              have h6 : @rl_point _ f x0 = n := by exact hi0
              rw [h6]
              simp only [gt_iff_lt, Fin.is_lt]
            }
            obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
            let xk := discrete_map SC.2.1 (I ik)
            use xk
            apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
            unfold x0 xk
            apply dist_discrete_map p ppos
            have h5 := le_add_one_of_simplex SC I h3.1
            intro k
            exact ⟨h5 i0 ik k, h5 ik i0 k⟩
          }
          have fixed_point_unit_cube {n : ℕ} (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
            obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
            have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ), StrictMono φ ∧
                Filter.Tendsto (x0s ∘ φ) Filter.atTop (nhds xx) := by {
              have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
              let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
              have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
              obtain ⟨a, ⟨ha, ⟨φ,h3⟩⟩⟩ := hc1.isSeqCompact h2
              use ⟨a, ha⟩
              use φ
              exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
            }
            obtain ⟨xxx, ⟨φ, h2⟩⟩ := hc1
            let y0 := x0s ∘ φ
            let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
            have hc2 k : Continuous (g k) := by {
              exact (continuous_apply k).comp continuous_subtype_val
            }
            have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
              show g k xxx ≤ g k (f xxx)
              have h6 := (hc2 k).seqContinuous h2.2
              have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
              apply le_of_tendsto_of_tendsto' h6 h7
              exact fun i ↦ (hx0 (φ i) k).1
            }
            have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
              show g k (f xxx) ≤ g k xxx
              have h5 n := (hx0 (φ n) k).2
              obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
              have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
                apply tendsto_of_tendsto_of_dist h2.2
                have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
                apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
                {
                  intro i
                  apply le_trans (h6 i).1
                  simp only [Nat.cast_add, Nat.cast_one, one_div]
                  apply inv_anti₀ (Nat.cast_add_one_pos i)
                  simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
                }
                exact fun _ ↦ dist_nonneg
              }
              have h7 := (hc2 k).seqContinuous h4
              have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
              apply le_of_tendsto_of_tendsto' h8 h7
              exact fun i ↦ (h6 i).2
            }
            use xxx
            ext k
            apply le_antisymm (h4 k) (h3 k)
          }
          have homeo_unit_ball {V : Type}
              [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
              (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
              (hni : (interior s).Nonempty):
              Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
            have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
            have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
            cases (h1 h2)
            rename_i e he
            have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
            have e2 := Homeomorph.image e s
            rw [h4] at he
            rw [he.2.1] at e2
            exact Nonempty.intro e2
          }
          have homeo_of_finrank_eq {V W : Type}
              [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
              [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
              (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
              Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
            have L := ContinuousLinearEquiv.ofFinrankEq hreq
            let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
            have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
            have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
            have h5 : IsCompact pL := by {
              rw [hpL,Homeomorph.isCompact_preimage]
              exact isCompact_closedBall 0 1
            }
            have h6 : (interior pL).Nonempty := by {
              rw [hpL, ← Homeomorph.preimage_interior]
              refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
              exact Homeomorph.surjective L.toHomeomorph
              use 0
              rw [interior_closedBall]
              {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
              {exact Ne.symm (zero_ne_one' ℝ)}
            }
            have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
              rw [hpL]
              exact L.toHomeomorph.sets hpL
            }
            have h7 := homeo_unit_ball _ h4 h5 h6
            cases h7
            rename_i e2
            apply Nonempty.intro
            exact e2.symm.trans e1
          }
          have unit_cube_homeo_unit_ball {n}
              : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1) := by
            apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
            have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
              ext x; simp [Set.mem_Icc, Pi.le_def]
            rw [h1, interior_pi_set Set.finite_univ]
            exact Set.univ_pi_nonempty_iff.mpr fun _ => by
              rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩
          have homeo_unit_cube_of_convex_compact {V : Type}
              [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
              (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
              : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
            have := hne.coe_sort
            let W := affineSpan ℝ s
            obtain ⟨ps, hps⟩ := hne
            let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
            let g2 := AffineIsometryEquiv.constVSub ℝ pss
            let g1 : W → V := fun x ↦ x.1
            let s2 := g1 ⁻¹' s
            let s3 := g2.symm ⁻¹' s2
            have h32 : Convex ℝ s3 := by {
              exact hcvx.affine_preimage
                ((affineSpan ℝ s).subtype.comp
                (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
            }
            have h34 : (interior s3).Nonempty := by {
              refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
              unfold s3
              rw [←AffineIsometryEquiv.coe_toAffineEquiv]
              rw [← AffineSubspace.comap_span]
              rw [affineSpan_coe_preimage_eq_top]
              try rfl
            }
            let g3 := g1.comp g2.symm
            have h4 : Topology.IsEmbedding g3 := by {
              apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
            }
            have h5 : Set.MapsTo g3 s3 s := by {
              intro w h1
              unfold s3 s2 at h1
              rwa [Set.mem_preimage, Set.mem_preimage] at h1
            }
            have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
              refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
              refine Set.SurjOn.comp_right ?_ ?_
              exact AffineIsometryEquiv.surjective g2.symm
              intro v h1
              refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
              have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
              use ⟨v, h11⟩
              simp only [Set.mem_preimage]
              apply And.intro h1 rfl
            }
            let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
            have h31 : IsCompact s3 := by {
              have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
              simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
              apply isCompact_iff_isCompact_univ.mpr
              apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
            }
            obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
            let k := Module.finrank ℝ W.direction
            obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
            have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
            obtain ⟨e4⟩ := homeo_of_finrank_eq h2
            let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
            use k
            exact Nonempty.intro e5
          }
          intro f hf hmap
          let k := Module.finrank ℝ (Profile d)
          have hdim : Module.finrank ℝ (Profile d) = Module.finrank ℝ (Fin k → ℝ) := by
            rw [Module.finrank_fin_fun]
          let L : Profile d ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim
          let Y : Set (Fin k → ℝ) := L '' X
          have hYcvx : Convex ℝ Y := hXconvex.linear_image L.toLinearMap
          have hYcpt : IsCompact Y := hXcompact.image L.continuous
          have hYne : Y.Nonempty := hXnonempty.image L
          obtain ⟨q, ⟨e⟩⟩ := homeo_unit_cube_of_convex_compact Y hYcvx hYcpt hYne
          let e' : X ≃ₜ Set.Icc (0 : Fin q → ℝ) 1 := (L.toHomeomorph.image X).trans e
          let fX : C(X, X) := ⟨fun x => ⟨f x, hmap x.2⟩,
            (hf.comp continuous_subtype_val).subtype_mk _⟩
          let g : C(@unit_cube q, @unit_cube q) :=
            ⟨fun y => e' (fX (e'.symm y)),
              e'.continuous.comp (fX.continuous.comp e'.symm.continuous)⟩
          obtain ⟨y, hy⟩ := fixed_point_unit_cube g
          have h1 := congrArg e'.symm hy
          change e'.symm (e' (fX (e'.symm y))) = e'.symm y at h1
          rw [e'.symm_apply_apply] at h1
          exact ⟨(e'.symm y).1, (e'.symm y).2, congrArg Subtype.val h1⟩
        intro F hF hgraph
        have hXclosed : IsClosed X := hXcompact.isClosed
        have hFclosed : ∀ x ∈ X, IsClosed (F x) := by
          intro x hx
          refine isClosed_of_closure_subset fun y hy => ?_
          obtain ⟨ys, hys, hyl⟩ := mem_closure_iff_seq_limit.1 hy
          exact hgraph (fun _ => x) ys x y (fun _ => hx) hx hys tendsto_const_nhds hyl
        have hFusc : ∀ x ∈ X, ∀ δ > 0, ∃ η > 0, ∀ x' ∈ X, dist x' x < η →
            F x' ⊆ Metric.thickening δ (F x) := by
          intro x hx δ hδ
          by_contra hcon
          push Not at hcon
          have hc : ∀ n : ℕ, ∃ x' ∈ X, dist x' x < 1 / ((n : ℝ) + 1) ∧
              ∃ y ∈ F x', y ∉ Metric.thickening δ (F x) := by
            intro n
            obtain ⟨x', hx', hd, hns⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
            obtain ⟨y, hy, hyn⟩ := Set.not_subset.1 hns
            exact ⟨x', hx', hd, y, hy, hyn⟩
          choose xs hxs hxd ys hys hyn using hc
          obtain ⟨y, hyX, φ, hφ, hyl⟩ := hXcompact.tendsto_subseq
            (fun n => (hF _ (hxs n)).2.2 (hys n))
          have hxl : Filter.Tendsto (xs ∘ φ) Filter.atTop (nhds x) := by
            rw [tendsto_iff_dist_tendsto_zero]
            refine squeeze_zero (fun n => dist_nonneg) (fun n => (hxd (φ n)).le) ?_
            exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
          have hyF : y ∈ F x := hgraph (xs ∘ φ) (ys ∘ φ) x y (fun n => hxs _) hx
            (fun n => hys _) hxl hyl
          obtain ⟨n, hn⟩ := (hyl.eventually (Metric.ball_mem_nhds y hδ)).exists
          exact hyn (φ n) (Metric.mem_thickening_iff.2 ⟨y, hyF, hn⟩)
        have happrox : ∀ ε > 0, ∃ x ∈ X, ∃ ρ : PartitionOfUnity X (Profile d) X,
            ∃ q : X → Profile d, (∀ i, ρ i x ≠ 0 → dist x i < ε ∧ q i ∈ F i) ∧
            x = ∑ᶠ i, ρ i x • q i := by
          intro ε hε
          obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hXclosed
            (fun i : X => Metric.ball (i : Profile d) ε) (fun i => Metric.isOpen_ball)
            (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
          have hq : ∀ i : X, ∃ y, y ∈ F i := fun i => (hF i i.2).1
          choose q hq using hq
          obtain ⟨x, hx, hfx⟩ := hBrouwer (fun x => ∑ᶠ i, ρ i x • q i)
            (ρ.continuous_finsum_smul (g := fun i _ => q i) (fun i x _ => continuousAt_const))
            (fun x hx => ρ.finsum_smul_mem_convex (g := fun i _ => q i) hx
              (fun i _ => (hF i i.2).2.2 (hq i)) hXconvex)
          refine ⟨x, hx, ρ, q, fun i hi => ⟨?_, hq i⟩, hfx.symm⟩
          have := hρ i (subset_tsupport _ (Function.mem_support.2 hi))
          exact Metric.mem_ball.1 this
        choose xs hxs ρ q hρq hxeq using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) (by positivity)
        obtain ⟨x, hx, φ, hφ, hxl⟩ := hXcompact.tendsto_subseq hxs
        refine ⟨x, hx, ?_⟩
        rw [← (hFclosed x hx).closure_eq, Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨η, hη, hηF⟩ := hFusc x hx (δ / 2) (by positivity)
        have hev1 : ∀ᶠ n in Filter.atTop, dist (xs (φ n)) x < min (η / 2) (δ / 2) :=
          (Metric.tendsto_nhds.1 hxl) _ (by positivity)
        have hev2 : ∀ᶠ n in Filter.atTop, 1 / ((φ n : ℝ) + 1) < η / 2 :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
            (gt_mem_nhds (by positivity))
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        have hmem : xs (φ n) ∈ Metric.thickening (δ / 2) (F x) := by
          rw [hxeq (φ n)]
          refine (ρ (φ n)).finsum_smul_mem_convex (g := fun i _ => q (φ n) i) (hxs (φ n)) ?_
            ((hF x hx).2.1.thickening _)
          intro i hi
          obtain ⟨hd, hqi⟩ := hρq (φ n) i hi
          refine hηF i i.2 ?_ hqi
          calc dist (i : Profile d) x ≤ dist (i : Profile d) (xs (φ n)) + dist (xs (φ n)) x :=
                dist_triangle _ _ _
            _ < η / 2 + η / 2 := by
                rw [dist_comm] at hd
                exact add_lt_add (hd.trans hn2) (hn1.trans_le (min_le_left _ _))
            _ = η := by ring
        obtain ⟨b, hb, hdb⟩ := Metric.mem_thickening_iff.1 hmem
        refine ⟨b, hb, ?_⟩
        calc dist x b ≤ dist x (xs (φ n)) + dist (xs (φ n)) b := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := by
              rw [dist_comm] at hn1
              exact add_lt_add (hn1.trans_le (min_le_right _ _)) hdb
          _ = δ := by ring
      have hfixed : ∃ x ∈ X, x ∈ B x :=
        hKakutani B (fun x hx => ⟨hBnonempty x hx, hBconvex x hx, hBsubset x hx⟩) hBgraph
      obtain ⟨x, hx, hxb⟩ := hfixed
      exact ⟨x, hBfixed_equilibrium x hx hxb⟩
