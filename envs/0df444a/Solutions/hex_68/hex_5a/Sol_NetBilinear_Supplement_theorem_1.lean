-- Prove2me | solution 1 for NetBilinear.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:14:30.895483+00:00
-- url     : https://prove2.me/submissions/4b327a76-fd2d-42af-bd06-baed1b9549c8

import Mathlib
import Definitions.hex_f3.hex_05.Def_NetBilinear_Supplement_BilinearSet
import Definitions.hex_aa.hex_91.Def_NetBilinear_Supplement_ECRInequality

open NetBilinear
open NetBilinear.Supplement

/-- **Theorem 1: the linear constraints of `Ξ` and `Δ_m` together with all class-`l±` EC&R
inequalities for all `l ∈ K` describe `conv(S)`.**
Khademnia & Davarnia, *Convexification of Bilinear Terms over Network Polytopes*,
arXiv:2302.14151v2, Theorem 1, p.3 (attributed there to Theorem 2.7 of [11]): "A convex hull
description of S can be obtained by the linear constraints in Ξ and ∆m together will all
class-l± EC&R inequalities for all l ∈ K."

For finite `N`, `M`, `K` and rows `T`, and any data `E, f, u, (A^k)_k` of the set `S` (p.2),
the convex hull of `S` equals the set of points `(x, y, z)` with `x ∈ Ξ`, `y ∈ Δ_m` that satisfy
every class-`l±` EC&R inequality (`ECRInequality.Holds`), for every `l ∈ K` and both signs.

**Formalization Note.** "A convex hull description … can be obtained by" is read as equality
of `conv(S)` with the set these inequalities define. Every EC&R inequality is valid on `S`, so
`⊆` is the routine half; `⊇` is the content of the theorem. -/
theorem solution {N M K R : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    [Fintype K] [Fintype R] (S : BilinearSet N M K R) :
    convexHull ℝ S.carrier = {p | S.InXiDelta p ∧ ∀ e : ECRInequality S, e.Holds p} := by
      classical
      have farkas : ∀ (n : ℕ) (C : Type) [Fintype C] (A : C → Fin n → ℝ) (b : C → ℝ),
          (∀ l : C → ℝ, (∀ c, 0 ≤ l c) → (∀ τ, ∑ c, l c * A c τ = 0) → 0 ≤ ∑ c, l c * b c) →
          ∃ w : Fin n → ℝ, ∀ c, 0 ≤ ∑ τ, A c τ * w τ + b c := by
        classical
        intro n
        induction n with
        | zero =>
          intro C _ A b h
          refine ⟨fun _ => 0, fun c => ?_⟩
          have h1 := h (Pi.single c 1)
            (fun d => by
              by_cases hd : d = c
              · subst hd; simp
              · simp [hd])
            (fun τ => τ.elim0)
          simpa [Pi.single_apply] using h1
        | succ n ih =>
          intro C _ A b h
          obtain ⟨M, hM0, hMl, hMr⟩ : ∃ M : ({c // A c 0 = 0} ⊕ ({c // 0 < A c 0} × {c // A c 0 < 0})) → C → ℝ,
              (∀ x c, 0 ≤ M x c) ∧
              (∀ z (r : C → ℝ), ∑ c, M (Sum.inl z) c * r c = r z.1) ∧
              (∀ pq (r : C → ℝ), ∑ c, M (Sum.inr pq) c * r c
                  = -A pq.2.1 0 * r pq.1.1 + A pq.1.1 0 * r pq.2.1) := by
            refine ⟨Sum.elim (fun z c => if z.1 = c then 1 else 0)
              (fun pq c => (if pq.1.1 = c then -A pq.2.1 0 else 0)
                + (if pq.2.1 = c then A pq.1.1 0 else 0)), ?_, ?_, ?_⟩
            · rintro (z | ⟨p, q⟩) c
              · simp only [Sum.elim_inl]; split_ifs <;> norm_num
              · simp only [Sum.elim_inr]
                have h1 := p.2
                have h2 := q.2
                split_ifs <;> linarith
            · intro z r
              simp [ite_mul, Finset.sum_ite_eq]
            · rintro ⟨p, q⟩ r
              simp [add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq]
          have hM00 : ∀ x, ∑ c, M x c * A c 0 = 0 := by
            rintro (z | ⟨p, q⟩)
            · rw [hMl z (fun c => A c 0)]; exact z.2
            · rw [hMr (p, q) (fun c => A c 0)]; ring
          obtain ⟨w', hw'⟩ := ih _ (fun x τ => ∑ c, M x c * A c τ.succ) (fun x => ∑ c, M x c * b c)
            (by
              intro l' hl'0 hl'
              have key : ∀ v : C → ℝ, ∑ c, (∑ x, l' x * M x c) * v c
                  = ∑ x, l' x * ∑ c, M x c * v c := by
                intro v
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun c _ => by ring))
              have := h (fun c => ∑ x, l' x * M x c)
                (fun c => Finset.sum_nonneg (fun x _ => mul_nonneg (hl'0 x) (hM0 x c)))
                (by
                  intro τ
                  refine Fin.cases ?_ (fun τ => ?_) τ
                  · rw [key]; simp [hM00]
                  · rw [key]; exact hl' τ)
              rw [key] at this
              exact this)
          set r : C → ℝ := fun c => ∑ τ, A c τ.succ * w' τ + b c with hr
          have hw'r : ∀ x, 0 ≤ ∑ c, M x c * r c := by
            intro x
            have := hw' x
            have e : ∑ c, M x c * r c
                = ∑ τ, (∑ c, M x c * A c τ.succ) * w' τ + ∑ c, M x c * b c := by
              simp only [hr, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun c _ => by ring))
            rw [e]; exact this
          have hZ : ∀ c, A c 0 = 0 → 0 ≤ r c := by
            intro c hc
            have := hw'r (Sum.inl ⟨c, hc⟩)
            rwa [hMl] at this
          have hPQ : ∀ p q, 0 < A p 0 → A q 0 < 0 → -r p / A p 0 ≤ -r q / A q 0 := by
            intro p q hp hq
            have := hw'r (Sum.inr (⟨p, hp⟩, ⟨q, hq⟩))
            rw [hMr] at this
            simp only at this
            have e : -r q / A q 0 = r q / (-A q 0) := by rw [div_neg, neg_div]
            rw [e, div_le_div_iff₀ hp (neg_pos.mpr hq)]
            linarith
          obtain ⟨w0, hw0P, hw0Q⟩ : ∃ w0 : ℝ, (∀ p, 0 < A p 0 → -r p / A p 0 ≤ w0) ∧
              (∀ q, A q 0 < 0 → w0 ≤ -r q / A q 0) := by
            rcases isEmpty_or_nonempty {c // 0 < A c 0} with hP | hP
            · rcases isEmpty_or_nonempty {c // A c 0 < 0} with hQ | hQ
              · exact ⟨0, fun p hp => (hP.false ⟨p, hp⟩).elim, fun q hq => (hQ.false ⟨q, hq⟩).elim⟩
              · obtain ⟨q0, hq0⟩ := Finite.exists_min (fun q : {c // A c 0 < 0} => -r q.1 / A q.1 0)
                exact ⟨-r q0.1 / A q0.1 0, fun p hp => (hP.false ⟨p, hp⟩).elim,
                  fun q hq => hq0 ⟨q, hq⟩⟩
            · obtain ⟨p0, hp0⟩ := Finite.exists_max (fun p : {c // 0 < A c 0} => -r p.1 / A p.1 0)
              exact ⟨-r p0.1 / A p0.1 0, fun p hp => hp0 ⟨p, hp⟩,
                fun q hq => hPQ p0.1 q p0.2 hq⟩
          refine ⟨Fin.cons w0 w', fun c => ?_⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have e : A c 0 * w0 + ∑ τ : Fin n, A c τ.succ * w' τ + b c = A c 0 * w0 + r c := by
            rw [hr]; ring
          rw [e]
          rcases lt_trichotomy (A c 0) 0 with hc | hc | hc
          · have h1 := hw0Q c hc
            have h2 : A c 0 * (-r c / A c 0) ≤ A c 0 * w0 := mul_le_mul_of_nonpos_left h1 hc.le
            have hne : A c 0 ≠ 0 := hc.ne
            have h3 : A c 0 * (-r c / A c 0) = -r c := by rw [mul_comm]; exact div_mul_cancel₀ (-r c) hne
            linarith
          · rw [hc]; simpa using hZ c hc
          · have h1 := hw0P c hc
            have h2 : A c 0 * (-r c / A c 0) ≤ A c 0 * w0 := mul_le_mul_of_nonneg_left h1 hc.le
            have hne : A c 0 ≠ 0 := hc.ne'
            have h3 : A c 0 * (-r c / A c 0) = -r c := by rw [mul_comm]; exact div_mul_cancel₀ (-r c) hne
            linarith
      have step1 : ∀ p : (N → ℝ) × (M → ℝ) × (K → ℝ), S.InXiDelta p → ∀ w : M → N → ℝ,
          (∀ k, w (S.pos k).2 (S.pos k).1 = p.2.2 k) →
          (∀ j t, S.f t * p.2.1 j ≤ ∑ i, S.E t i * w j i) →
          (∀ j i, 0 ≤ w j i ∧ w j i ≤ S.u i * p.2.1 j) →
          (∀ t, S.f t * (1 - ∑ j, p.2.1 j) ≤ ∑ i, S.E t i * (p.1 i - ∑ j, w j i)) →
          (∀ i, 0 ≤ p.1 i - ∑ j, w j i ∧ p.1 i - ∑ j, w j i ≤ S.u i * (1 - ∑ j, p.2.1 j)) →
          p ∈ convexHull ℝ S.carrier := by
        intro p hp w hw hE hwb hE0 hb0
        obtain ⟨hpf, hpu, hy0, hys⟩ := hp
        let wt : Option M → ℝ := fun o => o.elim (1 - ∑ j, p.2.1 j) p.2.1
        let q : Option M → (N → ℝ) × (M → ℝ) × (K → ℝ) := fun o => o.elim
          (fun i => (p.1 i - ∑ j, w j i) / (1 - ∑ j, p.2.1 j), 0, 0)
          (fun j => (fun i => w j i / p.2.1 j, Pi.single j 1,
            fun k => if (S.pos k).2 = j then w j (S.pos k).1 / p.2.1 j else 0))
        have hwz : ∀ j i, p.2.1 j * (w j i / p.2.1 j) = w j i := by
          intro j i
          by_cases h : p.2.1 j = 0
          · have := hwb j i
            rw [h, mul_zero] at this
            have : w j i = 0 := le_antisymm this.2 this.1
            simp [h, this]
          · field_simp
        have hxz : ∀ i, (1 - ∑ j, p.2.1 j) * ((p.1 i - ∑ j, w j i) / (1 - ∑ j, p.2.1 j))
            = p.1 i - ∑ j, w j i := by
          intro i
          by_cases h : (1 - ∑ j, p.2.1 j) = 0
          · have := hb0 i
            rw [h, mul_zero] at this
            have : p.1 i - ∑ j, w j i = 0 := le_antisymm this.2 this.1
            rw [this]; simp
          · field_simp
        have hsum : ∑ o, wt o = 1 := by simp [wt, Fintype.sum_option]
        have hsub : ∀ o ∈ (Finset.univ : Finset (Option M)),
            o ∉ Finset.univ.filter (fun o => 0 < wt o) → wt o = 0 := by
          intro o _ ho
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ho
          refine le_antisymm ho ?_
          cases o with
          | none => simp only [wt, Option.elim]; linarith
          | some j => exact hy0 j
        have hmem := Finset.centerMass_mem_convexHull (s := S.carrier)
          (Finset.univ.filter (fun o => 0 < wt o)) (w := wt) (z := q)
          (by
            intro o _
            cases o with
            | none => simp only [wt, Option.elim]; linarith
            | some j => exact hy0 j)
          (by rw [Finset.sum_subset (Finset.filter_subset _ _) hsub, hsum]; norm_num)
          (by
            intro o ho
            have hpos : 0 < wt o := (Finset.mem_filter.1 ho).2
            simp only [BilinearSet.carrier, BilinearSet.InXiDelta, Set.mem_ofPred_eq]
            cases o with
            | none =>
              simp only [wt, q, Option.elim] at hpos ⊢
              refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
              · intro t
                rw [show ∑ i, S.E t i * ((p.1 i - ∑ j, w j i) / (1 - ∑ j, p.2.1 j)) =
                    (∑ i, S.E t i * (p.1 i - ∑ j, w j i)) / (1 - ∑ j, p.2.1 j) by
                  rw [Finset.sum_div]; simp only [mul_div_assoc]]
                rw [le_div_iff₀ hpos]; exact hE0 t
              · intro i
                exact ⟨div_nonneg (hb0 i).1 hpos.le, (div_le_iff₀ hpos).2 (hb0 i).2⟩
              · intro j; simp
              · simp
              · intro k; simp
            | some j =>
              simp only [wt, q, Option.elim] at hpos ⊢
              refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
              · intro t
                rw [show ∑ i, S.E t i * (w j i / p.2.1 j) =
                    (∑ i, S.E t i * w j i) / p.2.1 j by
                  rw [Finset.sum_div]; simp only [mul_div_assoc]]
                rw [le_div_iff₀ hpos]; exact hE j t
              · intro i
                exact ⟨div_nonneg (hwb j i).1 hpos.le, (div_le_iff₀ hpos).2 (hwb j i).2⟩
              · intro j'
                by_cases h : j' = j
                · subst h; simp
                · simp [Pi.single_eq_of_ne h]
              · simp
              · intro k
                by_cases h : (S.pos k).2 = j
                · simp [h]
                · simp [h])
        rw [Finset.centerMass_subset _ (Finset.filter_subset _ _) hsub,
          Finset.centerMass_eq_of_sum_1 _ _ hsum] at hmem
        convert hmem using 1
        rw [Fintype.sum_option]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i
          simp [wt, q, Prod.fst_sum, Finset.sum_apply, hwz, hxz]
        · funext i
          simp [wt, q, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext k
          simp [wt, q, Prod.snd_sum, Finset.sum_apply, mul_ite, hwz, hw]
      -- columns
      let sg : Bool → ℝ := fun s => if s then 1 else -1
      let wt : Bool → ℝ → ℝ := fun s c => if s then max (-c) 0 else max c 0
      let sb : Sign → Bool := fun σ => match σ with | .pos => true | .neg => false
      have hsg : ∀ s, sg s * sg s = 1 := by intro s; cases s <;> simp [sg]
      have hsb : ∀ σ, sg (sb σ) = σ.toReal := by intro σ; cases σ <;> simp [sg, sb, Sign.toReal]
      obtain ⟨valid, hv0, hv1⟩ : ∃ valid : M → N → Option K → Prop,
          (∀ j i, valid j i none) ∧ (∀ j i k, valid j i (some k) ↔ S.pos k = (i, j)) :=
        ⟨fun j i o => ∀ k, o = some k → S.pos k = (i, j), by simp, by simp⟩
      obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ : ∃ A : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N →
          M × N → ℝ,
          (∀ j i o s τ, A (.inl (j, i, o, s)) τ = if valid j i o ∧ τ = (j, i) then sg s else 0) ∧
          (∀ j t τ, A (.inr (.inl (j, t))) τ = if τ.1 = j then S.E t τ.2 else 0) ∧
          (∀ t τ, A (.inr (.inr (.inl t))) τ = - S.E t τ.2) ∧
          (∀ i τ, A (.inr (.inr (.inr (.inl i)))) τ = if τ.2 = i then -1 else 0) ∧
          (∀ i τ, A (.inr (.inr (.inr (.inr i)))) τ = if τ.2 = i then 1 else 0) :=
        ⟨fun c τ => match c with
          | .inl (j, i, o, s) => if valid j i o ∧ τ = (j, i) then sg s else 0
          | .inr (.inl (j, t)) => if τ.1 = j then S.E t τ.2 else 0
          | .inr (.inr (.inl t)) => - S.E t τ.2
          | .inr (.inr (.inr (.inl i))) => if τ.2 = i then -1 else 0
          | .inr (.inr (.inr (.inr i))) => if τ.2 = i then 1 else 0,
          fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      obtain ⟨b, hb1, hb1', hb1'', hb2, hb3, hb4, hb5⟩ : ∃ b : (N → ℝ) × (M → ℝ) × (K → ℝ) →
          (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ p j i k s, b p (.inl (j, i, some k, s)) =
            if S.pos k = (i, j) then - sg s * p.2.2 k else 0) ∧
          (∀ p j i, b p (.inl (j, i, none, true)) = 0) ∧
          (∀ p j i, b p (.inl (j, i, none, false)) = S.u i * p.2.1 j) ∧
          (∀ p j t, b p (.inr (.inl (j, t))) = - S.f t * p.2.1 j) ∧
          (∀ p t, b p (.inr (.inr (.inl t))) =
            ∑ i, S.E t i * p.1 i - S.f t * (1 - ∑ j, p.2.1 j)) ∧
          (∀ p i, b p (.inr (.inr (.inr (.inl i)))) = p.1 i) ∧
          (∀ p i, b p (.inr (.inr (.inr (.inr i)))) = S.u i * (1 - ∑ j, p.2.1 j) - p.1 i) :=
        ⟨fun p c => match c with
          | .inl (j, i, some k, s) => if S.pos k = (i, j) then - sg s * p.2.2 k else 0
          | .inl (_, _, none, true) => 0
          | .inl (j, i, none, false) => S.u i * p.2.1 j
          | .inr (.inl (j, t)) => - S.f t * p.2.1 j
          | .inr (.inr (.inl t)) => ∑ i, S.E t i * p.1 i - S.f t * (1 - ∑ j, p.2.1 j)
          | .inr (.inr (.inr (.inl i))) => p.1 i
          | .inr (.inr (.inr (.inr i))) => S.u i * (1 - ∑ j, p.2.1 j) - p.1 i,
          fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      -- weight vector of an EC&R inequality
      obtain ⟨μE, hμ1, hμ2, hμ3, hμ4, hμ5⟩ : ∃ μE : ECRInequality S →
          (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ e j i o s, μE e (.inl (j, i, o, s)) =
            (if o = some e.l ∧ (j, i) = ((S.pos e.l).2, (S.pos e.l).1) ∧ s = sb e.σ then 1 else 0)
            + (if e.relax j i = o then wt s (aggCoef S.E (S.pos e.l).1 (S.pos e.l).2 e.σ e.I e.Ibar
                e.J e.Jbar e.γ e.θ e.lam e.μ j i) else 0)) ∧
          (∀ e j t, μE e (.inr (.inl (j, t))) = if t ∈ e.I j then e.γ j t else 0) ∧
          (∀ e t, μE e (.inr (.inr (.inl t))) = if t ∈ e.Ibar then e.θ t else 0) ∧
          (∀ e i, μE e (.inr (.inr (.inr (.inl i)))) = if i ∈ e.J then e.lam i else 0) ∧
          (∀ e i, μE e (.inr (.inr (.inr (.inr i)))) = if i ∈ e.Jbar then e.μ i else 0) :=
        ⟨fun e c => match c with
          | .inl (j, i, o, s) =>
            (if o = some e.l ∧ (j, i) = ((S.pos e.l).2, (S.pos e.l).1) ∧ s = sb e.σ then 1 else 0)
            + (if e.relax j i = o then wt s (aggCoef S.E (S.pos e.l).1 (S.pos e.l).2 e.σ e.I e.Ibar
                e.J e.Jbar e.γ e.θ e.lam e.μ j i) else 0)
          | .inr (.inl (j, t)) => if t ∈ e.I j then e.γ j t else 0
          | .inr (.inr (.inl t)) => if t ∈ e.Ibar then e.θ t else 0
          | .inr (.inr (.inr (.inl i))) => if i ∈ e.J then e.lam i else 0
          | .inr (.inr (.inr (.inr i))) => if i ∈ e.Jbar then e.μ i else 0,
          fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      have farkas' : ∀ (A : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → M × N → ℝ)
          (b : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ),
          (¬ ∃ w : M × N → ℝ, ∀ c, 0 ≤ ∑ τ, A c τ * w τ + b c) →
          ∃ l : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ, (∀ c, 0 ≤ l c) ∧
            (∀ τ, ∑ c, l c * A c τ = 0) ∧ ∑ c, l c * b c < 0 := by
        intro A b hno
        by_contra hcon
        push Not at hcon
        apply hno
        obtain ⟨eC⟩ : Nonempty (((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) ≃
            Fin (Fintype.card ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N))) :=
          ⟨Fintype.equivFin _⟩
        obtain ⟨eT⟩ : Nonempty ((M × N) ≃ Fin (Fintype.card (M × N))) := ⟨Fintype.equivFin _⟩
        obtain ⟨w', hw'⟩ := farkas (Fintype.card (M × N))
          (Fin (Fintype.card ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)))
          (fun c' τ' => A (eC.symm c') (eT.symm τ')) (fun c' => b (eC.symm c')) (by
            intro l' hl'0 hl'A
            have key := hcon (fun c => l' (eC c)) (fun c => hl'0 _) (by
              intro τ
              have h := hl'A (eT τ)
              rw [← Equiv.sum_comp eC.symm]
              simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h ⊢
              exact h)
            rw [← Equiv.sum_comp eC.symm] at key
            simp only [Equiv.apply_symm_apply] at key
            exact key)
        refine ⟨fun τ => w' (eT τ), fun c => ?_⟩
        have h := hw' (eC c)
        simp only [Equiv.symm_apply_apply] at h
        rw [← Equiv.sum_comp eT.symm]
        simp only [Equiv.apply_symm_apply]
        exact h
      have identA : ∀ (e : ECRInequality S) p, e.aggValue p + e.relaxValue p =
          ∑ c, μE e c * (∑ τ, A c τ * (p.2.1 τ.1 * p.1 τ.2) + b p c) := by
        intro e p
        have _ : Nonempty M := ⟨(S.pos e.l).2⟩
        have _ : Nonempty N := ⟨(S.pos e.l).1⟩
        have _ : Nonempty K := ⟨e.l⟩
        have _ : Nonempty (M × N) := ⟨((S.pos e.l).2, (S.pos e.l).1)⟩
        have hGn : ∀ j i s, ∑ τ, A (.inl (j, i, none, s)) τ * (p.2.1 τ.1 * p.1 τ.2)
            + b p (.inl (j, i, none, s)) =
              if s then p.2.1 j * p.1 i else S.u i * p.2.1 j - p.2.1 j * p.1 i := by
          intro j i s
          cases s
          · simp [hA1, hv0, hb1'', sg]; ring
          · simp [hA1, hv0, hb1', sg]
        have hGs : ∀ j i k s, ∑ τ, A (.inl (j, i, some k, s)) τ * (p.2.1 τ.1 * p.1 τ.2)
            + b p (.inl (j, i, some k, s)) =
              if S.pos k = (i, j) then sg s * (p.2.1 j * p.1 i - p.2.2 k) else 0 := by
          intro j i k s
          by_cases h : S.pos k = (i, j)
          · simp [hA1, hv1, hb1, h]; ring
          · simp [hA1, hv1, hb1, h]
        have hU : ∑ c : M × N × Option K × Bool, μE e (.inl c) *
            (∑ τ, A (.inl c) τ * (p.2.1 τ.1 * p.1 τ.2) + b p (.inl c)) =
            e.σ.toReal * (p.2.1 (S.pos e.l).2 * p.1 (S.pos e.l).1 - p.2.2 e.l)
              + e.relaxValue p := by
          have hsplit : ∀ c : M × N × Option K × Bool, μE e (.inl c) =
              (if c = ((S.pos e.l).2, (S.pos e.l).1, some e.l, sb e.σ) then 1 else 0)
              + (if e.relax c.1 c.2.1 = c.2.2.1 then wt c.2.2.2 (aggCoef S.E (S.pos e.l).1
                  (S.pos e.l).2 e.σ e.I e.Ibar e.J e.Jbar e.γ e.θ e.lam e.μ c.1 c.2.1) else 0) := by
            rintro ⟨j, i, o, s⟩
            rw [hμ1]
            congr 1
            exact if_congr (by simp only [Prod.mk.injEq]; exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h2, h3, h1, h4⟩, fun ⟨h2, h3, h1, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩) rfl rfl
          simp_rw [hsplit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          congr 1
          · rw [hGs]; simp [hsb]
          · unfold ECRInequality.relaxValue
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fintype.sum_prod_type, Fintype.sum_option]
            rcases h : e.relax j i with _ | k
            · simp [h, hGn]

              generalize aggCoef S.E _ _ _ _ _ _ _ _ _ _ _ j i = c
              rcases lt_trichotomy c 0 with hc | rfl | hc
              · have h1 : ¬ 0 < c := by linarith
                simp only [wt, h1, hc, if_true, if_false, Bool.false_eq_true, max_eq_left (by linarith : (0:ℝ) ≤ -c),
                  max_eq_right hc.le]
                ring
              · simp [wt]
              · have h1 : ¬ c < 0 := by linarith
                simp only [wt, h1, hc, if_true, if_false, Bool.false_eq_true, max_eq_right (by linarith : -c ≤ 0),
                  max_eq_left hc.le]
                ring
            · simp [h, hGs, e.relax_valid j i k h]

              generalize aggCoef S.E _ _ _ _ _ _ _ _ _ _ _ j i = c
              rcases lt_trichotomy c 0 with hc | rfl | hc
              · have h1 : ¬ 0 < c := by linarith
                simp only [wt, sg, h1, hc, if_true, if_false, Bool.false_eq_true, max_eq_left (by linarith : (0:ℝ) ≤ -c),
                  max_eq_right hc.le]
                ring
              · simp [wt, sg]
              · have h1 : ¬ c < 0 := by linarith
                simp only [wt, sg, h1, hc, if_true, if_false, Bool.false_eq_true, max_eq_right (by linarith : -c ≤ 0),
                  max_eq_left hc.le]
                ring
        have hI : ∑ x : M × R, μE e (.inr (.inl x)) *
            (∑ τ, A (.inr (.inl x)) τ * (p.2.1 τ.1 * p.1 τ.2) + b p (.inr (.inl x))) =
            ∑ j, ∑ t ∈ e.I j, e.γ j t * p.2.1 j * ((∑ i, S.E t i * p.1 i) - S.f t) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hμ2, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have : ∑ τ : M × N, (if τ.1 = j then S.E t τ.2 else 0) * (p.2.1 τ.1 * p.1 τ.2) =
              p.2.1 j * ∑ i, S.E t i * p.1 i := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            simp only [ite_mul, zero_mul]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
            exact Finset.sum_congr rfl fun _ _ => by ring
          simp only [hA2, hb2, this]
          ring
        have hIb : ∑ t : R, μE e (.inr (.inr (.inl t))) *
            (∑ τ, A (.inr (.inr (.inl t))) τ * (p.2.1 τ.1 * p.1 τ.2) + b p (.inr (.inr (.inl t)))) =
            ∑ t ∈ e.Ibar, e.θ t * (1 - ∑ j, p.2.1 j) * ((∑ i, S.E t i * p.1 i) - S.f t) := by
          simp only [hμ3, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have : ∑ τ : M × N, -S.E t τ.2 * (p.2.1 τ.1 * p.1 τ.2) =
              -((∑ j, p.2.1 j) * ∑ i, S.E t i * p.1 i) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp only [hA3, hb3, this]
          ring
        have hJ : ∑ i : N, μE e (.inr (.inr (.inr (.inl i)))) *
            (∑ τ, A (.inr (.inr (.inr (.inl i)))) τ * (p.2.1 τ.1 * p.1 τ.2)
              + b p (.inr (.inr (.inr (.inl i))))) =
            ∑ i ∈ e.J, e.lam i * (1 - ∑ j, p.2.1 j) * p.1 i := by
          simp only [hμ4, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hA4, hb4, Fintype.sum_prod_type]
          rw [← Finset.sum_mul]
          ring
        have hJb : ∑ i : N, μE e (.inr (.inr (.inr (.inr i)))) *
            (∑ τ, A (.inr (.inr (.inr (.inr i)))) τ * (p.2.1 τ.1 * p.1 τ.2)
              + b p (.inr (.inr (.inr (.inr i))))) =
            ∑ i ∈ e.Jbar, e.μ i * (1 - ∑ j, p.2.1 j) * (S.u i - p.1 i) := by
          simp only [hμ5, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [hA5, hb5, Fintype.sum_prod_type]
          rw [← Finset.sum_mul]
          ring
        simp only [Fintype.sum_sum_type, hU, hI, hIb, hJ, hJb, ECRInequality.aggValue]
        ring
      -- identity B
      have identB : ∀ (e : ECRInequality S) τ, ∑ c, μE e c * A c τ = 0 := by
        intro e τ
        have _ : Nonempty M := ⟨(S.pos e.l).2⟩
        have _ : Nonempty N := ⟨(S.pos e.l).1⟩
        have _ : Nonempty K := ⟨e.l⟩
        have _ : Nonempty (M × N) := ⟨((S.pos e.l).2, (S.pos e.l).1)⟩
        obtain ⟨j, i⟩ := τ
        set c := aggCoef S.E (S.pos e.l).1 (S.pos e.l).2 e.σ e.I e.Ibar e.J e.Jbar e.γ e.θ e.lam
          e.μ j i with hc
        have hvr : valid j i (e.relax j i) := by
          rcases h : e.relax j i with _ | k
          · exact hv0 j i
          · exact (hv1 j i k).2 (e.relax_valid j i k h)
        have hvl : (i = (S.pos e.l).1 ∧ j = (S.pos e.l).2) → valid j i (some e.l) := by
          rintro ⟨h1, h2⟩
          exact (hv1 j i e.l).2 (by rw [h1, h2])
        have hwt : wt true c * sg true + wt false c * sg false = -c := by
          simp only [wt, sg, if_true, Bool.false_eq_true, if_false]
          rcases le_total 0 c with h | h
          · rw [max_eq_right (by linarith), max_eq_left h]; ring
          · rw [max_eq_left (by linarith), max_eq_right h]; ring
        have hpt : ∀ o s, μE e (.inl (j, i, o, s)) * A (.inl (j, i, o, s)) (j, i) =
            (if o = some e.l then (if s = sb e.σ then
              (if i = (S.pos e.l).1 ∧ j = (S.pos e.l).2 then e.σ.toReal else 0) else 0) else 0)
            + (if e.relax j i = o then wt s c * sg s else 0) := by
          intro o s
          rw [hμ1, hA1]
          by_cases hv : valid j i o
          · have e1 : (j, i) = ((S.pos e.l).2, (S.pos e.l).1) ↔
                (i = (S.pos e.l).1 ∧ j = (S.pos e.l).2) := by
              rw [Prod.ext_iff, and_comm]
            simp only [hv, true_and, if_true, add_mul, e1]
            congr 1
            · by_cases h1 : o = some e.l
              · by_cases h2 : s = sb e.σ
                · subst h2
                  by_cases h3 : i = (S.pos e.l).1 ∧ j = (S.pos e.l).2
                  · simp only [h1, h3, and_self, if_true, one_mul, hsb]
                  · simp only [h3, and_false, false_and, if_false, zero_mul, ite_self]
                · simp only [h2, and_false, if_false, zero_mul, ite_self]
              · simp only [h1, false_and, if_false, zero_mul]
            · rw [← hc]; split_ifs <;> simp
          · simp only [hv, false_and, if_false, mul_zero]
            by_cases h1 : o = some e.l
            · subst h1
              have h3 : ¬ (i = (S.pos e.l).1 ∧ j = (S.pos e.l).2) := fun h => hv (hvl h)
              have h4 : e.relax j i ≠ some e.l := fun h => hv (h ▸ hvr)
              simp [h3, h4]
            · have h4 : e.relax j i ≠ o := fun h => hv (h ▸ hvr)
              simp [h1, h4]
        have h1 : ∑ x : M × N × Option K × Bool, μE e (.inl x) * A (.inl x) (j, i) =
            (if i = (S.pos e.l).1 ∧ j = (S.pos e.l).2 then e.σ.toReal else 0) - c := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
            · rw [Fintype.sum_prod_type]
              simp only [hpt, Finset.sum_add_distrib]
              rw [Finset.sum_comm (f := fun o s => if e.relax j i = o then wt s c * sg s else 0)]
              simp [Finset.sum_ite_eq, hwt, sub_eq_add_neg]
            · intro i' _ hi'
              apply Finset.sum_eq_zero
              intro x _
              rw [hA1]
              simp [Prod.ext_iff, Ne.symm hi']
            · simp
          · intro j' _ hj'
            apply Finset.sum_eq_zero
            intro x _
            rw [hA1]
            simp [Prod.ext_iff, Ne.symm hj']
          · simp
        have h2 : ∑ x : M × R, μE e (.inr (.inl x)) * A (.inr (.inl x)) (j, i) =
            ∑ t ∈ e.I j, e.γ j t * S.E t i := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · simp [hμ2, hA2, ite_mul, Finset.sum_ite_mem]
          · intro j' _ hj'
            apply Finset.sum_eq_zero
            intro x _
            simp [hA2, Ne.symm hj']
          · simp
        have h3 : ∑ x : R, μE e (.inr (.inr (.inl x))) * A (.inr (.inr (.inl x))) (j, i) =
            - ∑ t ∈ e.Ibar, e.θ t * S.E t i := by
          simp [hμ3, hA3, ite_mul, Finset.sum_ite_mem]
        have h4 : ∑ x : N, μE e (.inr (.inr (.inr (.inl x)))) * A (.inr (.inr (.inr (.inl x)))) (j, i) =
            - (if i ∈ e.J then e.lam i else 0) := by
          simp [hμ4, hA4]
        have h5 : ∑ x : N, μE e (.inr (.inr (.inr (.inr x)))) * A (.inr (.inr (.inr (.inr x)))) (j, i) =
            (if i ∈ e.Jbar then e.μ i else 0) := by
          simp [hμ5, hA5]
        simp only [Fintype.sum_sum_type, h1, h2, h3, h4, h5, hc, aggCoef]
        ring
      have μEnn : ∀ (e : ECRInequality S) c, 0 ≤ μE e c := by
        intro e c
        rcases c with ⟨j, i, o, s⟩ | ⟨j, t⟩ | t | i | i
        · rw [hμ1]
          apply add_nonneg
          · split_ifs <;> norm_num
          · split_ifs
            · cases s <;> simp [wt]
            · exact le_refl _
        · rw [hμ2]; split_ifs with h
          · exact e.γ_nonneg j t h
          · exact le_refl _
        · rw [hμ3]; split_ifs with h
          · exact e.θ_nonneg t h
          · exact le_refl _
        · rw [hμ4]; split_ifs with h
          · exact e.lam_nonneg i h
          · exact le_refl _
        · rw [hμ5]; split_ifs with h
          · exact e.μ_nonneg i h
          · exact le_refl _
      -- sums of A against W
      have hAW1 : ∀ (W : M × N → ℝ) j i o s, ∑ τ, A (.inl (j, i, o, s)) τ * W τ =
          if valid j i o then sg s * W (j, i) else 0 := by
        intro W j i o s
        simp only [hA1]
        by_cases hv : valid j i o
        · simp [hv, ite_and]
        · simp [hv]
      have hAW2 : ∀ (W : M × N → ℝ) j t, ∑ τ, A (.inr (.inl (j, t))) τ * W τ =
          ∑ i, S.E t i * W (j, i) := by
        intro W j t
        simp only [hA2, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq']
      have hAW3 : ∀ (W : M × N → ℝ) t, ∑ τ, A (.inr (.inr (.inl t))) τ * W τ =
          - ∑ j, ∑ i, S.E t i * W (j, i) := by
        intro W t
        simp [hA3, Fintype.sum_prod_type, Finset.sum_neg_distrib]
      have hAW4 : ∀ (W : M × N → ℝ) i, ∑ τ, A (.inr (.inr (.inr (.inl i)))) τ * W τ =
          - ∑ j, W (j, i) := by
        intro W i
        simp [hA4, Fintype.sum_prod_type, ite_mul, Finset.sum_neg_distrib]
      have hAW5 : ∀ (W : M × N → ℝ) i, ∑ τ, A (.inr (.inr (.inr (.inr i)))) τ * W τ =
          ∑ j, W (j, i) := by
        intro W i
        simp [hA5, Fintype.sum_prod_type, ite_mul]
      -- kernel value
      have kerval : ∀ (l : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ),
          (∀ τ, ∑ c, l c * A c τ = 0) → ∀ p (W : M × N → ℝ),
          ∑ c, l c * (∑ τ, A c τ * W τ + b p c) = ∑ c, l c * b p c := by
        intro l hl p W
        have : ∑ c, l c * (∑ τ, A c τ * W τ) = 0 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro τ _
          have := hl τ
          calc ∑ c, l c * (A c τ * W τ) = (∑ c, l c * A c τ) * W τ := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _; ring
            _ = 0 := by rw [this]; ring
        simp only [mul_add, Finset.sum_add_distrib, this, zero_add]
      -- nonnegativity of columns at the bilinear point
      have gnn : ∀ p : (N → ℝ) × (M → ℝ) × (K → ℝ), S.InXiDelta p →
          ∀ c, (∀ j i k s, c = .inl (j, i, some k, s) → S.pos k = (i, j) →
            p.2.1 j * p.1 i = p.2.2 k) →
          0 ≤ ∑ τ, A c τ * (p.2.1 τ.1 * p.1 τ.2) + b p c := by
        intro p hX c hc
        obtain ⟨hXf, hXu, hy0, hys⟩ := hX
        rcases c with ⟨j, i, o, s⟩ | ⟨j, t⟩ | t | i | i
        · rw [hAW1]
          rcases o with _ | k
          · simp only [hv0, if_true]
            cases s
            · rw [hb1'']; simp only [sg]; simp
              linarith [mul_nonneg (hy0 j) (sub_nonneg.mpr (hXu i).2)]
            · rw [hb1']; simp only [sg]; simp
              linarith [mul_nonneg (hy0 j) (hXu i).1]
          · rw [hb1]
            by_cases hk : S.pos k = (i, j)
            · have := hc j i k s rfl hk
              simp only [(hv1 j i k).mpr hk, hk, if_true, this]; ring_nf; rfl
            · simp only [(hv1 j i k).not.mpr hk, hk, if_false]; simp
        · rw [hAW2, hb2]
          have h1 := hXf t
          have : ∑ i, S.E t i * (p.2.1 j * p.1 i) = p.2.1 j * ∑ i, S.E t i * p.1 i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this]; linarith [mul_nonneg (hy0 j) (sub_nonneg.mpr h1)]
        · rw [hAW3, hb3]
          have h1 := hXf t
          have : ∑ j, ∑ i, S.E t i * (p.2.1 j * p.1 i) = (∑ j, p.2.1 j) * ∑ i, S.E t i * p.1 i := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this]; linarith [mul_nonneg (sub_nonneg.mpr hys) (sub_nonneg.mpr h1)]
        · rw [hAW4, hb4]
          have : ∑ j, p.2.1 j * p.1 i = (∑ j, p.2.1 j) * p.1 i := by rw [Finset.sum_mul]
          rw [this]; linarith [mul_nonneg (sub_nonneg.mpr hys) (hXu i).1]
        · rw [hAW5, hb5]
          have : ∑ j, p.2.1 j * p.1 i = (∑ j, p.2.1 j) * p.1 i := by rw [Finset.sum_mul]
          rw [this]; linarith [mul_nonneg (sub_nonneg.mpr hys) (sub_nonneg.mpr (hXu i).2)]
      ext p
      constructor
      · intro hp
        have hsub : S.carrier ⊆ {p | S.InXiDelta p ∧ ∀ e : ECRInequality S, e.Holds p} := by
          rintro q ⟨hX, hz⟩
          refine ⟨hX, fun e => ?_⟩
          show 0 ≤ e.aggValue q + e.relaxValue q
          rw [identA]
          apply Finset.sum_nonneg; intro c _
          apply mul_nonneg (μEnn e c)
          apply gnn q hX c
          intro j i k s _ hk
          have := hz k; simp only [hk] at this; exact this
        have hHb : ∀ (e : ECRInequality S) q, e.Holds q ↔ 0 ≤ ∑ c, μE e c * b q c := by
          intro e q
          show 0 ≤ e.aggValue q + e.relaxValue q ↔ _
          rw [identA, kerval (μE e) (identB e)]
        have hconv : Convex ℝ {p | S.InXiDelta p ∧ ∀ e : ECRInequality S, e.Holds p} := by
          intro q hq r hr a a' ha ha' hab
          have c1 : ∀ i, (a • q + a' • r).1 i = a * q.1 i + a' * r.1 i := by intro i; simp
          have c2 : ∀ j, (a • q + a' • r).2.1 j = a * q.2.1 j + a' * r.2.1 j := by intro j; simp
          have c3 : ∀ k, (a • q + a' • r).2.2 k = a * q.2.2 k + a' * r.2.2 k := by intro k; simp
          have sE : ∀ t, ∑ i, S.E t i * (a * q.1 i + a' * r.1 i) =
              a * ∑ i, S.E t i * q.1 i + a' * ∑ i, S.E t i * r.1 i := by
            intro t; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          have sY : ∑ j, (a * q.2.1 j + a' * r.2.1 j) = a * ∑ j, q.2.1 j + a' * ∑ j, r.2.1 j := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          have hbaff : ∀ c, b (a • q + a' • r) c = a * b q c + a' * b r c := by
            intro c
            rcases c with ⟨j, i, o, s⟩ | ⟨j, t⟩ | t | i | i
            · rcases o with _ | k
              · cases s
                · rw [hb1'', hb1'', hb1'', c2]; ring
                · rw [hb1', hb1', hb1']; ring
              · rw [hb1, hb1, hb1, c3]; split_ifs <;> ring
            · rw [hb2, hb2, hb2, c2]; ring
            · rw [hb3, hb3, hb3]; simp only [c1, c2]; rw [sE, sY]
              linear_combination (S.f t) * hab
            · rw [hb4, hb4, hb4, c1]
            · rw [hb5, hb5, hb5]; simp only [c1, c2]; rw [sY]
              linear_combination (-(S.u i)) * hab
          obtain ⟨⟨hqf, hqu, hqy, hqs⟩, hqe⟩ := hq
          obtain ⟨⟨hrf, hru, hry, hrs⟩, hre⟩ := hr
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · intro t; simp only [c1]; rw [sE]
            have h1 := mul_le_mul_of_nonneg_left (hqf t) ha
            have h2 := mul_le_mul_of_nonneg_left (hrf t) ha'
            have h3 : S.f t = a * S.f t + a' * S.f t := by rw [← add_mul, hab, one_mul]
            linarith
          · intro i; simp only [c1]
            have h1 := mul_nonneg ha (hqu i).1
            have h2 := mul_nonneg ha' (hru i).1
            have h3 := mul_le_mul_of_nonneg_left (hqu i).2 ha
            have h4 := mul_le_mul_of_nonneg_left (hru i).2 ha'
            have h5 : S.u i = a * S.u i + a' * S.u i := by rw [← add_mul, hab, one_mul]
            constructor <;> linarith
          · intro j; simp only [c2]; exact add_nonneg (mul_nonneg ha (hqy j)) (mul_nonneg ha' (hry j))
          · simp only [c2]; rw [sY]
            have h1 := mul_le_mul_of_nonneg_left hqs ha
            have h2 := mul_le_mul_of_nonneg_left hrs ha'
            linarith
          · intro e
            rw [hHb]
            have h1 := (hHb e q).mp (hqe e)
            have h2 := (hHb e r).mp (hre e)
            simp only [hbaff, mul_add, Finset.sum_add_distrib]
            have e1 : ∑ c, μE e c * (a * b q c) = a * ∑ c, μE e c * b q c := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
            have e2 : ∑ c, μE e c * (a' * b r c) = a' * ∑ c, μE e c * b r c := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
            rw [e1, e2]; exact add_nonneg (mul_nonneg ha h1) (mul_nonneg ha' h2)
        exact convexHull_min hsub hconv hp
      rintro ⟨hX, hE⟩
      by_contra hnot
      have hinf : ¬ ∃ w : M × N → ℝ, ∀ c, 0 ≤ ∑ τ, A c τ * w τ + b p c := by
        rintro ⟨w, hw⟩
        apply hnot
        apply step1 p hX (fun j i => w (j, i))
        · intro k
          have h1 := hw (.inl ((S.pos k).2, (S.pos k).1, some k, true))
          have h2 := hw (.inl ((S.pos k).2, (S.pos k).1, some k, false))
          rw [hAW1, hb1] at h1 h2
          simp only [(hv1 _ _ k).mpr rfl, if_true, sg] at h1 h2
          simp at h1 h2
          linarith
        · intro j t
          have h1 := hw (.inr (.inl (j, t)))
          rw [hAW2, hb2] at h1
          linarith
        · intro j i
          have h1 := hw (.inl (j, i, none, true))
          have h2 := hw (.inl (j, i, none, false))
          rw [hAW1] at h1 h2
          rw [hb1'] at h1
          rw [hb1''] at h2
          simp only [hv0, if_true, sg] at h1 h2
          simp at h1 h2
          constructor <;> linarith
        · intro t
          have h1 := hw (.inr (.inr (.inl t)))
          rw [hAW3, hb3] at h1
          have : ∑ i, S.E t i * (p.1 i - ∑ j, w (j, i)) =
              ∑ i, S.E t i * p.1 i - ∑ j, ∑ i, S.E t i * w (j, i) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            rw [Finset.sum_comm (f := fun i j => S.E t i * w (j, i))]
          rw [this]; linarith
        · intro i
          have h1 := hw (.inr (.inr (.inr (.inl i))))
          have h2 := hw (.inr (.inr (.inr (.inr i))))
          rw [hAW4, hb4] at h1
          rw [hAW5, hb5] at h2
          constructor <;> linarith
      obtain ⟨l0, hl00, hlA0, hlb0⟩ := farkas' A (b p) hinf
      obtain ⟨cne, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlb0.ne
      haveI : Nonempty ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) := ⟨cne⟩
      have hex : ∃ n, ∃ l : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ c, 0 ≤ l c) ∧ (∀ τ, ∑ c, l c * A c τ = 0) ∧ ∑ c, l c * b p c < 0 ∧
          (Finset.univ.filter (fun c => l c ≠ 0)).card = n := ⟨_, l0, hl00, hlA0, hlb0, rfl⟩
      obtain ⟨l, hl0, hlA, hlb, hlc⟩ := Nat.find_spec hex
      have hmin : ∀ l' : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ c, 0 ≤ l' c) → (∀ τ, ∑ c, l' c * A c τ = 0) → ∑ c, l' c * b p c < 0 →
          ¬ (Finset.univ.filter (fun c => l' c ≠ 0)) ⊂ (Finset.univ.filter (fun c => l c ≠ 0)) := by
        intro l' h1 h2 h3 hss
        have h4 := Nat.find_min' hex ⟨l', h1, h2, h3, rfl⟩
        have h5 := Finset.card_lt_card hss
        omega
      have ssub : ∀ l' : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ c, l c = 0 → l' c = 0) → ∀ c1, l c1 ≠ 0 → l' c1 = 0 →
          (Finset.univ.filter (fun c => l' c ≠ 0)) ⊂ (Finset.univ.filter (fun c => l c ≠ 0)) := by
        intro l' h c1 h1 h2
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c1, by simp [h1], by simp [h2]⟩
        · intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hc hc'; exact hc (h c hc')
      have MP : ∀ α : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ c, l c = 0 → α c = 0) → (∀ τ, ∑ c, α c * A c τ = 0) →
          ∀ c1, l c1 ≠ 0 → α c1 = 0 → α = 0 := by
        intro α hsupp hαA c1 hc1 hαc1
        by_contra hα0
        have red : ∀ γ : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
            (∀ c, l c = 0 → γ c = 0) → (∀ τ, ∑ c, γ c * A c τ = 0) →
            0 ≤ ∑ c, γ c * b p c → (∃ c, 0 < γ c) → False := by
          intro γ hγs hγA hγb ⟨c0, hc0⟩
          obtain ⟨cm, hcm, hmin'⟩ := Finset.exists_min_image
            (Finset.univ.filter (fun c => 0 < γ c)) (fun c => l c / γ c) ⟨c0, by simp [hc0]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcm hmin'
          have ht : 0 ≤ l cm / γ cm := div_nonneg (hl0 cm) hcm.le
          apply hmin (fun c => l c - l cm / γ cm * γ c)
          · intro c
            by_cases hc : 0 < γ c
            · have := hmin' c hc
              rw [le_div_iff₀ hc] at this; linarith
            · push Not at hc; linarith [hl0 c, mul_nonneg ht (neg_nonneg.mpr hc)]
          · intro τ
            simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hlA, hγA]; ring
          · simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            linarith [mul_nonneg ht hγb]
          · apply ssub _ _ cm
            · intro h; have := hγs cm h; linarith
            · field_simp; ring
            · intro c hc; simp [hc, hγs c hc]
        by_cases h1 : (∃ c, 0 < α c) ∧ 0 ≤ ∑ c, α c * b p c
        · exact red α hsupp hαA h1.2 h1.1
        by_cases h2 : (∃ c, α c < 0) ∧ ∑ c, α c * b p c ≤ 0
        · apply red (fun c => - α c)
          · intro c hc; simp [hsupp c hc]
          · intro τ; simp only [neg_mul, Finset.sum_neg_distrib, hαA, neg_zero]
          · simp only [neg_mul, Finset.sum_neg_distrib]; linarith [h2.2]
          · obtain ⟨c, hc⟩ := h2.1; exact ⟨c, by linarith⟩
        have hne : ∃ c, α c ≠ 0 := by
          by_contra h; push Not at h; exact hα0 (funext h)
        obtain ⟨c2, hc2⟩ := hne
        rcases lt_or_gt_of_ne hc2 with hneg | hpos
        · have hb' : 0 < ∑ c, α c * b p c := by
            by_contra h; push Not at h; exact h2 ⟨⟨c2, hneg⟩, h⟩
          have hle : ∀ c, α c ≤ 0 := by
            intro c; by_contra h; push Not at h; exact h1 ⟨⟨c, h⟩, hb'.le⟩
          apply hmin (fun c => - α c)
          · intro c; linarith [hle c]
          · intro τ; simp only [neg_mul, Finset.sum_neg_distrib, hαA, neg_zero]
          · simp only [neg_mul, Finset.sum_neg_distrib]; linarith
          · apply ssub _ _ c1 hc1
            · simp [hαc1]
            · intro c hc; simp [hsupp c hc]
        · have hb' : ∑ c, α c * b p c < 0 := by
            by_contra h; push Not at h; exact h1 ⟨⟨c2, hpos⟩, h⟩
          have hle : ∀ c, 0 ≤ α c := by
            intro c; by_contra h; push Not at h; exact h2 ⟨⟨c, h⟩, hb'.le⟩
          exact hmin α hle hαA hb' (ssub α hsupp c1 hc1 hαc1)
      -- column sum formula
      have colsum : ∀ (α : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ) j i,
          ∑ c, α c * A c (j, i) =
            ∑ os : Option K × Bool, (if valid j i os.1 then α (.inl (j, i, os.1, os.2)) * sg os.2 else 0)
            + ∑ t, α (.inr (.inl (j, t))) * S.E t i - ∑ t, α (.inr (.inr (.inl t))) * S.E t i
            - α (.inr (.inr (.inr (.inl i)))) + α (.inr (.inr (.inr (.inr i)))) := by
        intro α j i
        simp only [Fintype.sum_sum_type, hA1, hA2, hA3, hA4, hA5, Fintype.sum_prod_type]
        have e1 : ∑ x : M, ∑ y : N, ∑ z : Option K, ∑ w : Bool,
            α (.inl (x, y, z, w)) * (if valid x y z ∧ (j, i) = (x, y) then sg w else 0) =
            ∑ z : Option K, ∑ w : Bool, (if valid j i z then α (.inl (j, i, z, w)) * sg w else 0) := by
          rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
          · apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro w _
            by_cases hv : valid j i z <;> simp [hv]
          · intro y _ hy; apply Finset.sum_eq_zero; intro z _; apply Finset.sum_eq_zero; intro w _
            simp [Ne.symm hy]
          · simp
          · intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro z _
            apply Finset.sum_eq_zero; intro w _; simp [Ne.symm hx]
          · simp
        have e2 : ∑ x : M, ∑ y : R, α (.inr (.inl (x, y))) * (if (j, i).1 = x then S.E y (j, i).2 else 0)
            = ∑ t, α (.inr (.inl (j, t))) * S.E t i := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hx]
          · simp
        rw [e1, e2]
        simp [Finset.sum_neg_distrib, mul_neg, ite_mul, Finset.sum_ite_eq]
        ring
      -- base column
      obtain ⟨j0, i0, k0, s0, hbase, hk0⟩ : ∃ j0 i0 k0 s0,
          l (.inl (j0, i0, some k0, s0)) ≠ 0 ∧ S.pos k0 = (i0, j0) := by
        by_contra hcon
        push Not at hcon
        have h1 : 0 ≤ ∑ c, l c * (∑ τ, A c τ * (p.2.1 τ.1 * p.1 τ.2) + b p c) := by
          apply Finset.sum_nonneg; intro c _
          by_cases hc : l c = 0
          · simp [hc]
          apply mul_nonneg (hl0 c)
          apply gnn p hX c
          intro j i k s hcs hk
          subst hcs
          exact absurd hk (hcon j i k s hc)
        rw [kerval l hlA] at h1; linarith
      have _ : Nonempty M := ⟨j0⟩
      have _ : Nonempty N := ⟨i0⟩
      have _ : Nonempty K := ⟨k0⟩
      have _ : Nonempty (M × N) := ⟨(j0, i0)⟩
      have hlpos : 0 < l (.inl (j0, i0, some k0, s0)) := lt_of_le_of_ne (hl0 _) (Ne.symm hbase)
      have MP' : ∀ α : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ,
          (∀ c, l c = 0 → α c = 0) → (∀ τ, ∑ c, α c * A c τ = 0) →
          α (.inl (j0, i0, some k0, s0)) = 0 → α = 0 :=
        fun α h1 h2 h3 => MP α h1 h2 _ hbase h3
      have hsgne : ∀ s, sg s ≠ 0 := by intro s; cases s <;> simp [sg]
      have sumite : ∀ (f : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N → ℝ) c0,
          ∑ c, (if c = c0 then f c else 0) = f c0 := by
        intro f c0
        rw [Finset.sum_eq_single c0]
        · simp
        · intro c _ hc; simp [hc]
        · simp
      -- valid on support
      have F1 : ∀ j i o s, l (.inl (j, i, o, s)) ≠ 0 → valid j i o := by
        intro j i o s hne
        by_contra hv
        have hne' : (Sum.inl (j, i, o, s) : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) ≠
            .inl (j0, i0, some k0, s0) := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact hv ((hv1 _ _ _).mpr hk0)
        have hz := MP' (Pi.single (.inl (j, i, o, s)) 1)
          (by
            intro c hc
            by_cases h : c = .inl (j, i, o, s)
            · subst h; exact absurd hc hne
            · simp [h])
          (by intro τ; simp [Pi.single_apply, hA1, hv])
          (by simp [Pi.single_apply, Ne.symm hne'])
        have := congrFun hz (.inl (j, i, o, s)); simp at this
      -- uniqueness of the non-base unit column at each term
      have Uniq : ∀ j i o s o' s', l (.inl (j, i, o, s)) ≠ 0 →
          (Sum.inl (j, i, o, s) : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) ≠
            .inl (j0, i0, some k0, s0) →
          l (.inl (j, i, o', s')) ≠ 0 →
          (Sum.inl (j, i, o', s') : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) ≠
            .inl (j0, i0, some k0, s0) → o = o' ∧ s = s' := by
        intro j i o s o' s' h1 h2 h3 h4
        by_contra hne
        have hneq : (Sum.inl (j, i, o, s) : (M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) ≠
            .inl (j, i, o', s') := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hne ⟨h.2.2.1, h.2.2.2⟩
        have hz := MP' (fun c => (if c = .inl (j, i, o, s) then sg s' else 0) +
            (if c = .inl (j, i, o', s') then - sg s else 0))
          (by
            intro c hc
            by_cases h : c = .inl (j, i, o, s)
            · subst h; exact absurd hc h1
            by_cases h' : c = .inl (j, i, o', s')
            · subst h'; exact absurd hc h3
            simp [h, h'])
          (by
            intro τ
            simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
            rw [sumite, sumite]
            simp only [Finset.mem_univ, if_true, hA1, F1 _ _ _ _ h1, F1 _ _ _ _ h3, true_and]
            split_ifs <;> ring)
          (by simp [Ne.symm h2, Ne.symm h4])
        have := congrFun hz (.inl (j, i, o, s))
        simp [hneq] at this
        exact hsgne s' this
      have hsg2 : ∀ s, sg s * sg s = 1 := hsg
      have wtpos : ∀ s (m : ℝ), 0 < m → wt s (-(m * sg s)) = m := by
        intro s m hm; cases s <;> simp [wt, sg, hm.le]
      have wtneg : ∀ s s' (m : ℝ), 0 < m → s ≠ s' → wt s (-(m * sg s')) = 0 := by
        intro s s' m hm hne
        cases s <;> cases s'
        · exact absurd rfl hne
        · simp only [wt, sg, Bool.false_eq_true, if_false, if_true]; apply max_eq_right; linarith
        · simp only [wt, sg, Bool.false_eq_true, if_false, if_true]; apply max_eq_right; linarith
        · exact absurd rfl hne
      have wt0 : ∀ s, wt s 0 = 0 := by intro s; cases s <;> simp [wt]
      obtain ⟨μ', hμ'⟩ : ∃ μ' : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) → ℝ, ∀ c, μ' c = l c / l (.inl (j0, i0, some k0, s0)) :=
        ⟨_, fun _ => rfl⟩
      have μ'0 : ∀ c, μ' c = 0 ↔ l c = 0 := by
        intro c; rw [hμ', div_eq_zero_iff]; simp [hlpos.ne']
      have μ'nn : ∀ c, 0 ≤ μ' c := fun c => by rw [hμ']; exact div_nonneg (hl0 c) hlpos.le
      have μ'b : μ' (.inl (j0, i0, some k0, s0)) = 1 := by rw [hμ', div_self hlpos.ne']
      have μ'A : ∀ τ, ∑ c, μ' c * A c τ = 0 := by
        intro τ; simp only [hμ', div_mul_eq_mul_div, ← Finset.sum_div, hlA, zero_div]
      have μ'bv : ∑ c, μ' c * b p c < 0 := by
        simp only [hμ', div_mul_eq_mul_div, ← Finset.sum_div]
        exact div_neg_of_neg_of_pos hlb hlpos
      obtain ⟨I, hI⟩ : ∃ I : M → Finset R, ∀ j, I j = Finset.univ.filter
          (fun t => l (.inr (.inl (j, t))) ≠ 0) := ⟨_, fun _ => rfl⟩
      obtain ⟨Ibar, hIbar⟩ : ∃ Ibar : Finset R, Ibar = Finset.univ.filter
          (fun t => l (.inr (.inr (.inl t))) ≠ 0) := ⟨_, rfl⟩
      obtain ⟨J, hJ⟩ : ∃ J : Finset N, J = Finset.univ.filter
          (fun i => l (.inr (.inr (.inr (.inl i)))) ≠ 0) := ⟨_, rfl⟩
      obtain ⟨Jbar, hJbar⟩ : ∃ Jbar : Finset N, Jbar = Finset.univ.filter
          (fun i => l (.inr (.inr (.inr (.inr i)))) ≠ 0) := ⟨_, rfl⟩
      have mI : ∀ j t, t ∈ I j ↔ l (.inr (.inl (j, t))) ≠ 0 := by intro j t; simp [hI]
      have mIbar : ∀ t, t ∈ Ibar ↔ l (.inr (.inr (.inl t))) ≠ 0 := by intro t; simp [hIbar]
      have mJ : ∀ i, i ∈ J ↔ l (.inr (.inr (.inr (.inl i)))) ≠ 0 := by intro i; simp [hJ]
      have mJbar : ∀ i, i ∈ Jbar ↔ l (.inr (.inr (.inr (.inr i)))) ≠ 0 := by intro i; simp [hJbar]
      obtain ⟨γ, hγ⟩ : ∃ γ : M → R → ℝ, ∀ j t, γ j t = μ' (.inr (.inl (j, t))) := ⟨_, fun _ _ => rfl⟩
      obtain ⟨θ, hθ⟩ : ∃ θ : R → ℝ, ∀ t, θ t = μ' (.inr (.inr (.inl t))) := ⟨_, fun _ => rfl⟩
      obtain ⟨lm, hlm⟩ : ∃ lm : N → ℝ, ∀ i, lm i = μ' (.inr (.inr (.inr (.inl i)))) := ⟨_, fun _ => rfl⟩
      obtain ⟨mu, hmu⟩ : ∃ mu : N → ℝ, ∀ i, mu i = μ' (.inr (.inr (.inr (.inr i)))) := ⟨_, fun _ => rfl⟩
      obtain ⟨σ0, hσ0, hσ0'⟩ : ∃ σ0 : Sign, sb σ0 = s0 ∧ σ0.toReal = sg s0 := by
        cases s0
        · exact ⟨.neg, rfl, by simp [Sign.toReal, sg]⟩
        · exact ⟨.pos, rfl, by simp [Sign.toReal, sg]⟩
      -- relaxation choice
      obtain ⟨rl, hrl1, hrl2, hrl3⟩ : ∃ rl : M → N → Option K,
          (∀ j i o s, l (.inl (j, i, o, s)) ≠ 0 → (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) →
            rl j i = o) ∧
          (∀ j i, (∀ o s, l (.inl (j, i, o, s)) ≠ 0 → (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) = .inl (j0, i0, some k0, s0)) →
            rl j i = none) ∧
          (∀ j i k, rl j i = some k → S.pos k = (i, j)) := by
        refine ⟨fun j i => if h : ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
            (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then h.choose.1 else none,
          ?_, ?_, ?_⟩
        · intro j i o s h1 h2
          have hex : ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
              (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) := ⟨(o, s), h1, h2⟩
          simp only [dif_pos hex]
          exact (Uniq j i _ _ o s hex.choose_spec.1 hex.choose_spec.2 h1 h2).1
        · intro j i h
          have hex : ¬ ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
              (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) := by
            rintro ⟨os, h1, h2⟩; exact h2 (h _ _ h1)
          simp only [dif_neg hex]
        · intro j i k h
          by_cases hex : ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
              (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)
          · simp only [dif_pos hex] at h
            have := F1 _ _ _ _ hex.choose_spec.1
            rw [h] at this; exact (hv1 _ _ _).mp this
          · simp only [dif_neg hex] at h; cases h
      -- the aggregated coefficient
      have KC : ∀ j i, aggCoef S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu j i =
          - ∑ os : Option K × Bool, (if l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
            (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then
              μ' (.inl (j, i, os.1, os.2)) * sg os.2 else 0) := by
        intro j i
        have h := colsum μ' j i
        rw [μ'A] at h
        have hu : ∑ os : Option K × Bool, (if valid j i os.1 then μ' (.inl (j, i, os.1, os.2)) * sg os.2 else 0)
            = (if i = i0 ∧ j = j0 then sg s0 else 0) +
              ∑ os : Option K × Bool, (if l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
                (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then
                  μ' (.inl (j, i, os.1, os.2)) * sg os.2 else 0) := by
          have hpt : ∀ os : Option K × Bool,
              (if valid j i os.1 then μ' (.inl (j, i, os.1, os.2)) * sg os.2 else 0) =
              (if os = (some k0, s0) ∧ i = i0 ∧ j = j0 then sg s0 else 0) +
              (if l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
                (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then
                  μ' (.inl (j, i, os.1, os.2)) * sg os.2 else 0) := by
            rintro ⟨o, s⟩
            by_cases hcb : (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) = .inl (j0, i0, some k0, s0)
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at hcb
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hcb
              simp [(hv1 _ _ _).mpr hk0, μ'b]
            · have hne : ¬ ((o, s) = (some k0, s0) ∧ i = i0 ∧ j = j0) := by
                rintro ⟨h1, rfl, rfl⟩; simp only [Prod.mk.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1; exact hcb rfl
              rw [if_neg hne, zero_add]
              by_cases hl : l (.inl (j, i, o, s)) = 0
              · simp [hl, (μ'0 _).mpr hl]
              · simp [hl, hcb, F1 _ _ _ _ hl]
          rw [Finset.sum_congr rfl (fun os _ => hpt os), Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (some k0, s0)]
          · simp
          · intro os _ hos; simp [hos]
          · simp
        have hIs : ∑ t ∈ I j, γ j t * S.E t i = ∑ t, μ' (.inr (.inl (j, t))) * S.E t i := by
          rw [hI, Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _
          by_cases hl : l (.inr (.inl (j, t))) = 0
          · simp [hl, (μ'0 _).mpr hl]
          · simp [hl, hγ]
        have hIbs : ∑ t ∈ Ibar, θ t * S.E t i = ∑ t, μ' (.inr (.inr (.inl t))) * S.E t i := by
          rw [hIbar, Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _
          by_cases hl : l (.inr (.inr (.inl t))) = 0
          · simp [hl, (μ'0 _).mpr hl]
          · simp [hl, hθ]
        have hJs : (if i ∈ J then lm i else 0) = μ' (.inr (.inr (.inr (.inl i)))) := by
          by_cases hl : l (.inr (.inr (.inr (.inl i)))) = 0
          · simp [mJ, hl, (μ'0 _).mpr hl]
          · simp [mJ, hl, hlm]
        have hJbs : (if i ∈ Jbar then mu i else 0) = μ' (.inr (.inr (.inr (.inr i)))) := by
          by_cases hl : l (.inr (.inr (.inr (.inr i)))) = 0
          · simp [mJbar, hl, (μ'0 _).mpr hl]
          · simp [mJbar, hl, hmu]
        have hfirst : (if i = (S.pos k0).1 ∧ j = (S.pos k0).2 then σ0.toReal else 0) =
            (if i = i0 ∧ j = j0 then sg s0 else 0) := by rw [hk0, hσ0']
        unfold aggCoef
        rw [hfirst, hIs, hIbs, hJs, hJbs]
        rw [hu] at h
        linarith
      obtain ⟨Can, hCan⟩ : ∃ Can : M → N → Prop, ∀ j i, Can j i ↔
          IsCancelled S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu j i := ⟨_, fun _ _ => Iff.rfl⟩
      have Q : ∀ β : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) → ℝ, (∀ c, l c = 0 → β c = 0) → (∀ x, β (.inl x) = 0) →
          (∀ j i, Can j i → ∑ c, β c * A c (j, i) = 0) → β = 0 := by
        intro β hβs hβu hβC
        have hBnc : ∀ j i, (¬ ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
            (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)) →
            ∑ c, β c * A c (j, i) = 0 := by
          intro j i hno
          have hc0 : aggCoef S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu j i = 0 := by
            rw [KC, neg_eq_zero]
            apply Finset.sum_eq_zero; intro os _
            rw [if_neg]; exact fun h => hno ⟨os, h⟩
          by_cases hcr : IsCreated S.E (S.pos k0).1 (S.pos k0).2 I Ibar J Jbar γ θ lm mu j i
          · exact hβC j i ((hCan j i).mpr ⟨hcr, hc0⟩)
          · rw [colsum]
            unfold IsCreated at hcr
            push Not at hcr
            obtain ⟨_, hc2, hc3, hc4, hc5⟩ := hcr
            have u : ∑ os : Option K × Bool, (if valid j i os.1 then
                β (.inl (j, i, os.1, os.2)) * sg os.2 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro os _; simp [hβu]
            have i1 : ∀ t, β (.inr (.inl (j, t))) * S.E t i = 0 := by
              intro t
              by_cases hb : β (.inr (.inl (j, t))) = 0
              · simp [hb]
              have hl : l (.inr (.inl (j, t))) ≠ 0 := fun h => hb (hβs _ h)
              have h1 := hc2 t ((mI j t).mpr hl)
              rw [hγ] at h1
              have hne : μ' (.inr (.inl (j, t))) ≠ 0 := fun h => hl ((μ'0 _).mp h)
              rcases mul_eq_zero.mp h1 with h | h
              · exact absurd h hne
              · simp [h]
            have i2 : ∀ t, β (.inr (.inr (.inl t))) * S.E t i = 0 := by
              intro t
              by_cases hb : β (.inr (.inr (.inl t))) = 0
              · simp [hb]
              have hl : l (.inr (.inr (.inl t))) ≠ 0 := fun h => hb (hβs _ h)
              have h1 := hc3 t ((mIbar t).mpr hl)
              rw [hθ] at h1
              have hne : μ' (.inr (.inr (.inl t))) ≠ 0 := fun h => hl ((μ'0 _).mp h)
              rcases mul_eq_zero.mp h1 with h | h
              · exact absurd h hne
              · simp [h]
            have i3 : β (.inr (.inr (.inr (.inl i)))) = 0 := by
              by_contra hb
              have hl : l (.inr (.inr (.inr (.inl i)))) ≠ 0 := fun h => hb (hβs _ h)
              have h1 := hc4 ((mJ i).mpr hl)
              rw [hlm] at h1
              exact hl ((μ'0 _).mp h1)
            have i4 : β (.inr (.inr (.inr (.inr i)))) = 0 := by
              by_contra hb
              have hl : l (.inr (.inr (.inr (.inr i)))) ≠ 0 := fun h => hb (hβs _ h)
              have h1 := hc5 ((mJbar i).mpr hl)
              rw [hmu] at h1
              exact hl ((μ'0 _).mp h1)
            rw [u, Finset.sum_eq_zero (fun t _ => i1 t), Finset.sum_eq_zero (fun t _ => i2 t), i3, i4]
            ring
        obtain ⟨α, hα1, hα2⟩ : ∃ α : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N) → ℝ,
            (∀ x : M × N × Option K × Bool, α (.inl x) = if l (.inl x) ≠ 0 ∧
              (Sum.inl x : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then
                -sg x.2.2.2 * (∑ c, β c * A c (x.1, x.2.1)) else 0) ∧
            (∀ r, α (.inr r) = β (.inr r)) :=
          ⟨fun c => Sum.elim (fun x => if l (.inl x) ≠ 0 ∧
              (Sum.inl x : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) then
                -sg x.2.2.2 * (∑ c, β c * A c (x.1, x.2.1)) else 0) (fun r => β (.inr r)) c,
            fun _ => rfl, fun _ => rfl⟩
        have hαA : ∀ τ, ∑ c, α c * A c τ = 0 := by
          rintro ⟨j, i⟩
          have hβc := colsum β j i
          have u : ∑ os : Option K × Bool, (if valid j i os.1 then
              β (.inl (j, i, os.1, os.2)) * sg os.2 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro os _; simp [hβu]
          rw [u, zero_add] at hβc
          rw [colsum]
          simp only [hα2]
          by_cases hD : ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
              (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)
          · obtain ⟨os0, h1, h2⟩ := hD
            have hu : ∑ os : Option K × Bool, (if valid j i os.1 then
                α (.inl (j, i, os.1, os.2)) * sg os.2 else 0) = - ∑ c, β c * A c (j, i) := by
              rw [Finset.sum_eq_single os0]
              · rw [if_pos (F1 _ _ _ _ h1), hα1, if_pos ⟨h1, h2⟩]
                have := hsg os0.2
                simp only
                linear_combination (-(∑ c, β c * A c (j, i))) * this
              · intro os _ hne
                have hn : ¬ (l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
                    (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)) := by
                  rintro ⟨h3, h4⟩
                  have := Uniq j i _ _ _ _ h3 h4 h1 h2
                  exact hne (Prod.ext this.1 this.2)
                rw [hα1, if_neg hn]; simp
              · simp
            rw [hu, hβc]; ring
          · have hu : ∑ os : Option K × Bool, (if valid j i os.1 then
                α (.inl (j, i, os.1, os.2)) * sg os.2 else 0) = 0 := by
              apply Finset.sum_eq_zero; intro os _
              have hn : ¬ (l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
                  (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)) :=
                fun h => hD ⟨os, h⟩
              rw [hα1, if_neg hn]; simp
            have hB := hBnc j i hD
            rw [hu]; linarith
        have hα0 := MP' α
          (by
            intro c hc
            rcases c with x | r
            · rw [hα1, if_neg]; exact fun h => h.1 hc
            · rw [hα2]; exact hβs _ hc)
          hαA
          (by rw [hα1, if_neg]; exact fun h => h.2 rfl)
        funext c
        rcases c with x | r
        · exact hβu x
        · have := congrFun hα0 (.inr r); rw [hα2] at this; exact this
      have hC2g : ∀ r, l (.inr r) ≠ 0 → ∃ j i, Can j i ∧ A (.inr r) (j, i) ≠ 0 := by
        intro r hr
        by_contra hcon
        push Not at hcon
        have hz := Q (fun c => if c = .inr r then 1 else 0)
          (by intro c hc; rw [if_neg]; rintro rfl; exact hr hc)
          (by intro x; simp)
          (by
            intro j i hc
            simp only [ite_mul, one_mul, zero_mul]
            rw [sumite]; exact hcon j i hc)
        have := congrFun hz (.inr r); simp at this
      have hC1 : CondC1 S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu := by
        unfold CondC1
        let v : {r : (M × R) ⊕ R ⊕ N ⊕ N // l (.inr r) ≠ 0} → {τ : M × N // Can τ.1 τ.2} → ℝ :=
          fun r τ => A (.inr r.1) τ.1
        have hli : LinearIndependent ℝ v := by
          rw [Fintype.linearIndependent_iff]
          intro g hg x0
          have hz := Q (fun c => Sum.elim (fun _ => 0)
              (fun r => if h : l (.inr r) ≠ 0 then g ⟨r, h⟩ else 0) c)
            (by
              intro c hc
              rcases c with x | r
              · rfl
              · simp only [Sum.elim_inr]; rw [dif_neg]; exact fun h => h hc)
            (by intro x; rfl)
            (by
              intro j i hc
              have h1 := congrFun hg ⟨(j, i), hc⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h1
              rw [Fintype.sum_sum_type]
              simp only [Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
              rw [← Fintype.sum_subtype_add_sum_subtype (fun r => l (.inr r) ≠ 0)]
              have h2 : ∑ x : {r : (M × R) ⊕ R ⊕ N ⊕ N // ¬ l (.inr r) ≠ 0},
                  (if h : l (.inr x.1) ≠ 0 then g ⟨x.1, h⟩ else 0) * A (.inr x.1) (j, i) = 0 := by
                apply Finset.sum_eq_zero; intro x _; rw [dif_neg x.2]; ring
              rw [h2, add_zero]
              refine Eq.trans ?_ h1
              apply Finset.sum_congr rfl; intro x _
              rw [dif_pos x.2])
          have := congrFun hz (.inr x0.1)
          simp only [Sum.elim_inr, Pi.zero_apply] at this
          rw [dif_pos x0.2] at this
          exact this
        have hcard := hli.fintype_card_le_finrank
        rw [Module.finrank_fintype_fun_eq_card] at hcard
        have hn : {p : M × N | IsCancelled S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu
            p.1 p.2}.ncard = Fintype.card {τ : M × N // Can τ.1 τ.2} := by
          rw [Set.ncard_eq_toFinset_card', Fintype.card_subtype]
          congr 1; ext x; simp [hCan]
        rw [hn]
        refine le_trans (le_of_eq ?_) hcard
        rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [hI, hIbar, hJ, hJbar, Finset.card_filter]
        ring
      have hnb : ∀ o s, l (.inl (j0, i0, o, s)) ≠ 0 →
          (Sum.inl (j0, i0, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0) → ∀ r, l (.inr r) = 0 := by
        intro o s h1 h2 r
        have hv := F1 _ _ _ _ h1
        have hv0' : valid j0 i0 (some k0) := (hv1 _ _ _).mpr hk0
        have hz := MP (fun c => (if c = .inl (j0, i0, some k0, s0) then sg s else 0) +
            (if c = .inl (j0, i0, o, s) then -sg s0 else 0) -
            sg s / l (.inl (j0, i0, some k0, s0)) * l c)
          (by
            intro c hc
            by_cases h : c = .inl (j0, i0, some k0, s0)
            · subst h; exact absurd hc hbase
            by_cases h' : c = .inl (j0, i0, o, s)
            · subst h'; exact absurd hc h1
            simp [h, h', hc])
          (by
            intro τ
            simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
              zero_mul, mul_assoc, ← Finset.mul_sum, hlA, mul_zero, sub_zero]
            rw [sumite, sumite]
            simp only [hA1, hv, hv0', true_and]
            split_ifs <;> ring)
          (.inl (j0, i0, some k0, s0)) hbase
          (by
            simp only [if_pos rfl, if_neg (Ne.symm h2), if_true]
            field_simp; ring)
        by_contra hr
        have := congrFun hz (.inr r)
        simp only [Pi.zero_apply, reduceCtorEq, if_false, add_zero, zero_sub, neg_eq_zero] at this
        rcases mul_eq_zero.mp this with h | h
        · rw [div_eq_zero_iff] at h
          rcases h with h | h
          · exact hsgne s h
          · exact hlpos.ne' h
        · exact hr h
      have hC2 : CondC2 S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu := by
        intro hne
        have hr : ∃ r, l (.inr r) ≠ 0 := by
          rcases hne with ⟨j, t, ht⟩ | ⟨t, ht⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl (j, t), (mI j t).mp ht⟩
          · exact ⟨.inr (.inl t), (mIbar t).mp ht⟩
          · exact ⟨.inr (.inr (.inl i)), (mJ i).mp hi⟩
          · exact ⟨.inr (.inr (.inr i)), (mJbar i).mp hi⟩
        obtain ⟨r0, hr0⟩ := hr
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
          rw [KC, neg_eq_zero]; apply Finset.sum_eq_zero; intro os _
          rw [if_neg]; rintro ⟨h1, h2⟩
          simp only [hk0] at h1 h2
          exact hr0 (hnb _ _ h1 h2 r0)
        · intro j t ht
          obtain ⟨j', i, hc, hA⟩ := hC2g (.inl (j, t)) ((mI j t).mp ht)
          rw [hA2] at hA
          by_cases hj : j' = j
          · subst hj
            simp only [if_true] at hA
            refine ⟨i, ?_, (hCan _ _).mp hc⟩
            rw [hγ]; exact mul_ne_zero (fun h => ((mI _ t).mp ht) ((μ'0 _).mp h)) hA
          · simp [hj] at hA
        · intro t ht
          obtain ⟨j, i, hc, hA⟩ := hC2g (.inr (.inl t)) ((mIbar t).mp ht)
          rw [hA3] at hA
          refine ⟨j, i, ?_, (hCan _ _).mp hc⟩
          rw [hθ]; exact mul_ne_zero (fun h => ((mIbar t).mp ht) ((μ'0 _).mp h)) (by simpa using hA)
        · intro k hk
          refine ⟨by rw [hlm]; exact fun h => ((mJ k).mp hk) ((μ'0 _).mp h), ?_⟩
          obtain ⟨j, i, hc, hA⟩ := hC2g (.inr (.inr (.inl k))) ((mJ k).mp hk)
          rw [hA4] at hA
          by_cases hi : i = k
          · subst hi; exact ⟨j, (hCan _ _).mp hc⟩
          · simp [hi] at hA
        · intro k hk
          refine ⟨by rw [hmu]; exact fun h => ((mJbar k).mp hk) ((μ'0 _).mp h), ?_⟩
          obtain ⟨j, i, hc, hA⟩ := hC2g (.inr (.inr (.inr k))) ((mJbar k).mp hk)
          rw [hA5] at hA
          by_cases hi : i = k
          · subst hi; exact ⟨j, (hCan _ _).mp hc⟩
          · simp [hi] at hA
      have hinter : ∀ t ∈ Ibar, ¬ ∀ j, t ∈ I j := by
        intro t ht hall
        have hz := Q (fun c => Sum.elim (fun _ => 0) (Sum.elim (fun jt : M × R => if jt.2 = t then 1 else 0)
            (Sum.elim (fun t' => if t' = t then 1 else 0) (fun _ => 0))) c)
          (by
            intro c hc
            rcases c with x | (⟨j, t'⟩ | t' | r)
            · rfl
            · simp only [Sum.elim_inr, Sum.elim_inl]; rw [if_neg]; rintro rfl
              exact (mI j t').mp (hall j) hc
            · simp only [Sum.elim_inr, Sum.elim_inl]; rw [if_neg]; rintro rfl
              exact (mIbar t').mp ht hc
            · rfl)
          (by intro x; rfl)
          (by intro j i _; rw [colsum]; simp)
        have := congrFun hz (.inr (.inr (.inl t))); simp at this
      have hdisj : Disjoint J Jbar := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        have hz := Q (fun c => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
            (Sum.elim (fun i' => if i' = i then 1 else 0) (fun i' => if i' = i then 1 else 0)))) c)
          (by
            intro c hc
            rcases c with x | x | x | i' | i'
            · rfl
            · rfl
            · rfl
            · simp only [Sum.elim_inr, Sum.elim_inl]; rw [if_neg]; rintro rfl; exact (mJ _).mp hi hc
            · simp only [Sum.elim_inr]; rw [if_neg]; rintro rfl; exact (mJbar _).mp hi' hc)
          (by intro x; rfl)
          (by intro j i' _; rw [colsum]; simp)
        have := congrFun hz (.inr (.inr (.inr (.inl i)))); simp at this
      let e : ECRInequality S :=
        { l := k0, σ := σ0, I := I, Ibar := Ibar, J := J, Jbar := Jbar, γ := γ, θ := θ, lam := lm,
          μ := mu, relax := rl, inter := hinter, disj := hdisj,
          γ_nonneg := fun j t _ => by rw [hγ]; exact μ'nn _,
          θ_nonneg := fun t _ => by rw [hθ]; exact μ'nn _,
          lam_nonneg := fun i _ => by rw [hlm]; exact μ'nn _,
          μ_nonneg := fun i _ => by rw [hmu]; exact μ'nn _,
          c1 := hC1, c2 := hC2, relax_valid := hrl3 }
      have hEq : μE e = μ' := by
        funext c
        rcases c with ⟨j, i, o, s⟩ | ⟨j, t⟩ | t | i | i
        · rw [hμ1]
          show (if o = some k0 ∧ (j, i) = ((S.pos k0).2, (S.pos k0).1) ∧ s = sb σ0 then (1:ℝ) else 0)
            + (if rl j i = o then wt s (aggCoef S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu
                j i) else 0) = μ' _
          have hind : (o = some k0 ∧ (j, i) = ((S.pos k0).2, (S.pos k0).1) ∧ s = sb σ0) ↔
              (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) = .inl (j0, i0, some k0, s0) := by
            rw [hk0, hσ0]
            constructor
            · rintro ⟨h1, h2, h3⟩
              simp only [Prod.mk.injEq] at h2
              rw [h1, h2.1, h2.2, h3]
            · intro h
              simp only [Sum.inl.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact ⟨rfl, rfl, rfl⟩
          rw [if_congr hind rfl rfl]
          by_cases hD : ∃ os : Option K × Bool, l (.inl (j, i, os.1, os.2)) ≠ 0 ∧
              (Sum.inl (j, i, os.1, os.2) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) ≠ .inl (j0, i0, some k0, s0)
          · obtain ⟨⟨o', s'⟩, h1, h2⟩ := hD
            have hr := hrl1 j i o' s' h1 h2
            have hc : aggCoef S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu j i =
                -(μ' (.inl (j, i, o', s')) * sg s') := by
              rw [KC]; congr 1
              rw [Finset.sum_eq_single (o', s')]
              · rw [if_pos ⟨h1, h2⟩]
              · intro os _ hne
                rw [if_neg]; rintro ⟨h3, h4⟩
                have := Uniq j i _ _ _ _ h3 h4 h1 h2
                exact hne (Prod.ext this.1 this.2)
              · simp
            have hmpos : 0 < μ' (.inl (j, i, o', s')) :=
              lt_of_le_of_ne (μ'nn _) (fun h => h1 ((μ'0 _).mp h.symm))
            rw [hr, hc]
            by_cases hos : o = o' ∧ s = s'
            · obtain ⟨rfl, rfl⟩ := hos
              rw [if_neg h2, if_pos rfl, wtpos _ _ hmpos, zero_add]
            · have hw0 : (if o' = o then wt s (-(μ' (.inl (j, i, o', s')) * sg s')) else 0) = 0 := by
                by_cases ho : o' = o
                · subst ho; rw [if_pos rfl]; exact wtneg s s' _ hmpos (fun h => hos ⟨rfl, h⟩)
                · rw [if_neg ho]
              rw [hw0, add_zero]
              by_cases hU : (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) = .inl (j0, i0, some k0, s0)
              · rw [if_pos hU, hU, μ'b]
              · rw [if_neg hU]
                have hl : l (.inl (j, i, o, s)) = 0 := by
                  by_contra hl
                  exact hos (Uniq j i o s o' s' hl hU h1 h2)
                rw [(μ'0 _).mpr hl]
          · push Not at hD
            have hr := hrl2 j i (fun o s h => hD (o, s) h)
            have hc : aggCoef S.E (S.pos k0).1 (S.pos k0).2 σ0 I Ibar J Jbar γ θ lm mu j i = 0 := by
              rw [KC, neg_eq_zero]; apply Finset.sum_eq_zero; intro os _
              rw [if_neg]; rintro ⟨h3, h4⟩; exact h4 (hD os h3)
            rw [hr, hc, wt0]
            simp only [ite_self, add_zero]
            by_cases hU : (Sum.inl (j, i, o, s) : ((M × N × Option K × Bool) ⊕ (M × R) ⊕ R ⊕ N ⊕ N)) = .inl (j0, i0, some k0, s0)
            · rw [if_pos hU, hU, μ'b]
            · rw [if_neg hU]
              have hl : l (.inl (j, i, o, s)) = 0 := by
                by_contra hl; exact hU (hD (o, s) hl)
              rw [(μ'0 _).mpr hl]
        · rw [hμ2]; show (if t ∈ I j then γ j t else 0) = _
          by_cases hl : l (.inr (.inl (j, t))) = 0
          · rw [if_neg (fun h => (mI j t).mp h hl), (μ'0 _).mpr hl]
          · rw [if_pos ((mI j t).mpr hl), hγ]
        · rw [hμ3]; show (if t ∈ Ibar then θ t else 0) = _
          by_cases hl : l (.inr (.inr (.inl t))) = 0
          · rw [if_neg (fun h => (mIbar t).mp h hl), (μ'0 _).mpr hl]
          · rw [if_pos ((mIbar t).mpr hl), hθ]
        · rw [hμ4]; show (if i ∈ J then lm i else 0) = _
          by_cases hl : l (.inr (.inr (.inr (.inl i)))) = 0
          · rw [if_neg (fun h => (mJ i).mp h hl), (μ'0 _).mpr hl]
          · rw [if_pos ((mJ i).mpr hl), hlm]
        · rw [hμ5]; show (if i ∈ Jbar then mu i else 0) = _
          by_cases hl : l (.inr (.inr (.inr (.inr i)))) = 0
          · rw [if_neg (fun h => (mJbar i).mp h hl), (μ'0 _).mpr hl]
          · rw [if_pos ((mJbar i).mpr hl), hmu]
      have hH := hE e
      unfold ECRInequality.Holds at hH
      rw [identA, hEq, kerval μ' μ'A] at hH
      linarith
