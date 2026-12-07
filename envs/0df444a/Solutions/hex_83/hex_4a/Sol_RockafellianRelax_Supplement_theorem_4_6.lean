-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:27:03.804594+00:00
-- url     : https://prove2.me/submissions/25efddd9-a3cc-42f4-a8b8-0c29f6113ed2

import Mathlib
import Definitions.hex_1d.hex_84.Def_PerspEpi_SeqEpiConv
import Definitions.hex_59.hex_dc.Def_RockafellianRelax_IsStrictlyExact
import Definitions.hex_dd.hex_b5.Def_RockafellianRelax_IsStrictlyLimitExact
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_c0.hex_14.Def_RockafellianRelax_Supplement_euclidNorm
import Definitions.hex_a7.hex_a0.Def_RockafellianRelax_Supplement_expObjective
import Definitions.hex_13.hex_99.Def_RockafellianRelax_Supplement_l1Rockafellian
open Filter Topology

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 4.6 (exactness under alternative Rockafellian).** Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 4.6, p.17: "In the
setting of Subsection 4.1 with p, pν ∈ ∆ and proper lsc f_i : ℝⁿ → R̄, i = 0, 1, …, s, consider f
from (4.11) and fν from (4.12). Suppose that there are η ∈ [0, ∞) and x̄ ∈ ℝⁿ such that
f_i(x̄) < ∞ and inf_x f_i(x) ≥ −η, i = 0, 1, …, s. If θ is sufficiently large, then the
Rockafellian f is strictly exact, supported by 0 ∈ ℝˢ, and, under the additional assumption that
‖pν − p‖₂ → 0, the approximating functions {fν, ν ∈ ℕ} are strictly limit-exact Rockafellians with
f as their limit."

**Formalization Note.** "θ sufficiently large" is `∃ θ₀ ≥ 0, ∀ θ ≥ θ₀`, with `θ₀` chosen before
the sequence `pν`. The conditions on `η` and `x̄` include `i = 0`; `inf_x fᵢ(x) ≥ −η` is written
pointwise. The limit is named: epi-convergence to `f` is stated next to strict limit-exactness,
whose support is the same `0`. -/
theorem solution {n s : ℕ} (f0 : (Fin n → ℝ) → EReal) (fi : Fin s → (Fin n → ℝ) → EReal)
    (p : Fin s → ℝ) (hp : p ∈ stdSimplex ℝ (Fin s))
    (hf0 : IsProper f0) (hf0lsc : LowerSemicontinuous f0)
    (hfi : ∀ i, IsProper (fi i)) (hfilsc : ∀ i, LowerSemicontinuous (fi i))
    (η : ℝ) (hη : 0 ≤ η) (xbar : Fin n → ℝ)
    (hxbar0 : f0 xbar < ⊤) (hxbar : ∀ i, fi i xbar < ⊤)
    (hlow0 : ∀ x, ((-η : ℝ) : EReal) ≤ f0 x) (hlow : ∀ i x, ((-η : ℝ) : EReal) ≤ fi i x) :
    ∃ θ0 : ℝ, 0 ≤ θ0 ∧ ∀ θ : ℝ, θ0 ≤ θ →
      IsStrictlyExact (l1Rockafellian f0 fi p θ) (expObjective f0 fi p) 0 ∧
        ∀ pseq : ℕ → Fin s → ℝ, (∀ ν, pseq ν ∈ stdSimplex ℝ (Fin s)) →
          Tendsto (fun ν => euclidNorm (pseq ν - p)) atTop (𝓝 0) →
          PerspEpi.SeqEpiConv (fun ν => l1Rockafellian f0 fi (pseq ν) θ)
              (l1Rockafellian f0 fi p θ) ∧
            IsStrictlyLimitExact (fun ν => l1Rockafellian f0 fi (pseq ν) θ)
              (expObjective f0 fi p) 0 := by
                classical
                have hsum_coe : ∀ (g : Fin s → ℝ) (t : Finset (Fin s)),
                    ((∑ i ∈ t, g i : ℝ) : EReal) = ∑ i ∈ t, (g i : EReal) := by
                  intro g t
                  induction t using Finset.induction_on with
                  | empty => simp
                  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
                have hf0bot : ∀ x, f0 x ≠ ⊥ := hf0.2
                have hfibot : ∀ i x, fi i x ≠ ⊥ := fun i => (hfi i).2
                have htoR : ∀ g : EReal, ((-η : ℝ) : EReal) ≤ g → -η ≤ g.toReal := by
                  intro g hg
                  induction g using EReal.rec with
                  | bot => exact absurd hg (by simp)
                  | coe r => rw [EReal.toReal_coe]; exact EReal.coe_le_coe_iff.mp hg
                  | top => simp only [EReal.toReal_top]; linarith
                have hterm_ge : ∀ (q : ℝ) (g : EReal), 0 ≤ q → g ≠ ⊥ →
                    (((q * g.toReal : ℝ)) : EReal) ≤ (q : EReal) * g := by
                  intro q g hq hg
                  induction g using EReal.rec with
                  | bot => exact absurd rfl hg
                  | coe r => rw [EReal.toReal_coe, EReal.coe_mul]
                  | top =>
                    simp only [EReal.toReal_top, mul_zero, EReal.coe_zero]
                    exact mul_nonneg (EReal.coe_nonneg.mpr hq) le_top
                have hterm_eq : ∀ (q : ℝ) (g : EReal), g ≠ ⊥ → (q = 0 ∨ g ≠ ⊤) →
                    (q : EReal) * g = ((q * g.toReal : ℝ) : EReal) := by
                  intro q g hg h
                  rcases h with h | h
                  · subst h; simp
                  · rw [EReal.coe_mul, EReal.coe_toReal h hg]
                -- Lemma B
                have hEge : ∀ (q : Fin s → ℝ) (x : Fin n → ℝ), (∀ i, 0 ≤ q i) →
                    (((f0 x).toReal + ∑ i, q i * (fi i x).toReal : ℝ) : EReal) ≤ expObjective f0 fi q x := by
                  intro q x hq
                  unfold expObjective
                  rw [EReal.coe_add, hsum_coe]
                  exact add_le_add (EReal.coe_toReal_le (hf0bot x))
                    (Finset.sum_le_sum fun i _ => hterm_ge _ _ (hq i) (hfibot i x))
                -- Lemma A
                have hEeq : ∀ (q : Fin s → ℝ) (x : Fin n → ℝ), f0 x ≠ ⊤ → (∀ i, q i = 0 ∨ fi i x ≠ ⊤) →
                    expObjective f0 fi q x = (((f0 x).toReal + ∑ i, q i * (fi i x).toReal : ℝ) : EReal) := by
                  intro q x h0 hi
                  unfold expObjective
                  rw [EReal.coe_add, hsum_coe, EReal.coe_toReal h0 (hf0bot x)]
                  congr 1
                  exact Finset.sum_congr rfl fun i _ => hterm_eq _ _ (hfibot i x) (hi i)
                -- Lemma C
                have hEtop : ∀ (q : Fin s → ℝ) (x : Fin n → ℝ), (∀ i, 0 ≤ q i) →
                    expObjective f0 fi q x ≠ ⊤ → f0 x ≠ ⊤ ∧ ∀ i, q i = 0 ∨ fi i x ≠ ⊤ := by
                  intro q x hq hE
                  have hrest : ∀ t : Finset (Fin s), ∑ i ∈ t, (q i : EReal) * fi i x ≠ ⊥ := by
                    intro t
                    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (∑ i ∈ t, q i * (fi i x).toReal)) ?_
                    rw [hsum_coe]
                    exact Finset.sum_le_sum fun i _ => hterm_ge _ _ (hq i) (hfibot i x)
                  constructor
                  · intro h0
                    apply hE
                    unfold expObjective
                    rw [h0, EReal.top_add_of_ne_bot (hrest _)]
                  · intro i
                    by_contra hc
                    rw [not_or, not_not] at hc
                    apply hE
                    have qpos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm hc.1)
                    unfold expObjective
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc.2, EReal.coe_mul_top_of_pos qpos,
                      EReal.top_add_of_ne_bot (hrest _), EReal.add_top_of_ne_bot (hf0bot x)]
                have hp0 : ∀ i, 0 ≤ p i := hp.1
                have hp1 : ∑ i, p i = 1 := hp.2
                have hF0 : ∀ (θ : ℝ) (x : Fin n → ℝ),
                    l1Rockafellian f0 fi p θ (0, x) = expObjective f0 fi p x := by
                  intro θ x
                  simp [l1Rockafellian, hp]
                set V0 : EReal := ⨅ x, expObjective f0 fi p x with hV0def
                have hV0le : ∀ x, V0 ≤ expObjective f0 fi p x := fun x => iInf_le _ x
                have hV0top : V0 ≠ ⊤ := by
                  refine ne_top_of_le_ne_top ?_ (hV0le xbar)
                  rw [hEeq p xbar hxbar0.ne fun i => Or.inr (hxbar i).ne]
                  exact EReal.coe_ne_top _
                have hV0lb : (((-2 * η) : ℝ) : EReal) ≤ V0 := by
                  refine le_iInf fun x => le_trans ?_ (hEge p x hp0)
                  rw [EReal.coe_le_coe_iff]
                  have h1 := htoR _ (hlow0 x)
                  have h2 : ∑ i, p i * (-η) ≤ ∑ i, p i * (fi i x).toReal :=
                    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htoR _ (hlow i x)) (hp0 i)
                  rw [← Finset.sum_mul, hp1] at h2
                  linarith
                have hV0bot : V0 ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hV0lb
                set Vr : ℝ := V0.toReal with hVrdef
                have hV0eq : V0 = (Vr : EReal) := (EReal.coe_toReal hV0top hV0bot).symm
                have hVr : -2 * η ≤ Vr := by
                  have := hV0lb; rw [hV0eq, EReal.coe_le_coe_iff] at this; exact this
                have hne : Nonempty (Fin s) := by
                  rcases isEmpty_or_nonempty (Fin s) with h | h
                  · exfalso; simp [Finset.univ_eq_empty] at hp1
                  · exact h
                obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i => if 0 < p i then p i else 1)
                set c : ℝ := if 0 < p i0 then p i0 else 1 with hcdef
                have hcpos : 0 < c := by
                  rw [hcdef]; split_ifs with h
                  · exact h
                  · exact one_pos
                have hcle : ∀ i, 0 < p i → c ≤ p i := by
                  intro i hi
                  have := hi0 i
                  simp only [hi, if_true] at this
                  exact this
                set θ0 : ℝ := (Vr + 2 * η) / c + 1 with hθ0def
                have hθ0 : 0 ≤ θ0 := by
                  have : 0 ≤ (Vr + 2 * η) / c := div_nonneg (by linarith) hcpos.le
                  linarith
                -- key bound
                have hkey : ∀ θ : ℝ, θ0 ≤ θ → ∀ (u : Fin s → ℝ) (x : Fin n → ℝ),
                    ((Vr + ∑ i, |u i| : ℝ) : EReal) ≤ l1Rockafellian f0 fi p θ (u, x) := by
                  intro θ hθ u x
                  by_cases hq : p + u ∈ stdSimplex ℝ (Fin s)
                  swap
                  · simp [l1Rockafellian, hq]
                  simp only [l1Rockafellian, if_pos hq]
                  have hq0 : ∀ i, 0 ≤ (p + u) i := hq.1
                  have hq1 : ∑ i, (p + u) i = 1 := hq.2
                  by_cases hE : expObjective f0 fi (p + u) x = ⊤
                  · rw [hE, EReal.top_add_coe]; exact le_top
                  obtain ⟨h0top, hitop⟩ := hEtop (p + u) x hq0 hE
                  rw [hEeq (p + u) x h0top hitop, ← EReal.coe_add, EReal.coe_le_coe_iff]
                  set L : ℝ := ∑ i, |u i| with hLdef
                  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
                  have huL : ∀ i, |u i| ≤ L := fun i =>
                    Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)
                  set a0 : ℝ := (f0 x).toReal with ha0def
                  have ha0 : -η ≤ a0 := htoR _ (hlow0 x)
                  have hai : ∀ i, -η ≤ (fi i x).toReal := fun i => htoR _ (hlow i x)
                  have hQ : -η ≤ ∑ i, (p + u) i * (fi i x).toReal := by
                    have h2 : ∑ i, (p + u) i * (-η) ≤ ∑ i, (p + u) i * (fi i x).toReal :=
                      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hai i) (hq0 i)
                    rw [← Finset.sum_mul, hq1] at h2
                    linarith
                  have hθL : θ0 * L ≤ θ * L := mul_le_mul_of_nonneg_right hθ hL0
                  have hθ0L : θ0 * L = (Vr + 2 * η) * (L / c) + L := by
                    rw [hθ0def]; field_simp
                  by_cases hLc : L < c
                  · have hpq : ∀ i, p i = 0 ∨ fi i x ≠ ⊤ := by
                      intro i
                      rcases (hp0 i).eq_or_lt with h | h
                      · exact Or.inl h.symm
                      · right
                        rcases hitop i with h' | h'
                        · exfalso
                          have h1 := hcle i h
                          have h2 := huL i
                          have h3 := neg_abs_le (u i)
                          have : (p + u) i = p i + u i := rfl
                          linarith
                        · exact h'
                    have hV : Vr ≤ a0 + ∑ i, p i * (fi i x).toReal := by
                      have := hV0le x
                      rw [hV0eq, hEeq p x h0top hpq, EReal.coe_le_coe_iff] at this
                      exact this
                    set t : ℝ := L / c with htdef
                    have ht0 : 0 ≤ t := div_nonneg hL0 hcpos.le
                    have ht1 : t < 1 := by rw [htdef, div_lt_one hcpos]; exact hLc
                    have htc : t * c = L := by rw [htdef]; field_simp
                    have hw : ∀ i, 0 ≤ (p + u) i - (1 - t) * p i := by
                      intro i
                      have : (p + u) i = p i + u i := rfl
                      rcases (hp0 i).eq_or_lt with h | h
                      · rw [← h]; have := hq0 i; linarith
                      · have h1 := hcle i h
                        have h2 := huL i
                        have h3 := neg_abs_le (u i)
                        have h4 : t * c ≤ t * p i := mul_le_mul_of_nonneg_left h1 ht0
                        nlinarith
                    have h1 : ∑ i, ((p + u) i - (1 - t) * p i) * (-η) ≤
                        ∑ i, ((p + u) i - (1 - t) * p i) * (fi i x).toReal :=
                      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hai i) (hw i)
                    have h2 : ∑ i, ((p + u) i - (1 - t) * p i) * (fi i x).toReal =
                        ∑ i, (p + u) i * (fi i x).toReal - (1 - t) * ∑ i, p i * (fi i x).toReal := by
                      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring
                    have h3 : ∑ i, ((p + u) i - (1 - t) * p i) * (-η) = -η * t := by
                      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, hp1]; ring
                    rw [h2, h3] at h1
                    have h4 : 0 ≤ (1 - t) * (a0 + ∑ i, p i * (fi i x).toReal - Vr) :=
                      mul_nonneg (by linarith) (by linarith)
                    have h5 : 0 ≤ t * (a0 + η) := mul_nonneg ht0 (by linarith)
                    nlinarith
                  · push Not at hLc
                    have h1 : (Vr + 2 * η) * 1 ≤ (Vr + 2 * η) * (L / c) :=
                      mul_le_mul_of_nonneg_left ((one_le_div hcpos).mpr hLc) (by linarith)
                    nlinarith
                have hexact : ∀ θ : ℝ, θ0 ≤ θ →
                    IsStrictlyExact (l1Rockafellian f0 fi p θ) (expObjective f0 fi p) 0 := by
                  intro θ hθ
                  refine ⟨hF0 θ, fun u hu => ?_⟩
                  have hmin0 : RockafellianRelax.minValue (l1Rockafellian f0 fi p θ) 0 = V0 := by
                    simp only [RockafellianRelax.minValue, hF0]; rfl
                  rw [hmin0, zero_dotProduct, EReal.coe_zero, add_zero, hV0eq]
                  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
                  have hLpos : 0 < ∑ i, |u i| :=
                    lt_of_lt_of_le (abs_pos.mpr hi)
                      (Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg (u j))
                        (Finset.mem_univ i))
                  calc (Vr : EReal) < ((Vr + ∑ i, |u i| : ℝ) : EReal) := by
                        rw [EReal.coe_lt_coe_iff]; linarith
                    _ ≤ _ := le_iInf fun x => hkey θ hθ u x
                have hlsc_lim : ∀ (g : (Fin n → ℝ) → EReal), LowerSemicontinuous g →
                    ∀ (xs : ℕ → Fin n → ℝ) (x : Fin n → ℝ), Tendsto xs atTop (𝓝 x) →
                      g x ≤ liminf (fun ν => g (xs ν)) atTop := by
                  intro g hg xs x hx
                  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
                  exact le_liminf_of_le (by isBoundedDefault) ((hx.eventually (hg x y hy)).mono fun ν h => h.le)
                have hterm_lim : ∀ (g : (Fin n → ℝ) → EReal), LowerSemicontinuous g →
                    (∀ x, ((-η : ℝ) : EReal) ≤ g x) → ∀ (a : ℕ → ℝ) (A : ℝ) (xs : ℕ → Fin n → ℝ)
                    (x : Fin n → ℝ), (∀ ν, 0 ≤ a ν) → Tendsto a atTop (𝓝 A) → Tendsto xs atTop (𝓝 x) →
                      (A : EReal) * g x ≤ liminf (fun ν => (a ν : EReal) * g (xs ν)) atTop := by
                  intro g hg hgl a A xs x ha hA hx
                  have hA0 : 0 ≤ A := ge_of_tendsto' hA ha
                  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
                  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, (r : EReal) < g x ∧ y < ((A * r : ℝ) : EReal) := by
                    rcases hA0.eq_or_lt with h | h
                    · refine ⟨-η - 1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hgl x), ?_⟩
                      rw [← h] at hy ⊢
                      simpa using hy
                    · obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.mp hy
                      refine ⟨t / A, ?_, ?_⟩
                      · by_contra hc
                        rw [not_lt] at hc
                        have : (A : EReal) * g x ≤ (A : EReal) * ((t / A : ℝ) : EReal) :=
                          mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.mpr hA0)
                        rw [← EReal.coe_mul, mul_div_cancel₀ t h.ne'] at this
                        exact absurd (lt_of_lt_of_le ht2 this) (lt_irrefl _)
                      · rwa [mul_div_cancel₀ t h.ne']
                  have e1 : ∀ᶠ ν in atTop, (r : EReal) < g (xs ν) := hx.eventually (hg x r hr1)
                  have e2 : ∀ᶠ ν in atTop, y < ((a ν * r : ℝ) : EReal) :=
                    ((continuous_coe_real_ereal.tendsto _).comp (hA.mul_const r)).eventually_const_lt hr2
                  refine le_liminf_of_le (by isBoundedDefault) ((e1.and e2).mono fun ν h => ?_)
                  calc y ≤ ((a ν * r : ℝ) : EReal) := h.2.le
                    _ = (a ν : EReal) * (r : EReal) := EReal.coe_mul _ _
                    _ ≤ (a ν : EReal) * g (xs ν) :=
                        mul_le_mul_of_nonneg_left h.1.le (EReal.coe_nonneg.mpr (ha ν))
                have hsumlim : ∀ (B : Fin s → ℕ → EReal) (t : Finset (Fin s)),
                    ∑ i ∈ t, liminf (B i) atTop ≤ liminf (fun ν => ∑ i ∈ t, B i ν) atTop := by
                  intro B t
                  induction t using Finset.induction_on with
                  | empty => simp
                  | insert a t ha ih =>
                    rw [Finset.sum_insert ha]
                    simp_rw [Finset.sum_insert ha]
                    calc liminf (B a) atTop + ∑ i ∈ t, liminf (B i) atTop
                        ≤ liminf (B a) atTop + liminf (fun ν => ∑ i ∈ t, B i ν) atTop := add_le_add le_rfl ih
                      _ ≤ liminf (fun ν => B a ν + ∑ i ∈ t, B i ν) atTop :=
                        EReal.le_liminf_add (u := B a) (v := fun ν => ∑ i ∈ t, B i ν)
                have hepi : ∀ θ : ℝ, ∀ pseq : ℕ → Fin s → ℝ, Tendsto pseq atTop (𝓝 p) →
                    PerspEpi.SeqEpiConv (fun ν => l1Rockafellian f0 fi (pseq ν) θ)
                      (l1Rockafellian f0 fi p θ) := by
                  intro θ pseq hpt
                  rintro ⟨u, x⟩
                  constructor
                  · intro zs hzs
                    have hus : Tendsto (fun ν => (zs ν).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hzs
                    have hxs : Tendsto (fun ν => (zs ν).2) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hzs
                    have hqs : Tendsto (fun ν => pseq ν + (zs ν).1) atTop (𝓝 (p + u)) := hpt.add hus
                    by_cases hq : p + u ∈ stdSimplex ℝ (Fin s)
                    swap
                    · have hev : ∀ᶠ ν in atTop, pseq ν + (zs ν).1 ∉ stdSimplex ℝ (Fin s) :=
                        hqs.eventually ((isClosed_stdSimplex ℝ (Fin s)).isOpen_compl.mem_nhds hq)
                      refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun ν hν => ?_)
                      simp only [l1Rockafellian, if_neg hν]
                      exact le_top
                    have hle : ∀ ν, f0 (zs ν).2 + ∑ i, ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2
                        + ((θ * ∑ i, |(zs ν).1 i| : ℝ) : EReal) ≤ l1Rockafellian f0 fi (pseq ν) θ (zs ν) := by
                      intro ν
                      simp only [l1Rockafellian]
                      split_ifs with h
                      · apply le_of_eq
                        unfold expObjective
                        congr 2
                        exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (show (0:ℝ) ≤ pseq ν i + (zs ν).1 i from h.1 i)]; rfl
                      · exact le_top
                    refine le_trans ?_ (liminf_le_liminf (Eventually.of_forall hle))
                    simp only [l1Rockafellian, if_pos hq]
                    unfold expObjective
                    have hA := hlsc_lim f0 hf0lsc _ x hxs
                    have hB : ∀ i, ((p + u) i : EReal) * fi i x ≤ liminf (fun ν =>
                        ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2) atTop := by
                      intro i
                      have hqi : Tendsto (fun ν => pseq ν i + (zs ν).1 i) atTop (𝓝 ((p + u) i)) :=
                        ((continuous_apply i).tendsto _).comp hqs
                      have hm := hqi.max (tendsto_const_nhds (x := (0 : ℝ)))
                      rw [max_eq_left (hq.1 i)] at hm
                      exact hterm_lim (fi i) (hfilsc i) (hlow i) _ _ _ x (fun ν => le_max_right _ _) hm hxs
                    have hCt : Tendsto (fun ν => ((θ * ∑ i, |(zs ν).1 i| : ℝ) : EReal)) atTop
                        (𝓝 ((θ * ∑ i, |u i| : ℝ) : EReal)) :=
                      (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.mul
                        (tendsto_finsetSum _ fun i _ => (((continuous_apply i).tendsto u).comp hus).abs))
                    have hC := hCt.liminf_eq
                    calc f0 x + ∑ i, ((p + u) i : EReal) * fi i x + ((θ * ∑ i, |u i| : ℝ) : EReal)
                        ≤ liminf (fun ν => f0 (zs ν).2) atTop + ∑ i, liminf (fun ν =>
                            ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2) atTop
                            + liminf (fun ν => ((θ * ∑ i, |(zs ν).1 i| : ℝ) : EReal)) atTop :=
                          add_le_add (add_le_add hA (Finset.sum_le_sum fun i _ => hB i)) hC.ge
                      _ ≤ liminf (fun ν => f0 (zs ν).2) atTop + liminf (fun ν => ∑ i,
                            ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2) atTop
                            + liminf (fun ν => ((θ * ∑ i, |(zs ν).1 i| : ℝ) : EReal)) atTop :=
                          add_le_add (add_le_add le_rfl (hsumlim (fun i ν =>
                            ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2) _)) le_rfl
                      _ ≤ liminf (fun ν => f0 (zs ν).2 + ∑ i,
                            ((max (pseq ν i + (zs ν).1 i) 0 : ℝ) : EReal) * fi i (zs ν).2) atTop
                            + liminf (fun ν => ((θ * ∑ i, |(zs ν).1 i| : ℝ) : EReal)) atTop :=
                          add_le_add EReal.le_liminf_add le_rfl
                      _ ≤ _ := EReal.le_liminf_add
                  · by_cases hq : p + u ∈ stdSimplex ℝ (Fin s)
                    swap
                    · refine ⟨fun _ => (u, x), tendsto_const_nhds, ?_⟩
                      simp only [l1Rockafellian, if_neg hq]
                      exact le_top
                    refine ⟨fun ν => (p + u - pseq ν, x), ?_, ?_⟩
                    · have h1 : Tendsto (fun ν => p + u - pseq ν) atTop (𝓝 (p + u - p)) :=
                        tendsto_const_nhds.sub hpt
                      rw [add_sub_cancel_left] at h1
                      exact h1.prodMk_nhds tendsto_const_nhds
                    · have heq : (fun ν => l1Rockafellian f0 fi (pseq ν) θ (p + u - pseq ν, x)) =
                          fun ν => expObjective f0 fi (p + u) x
                            + ((θ * ∑ i, |(p + u - pseq ν) i| : ℝ) : EReal) := by
                        funext ν
                        have : pseq ν + (p + u - pseq ν) = p + u := by abel
                        simp only [l1Rockafellian, this, if_pos hq]
                      have hrt : Tendsto (fun ν => θ * ∑ i, |(p + u - pseq ν) i|) atTop
                          (𝓝 (θ * ∑ i, |u i|)) := by
                        have h1 : Tendsto (fun ν => p + u - pseq ν) atTop (𝓝 (p + u - p)) :=
                          tendsto_const_nhds.sub hpt
                        rw [add_sub_cancel_left] at h1
                        exact tendsto_const_nhds.mul
                          (tendsto_finsetSum _ fun i _ => (((continuous_apply i).tendsto u).comp h1).abs)
                      have hT : Tendsto (fun ν => expObjective f0 fi (p + u) x
                            + ((θ * ∑ i, |(p + u - pseq ν) i| : ℝ) : EReal)) atTop
                          (𝓝 (expObjective f0 fi (p + u) x + ((θ * ∑ i, |u i| : ℝ) : EReal))) := by
                        have hc := EReal.continuousAt_add
                          (p := (expObjective f0 fi (p + u) x, ((θ * ∑ i, |u i| : ℝ) : EReal)))
                          (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
                        exact hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds
                          ((continuous_coe_real_ereal.tendsto _).comp hrt))
                      rw [heq, hT.limsup_eq]
                      simp only [l1Rockafellian, if_pos hq]
                      exact le_rfl
                refine ⟨θ0, hθ0, fun θ hθ => ⟨hexact θ hθ, fun pseq hpseq hconv => ?_⟩⟩
                have hpt : Tendsto pseq atTop (𝓝 p) := by
                  have h1 : Tendsto (fun ν => (WithLp.toLp 2 (pseq ν - p) : EuclideanSpace ℝ (Fin s))) atTop
                      (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hconv
                  have h2 := ((PiLp.continuous_ofLp 2 (fun _ : Fin s => ℝ)).tendsto 0).comp h1
                  simp only [Function.comp_def, WithLp.ofLp_toLp, WithLp.ofLp_zero] at h2
                  exact tendsto_sub_nhds_zero_iff.mp h2
                exact ⟨hepi θ pseq hpt, ⟨_, hexact θ hθ, hepi θ pseq hpt⟩⟩
