-- Prove2me | solution 1 for CombOpt.Circulation.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T03:52:04.329156+00:00
-- url     : https://prove2.me/submissions/4971b78e-af23-4c84-9f13-359fa8a01816

import Definitions.hex_19.hex_58.Def_CombOpt_Circulation_IsMaximumFlow
import Definitions.hex_0b.hex_24.Def_CombOpt_Circulation_delta

open CombOpt.Circulation
open scoped ENNReal

private theorem excess_affine {V E : Type*} [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (x y : E → ℝ) (t : ℝ) (v : V) :
    excess G (fun e => x e + t * y e) v = excess G x v + t * excess G y v := by
  simp only [excess, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem excess_single {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiDigraph V E) (e₀ : E) (v : V) :
    excess G (fun e => if e = e₀ then (1 : ℝ) else 0) v =
      (if v = G.head e₀ then (1 : ℝ) else 0) - (if v = G.tail e₀ then 1 else 0) := by
  simp [excess, eq_comm]

private theorem cut_balance {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (x : E → ℝ) (R : Finset V) :
    ∑ v ∈ Rᶜ, excess G x v = (∑ e ∈ delta G R, x e) - ∑ e ∈ delta G Rᶜ, x e := by
  classical
  simp only [excess, Finset.sum_sub_distrib, Finset.sum_filter, delta]
  rw [Finset.sum_comm, Finset.sum_comm (s := Rᶜ)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.sum_ite_eq, Finset.mem_compl]
  by_cases ht : G.tail e ∈ R <;> by_cases hh : G.head e ∈ R <;> simp [ht, hh]

private theorem solution_small_step {V E : Type*} [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (u : E → ℝ≥0∞) {r s : V} {x y : E → ℝ}
    (hx : IsFeasibleFlow G u r s x)
    (hpos : ∀ e, 0 < y e → (x e : EReal) < (u e : EReal))
    (hneg : ∀ e, y e < 0 → 0 < x e) :
    ∃ t : ℝ, 0 < t ∧ ∀ e, 0 ≤ x e + t * y e ∧ ((x e + t * y e : ℝ) : EReal) ≤ u e := by
  classical
  have localBound (e : E) : ∃ a : ℝ, 0 < a ∧ ∀ t, 0 ≤ t → t ≤ a →
      0 ≤ x e + t * y e ∧ ((x e + t * y e : ℝ) : EReal) ≤ u e := by
    by_cases hy : 0 < y e
    · by_cases hu : u e = ∞
      · exact ⟨1, zero_lt_one, fun t ht _ =>
          ⟨add_nonneg (hx.2 e).1 (mul_nonneg ht hy.le), by simp [hu]⟩⟩
      · have hg : x e < (u e).toReal := by
          have := hpos e hy
          rwa [← EReal.coe_ennreal_toReal hu, EReal.coe_lt_coe_iff] at this
        refine ⟨((u e).toReal - x e) / y e, div_pos (sub_pos.mpr hg) hy, ?_⟩
        intro t ht hta
        refine ⟨add_nonneg (hx.2 e).1 (mul_nonneg ht hy.le), ?_⟩
        rw [← EReal.coe_ennreal_toReal hu, EReal.coe_le_coe_iff]
        have := (le_div_iff₀ hy).mp hta
        linarith
    · have hyn : y e ≤ 0 := le_of_not_gt hy
      have hcap (t : ℝ) (ht : 0 ≤ t) : ((x e + t * y e : ℝ) : EReal) ≤ u e :=
        (EReal.coe_le_coe_iff.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos ht hyn])).trans
          (hx.2 e).2
      rcases hyn.lt_or_eq with hl | he
      · refine ⟨x e / (-y e), div_pos (hneg e hl) (neg_pos.mpr hl), ?_⟩
        intro t ht ht'
        have := (le_div_iff₀ (neg_pos.mpr hl)).mp ht'
        exact ⟨by linarith, hcap t ht⟩
      · exact ⟨1, zero_lt_one, fun t ht _ => ⟨by simpa [he] using (hx.2 e).1, hcap t ht⟩⟩
  choose a ha using localBound
  by_cases hempty : IsEmpty E
  · exact ⟨1, zero_lt_one, fun e => (hempty.false e).elim⟩
  · have hn : Nonempty E := not_isEmpty_iff.mp hempty
    obtain ⟨e₀, _, he₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    exact ⟨a e₀, (ha e₀).1, fun e => (ha e).2 _ (ha e₀).1.le (he₀ e (Finset.mem_univ _))⟩

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiDigraph V E) (u : E → ℝ≥0∞) {r s : V} (hrs : r ≠ s)
    (hmax : ∃ x, IsMaximumFlow G u r s x) :
    ∃ c : EReal,
      IsGreatest {c | ∃ x, IsFeasibleFlow G u r s x ∧ c = (excess G x s : EReal)} c ∧
      IsLeast {c | ∃ R : Finset V, r ∈ R ∧ s ∉ R ∧ c = ((∑ e ∈ delta G R, u e : ℝ≥0∞) : EReal)} c := by
  classical
  obtain ⟨x, hx, hmax⟩ := hmax
  let Reach (w : V) : Prop := ∃ y : E → ℝ,
    (∀ v, excess G y v = (if v = w then 1 else 0) - (if v = r then 1 else 0)) ∧
    (∀ e, 0 < y e → (x e : EReal) < (u e : EReal)) ∧
    (∀ e, y e < 0 → 0 < x e)
  have hr : Reach r := ⟨fun _ => 0, fun v => by simp [excess], by simp, by simp⟩
  have hs : ¬ Reach s := by
    rintro ⟨y, hy, hpos, hneg⟩
    obtain ⟨t, ht, hb⟩ := solution_small_step G u hx hpos hneg
    let x' : E → ℝ := fun e => x e + t * y e
    have hfinite : IsFeasibleFlow G u r s x' := by
      refine ⟨fun v hv1 hv2 => ?_, hb⟩
      change excess G (fun e => x e + t * y e) v = 0
      rw [excess_affine, hx.1 v hv1 hv2, hy]
      simp [hv1, hv2]
    have hh := hmax x' hfinite
    change excess G (fun e => x e + t * y e) s ≤ excess G x s at hh
    rw [excess_affine, hy] at hh
    simp [hrs.symm] at hh
    linarith
  have extend (e₀ : E) (ε : ℝ) (v w : V)
      (hv : Reach v)
      (hnet : ∀ z, ε * ((if z = G.head e₀ then 1 else 0) - (if z = G.tail e₀ then 1 else 0)) =
        (if z = w then 1 else 0) - (if z = v then 1 else 0))
      (hf : 0 < ε → (x e₀ : EReal) < (u e₀ : EReal)) (hb : ε < 0 → 0 < x e₀) : Reach w := by
    obtain ⟨y, hy, hp, hn⟩ := hv
    refine ⟨fun e => y e + ε * (if e = e₀ then 1 else 0), fun z => ?_, ?_, ?_⟩
    · rw [excess_affine, hy, excess_single, hnet]
      ring
    · intro e h
      by_cases he : e = e₀
      · subst e
        have h' : 0 < y e₀ + ε := by simpa using h
        by_cases hh : 0 < y e₀
        · exact hp _ hh
        · exact hf (by linarith)
      · exact hp e (by simpa [he] using h)
    · intro e h
      by_cases he : e = e₀
      · subst e
        have h' : y e₀ + ε < 0 := by simpa using h
        by_cases hh : y e₀ < 0
        · exact hn _ hh
        · exact hb (by linarith)
      · exact hn e (by simpa [he] using h)
  let R : Finset V := Finset.univ.filter Reach
  have hR (v : V) : v ∈ R ↔ Reach v := by simp [R]
  have hrR : r ∈ R := (hR _).2 hr
  have hsR : s ∉ R := fun h => hs ((hR _).1 h)
  have sat (e : E) (he : e ∈ delta G R) : (x e : EReal) = (u e : EReal) := by
    have hends : G.tail e ∈ R ∧ G.head e ∉ R := by simpa [delta] using he
    apply le_antisymm (hx.2 e).2
    by_contra! hlt
    exact hends.2 ((hR _).2 (extend e 1 _ _ ((hR _).1 hends.1) (by simp)
      (fun _ => hlt) (by norm_num)))
  have zero_back (e : E) (he : e ∈ delta G Rᶜ) : x e = 0 := by
    have hends : G.tail e ∉ R ∧ G.head e ∈ R := by simpa [delta] using he
    apply le_antisymm _ (hx.2 e).1
    by_contra! hlt
    exact hends.1 ((hR _).2 (extend e (-1) _ _ ((hR _).1 hends.2) (by intro; ring)
      (by norm_num) (fun _ => hlt)))
  have balance (Q : Finset V) (hrQ : r ∈ Q) (hsQ : s ∉ Q) :
      excess G x s = (∑ e ∈ delta G Q, x e) - ∑ e ∈ delta G Qᶜ, x e := by
    rw [← cut_balance]
    have hs' : s ∈ Qᶜ := Finset.mem_compl.mpr hsQ
    rw [Finset.sum_eq_single_of_mem s hs']
    intro v hv hvs
    exact hx.1 v (fun h => (Finset.mem_compl.mp hv) (h ▸ hrQ)) hvs
  have cap_bound (Q : Finset V) : ((∑ e ∈ delta G Q, x e : ℝ) : EReal) ≤
      ((∑ e ∈ delta G Q, u e : ℝ≥0∞) : EReal) := by
    have hxsum : 0 ≤ ∑ e ∈ delta G Q, x e := Finset.sum_nonneg fun e _ => (hx.2 e).1
    have hf (e : E) : ENNReal.ofReal (x e) ≤ u e := by
      apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
      rw [EReal.coe_ennreal_ofReal, max_eq_left (hx.2 e).1]
      exact (hx.2 e).2
    have hh := EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (Finset.sum_le_sum (s := delta G Q) (fun e _ => hf e))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun e _ => (hx.2 e).1), EReal.coe_ennreal_ofReal,
      max_eq_left hxsum] at hh
  have cap_eq : ((∑ e ∈ delta G R, x e : ℝ) : EReal) =
      ((∑ e ∈ delta G R, u e : ℝ≥0∞) : EReal) := by
    have hsum : 0 ≤ ∑ e ∈ delta G R, x e := Finset.sum_nonneg fun e _ => (hx.2 e).1
    have hf (e : E) (he : e ∈ delta G R) : ENNReal.ofReal (x e) = u e := by
      apply EReal.coe_ennreal_strictMono.injective
      rw [EReal.coe_ennreal_ofReal, max_eq_left (hx.2 e).1]
      exact sat e he
    have hh := congrArg (fun z : ℝ≥0∞ => (z : EReal)) (Finset.sum_congr rfl hf)
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun e _ => (hx.2 e).1), EReal.coe_ennreal_ofReal,
      max_eq_left hsum] at hh
  refine ⟨(excess G x s : EReal), ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmax y hy)
  · refine ⟨R, hrR, hsR, ?_⟩
    have hz : ∑ e ∈ delta G Rᶜ, x e = 0 := Finset.sum_eq_zero zero_back
    rw [balance R hrR hsR, hz, sub_zero, cap_eq]
  · rintro _ ⟨Q, hrQ, hsQ, rfl⟩
    have hn : 0 ≤ ∑ e ∈ delta G Qᶜ, x e := Finset.sum_nonneg fun e _ => (hx.2 e).1
    rw [balance Q hrQ hsQ]
    exact (EReal.coe_le_coe_iff.mpr (sub_le_self _ hn)).trans (cap_bound Q)
