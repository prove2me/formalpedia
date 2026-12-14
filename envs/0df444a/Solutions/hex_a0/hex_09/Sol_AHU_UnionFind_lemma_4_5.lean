-- Prove2me | solution 1 for AHU.UnionFind.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T15:52:56.811189+00:00
-- url     : https://prove2.me/submissions/5af3f5c6-8c57-42cc-86da-47c0f0011cfc

import Mathlib
import Definitions.hex_33.hex_d4.Def_AHU_UnionFind_DFunction

open AHU.UnionFind

namespace SolLemma45

/-! ### General `anc`, `pf`, `pfFold`, `PFSeq` lemmas -/

lemma anc_add {V : Type*} (f : V → Option V) (v : V) (a b : ℕ) :
    anc f v (a + b) = (anc f v a).bind (fun u => anc f u b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, anc]
    cases anc f v a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [anc, ih]
    cases anc f v a with
    | none => rfl
    | some u => rfl

lemma anc_none_of_none {V : Type*} {f : V → Option V} {v : V} {a : ℕ}
    (h : anc f v a = none) (b : ℕ) : anc f v (a + b) = none := by
  rw [anc_add, h]; rfl

lemma anc_some_of_le {V : Type*} {f : V → Option V} {v : V} {a b : ℕ}
    (hab : a ≤ b) (hb : (anc f v b).isSome) : (anc f v a).isSome := by
  cases ha : anc f v a with
  | some _ => rfl
  | none =>
    have h1 := anc_none_of_none ha (b - a)
    have : a + (b - a) = b := Nat.add_sub_of_le hab
    rw [this] at h1
    rw [h1] at hb; simp at hb

lemma anc_eq_some_unique {V : Type*} {f : V → Option V} {v r : V} (hfr : f r = none)
    {a b : ℕ} (ha : anc f v a = some r) (hb : anc f v b = some r) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have h1 : anc f v (a + 1) = none := by simp [anc, ha, hfr]
    have h2 := anc_none_of_none h1 (b - (a + 1))
    have : a + 1 + (b - (a + 1)) = b := by omega
    rw [this, hb] at h2; simp at h2
  · exact heq
  · exfalso
    have h1 : anc f v (b + 1) = none := by simp [anc, hb, hfr]
    have h2 := anc_none_of_none h1 (a - (b + 1))
    have : b + 1 + (a - (b + 1)) = a := by omega
    rw [this, ha] at h2; simp at h2

lemma isDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsDesc f u v) (h2 : IsDesc f v w) : IsDesc f u w := by
  rcases h1 with ⟨d1, h1⟩
  rcases h2 with ⟨d2, h2⟩
  exact ⟨d1 + d2, by rw [anc_add, h1]; exact h2⟩

lemma isProperDesc_of_desc_proper {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsDesc f u v) (h2 : IsProperDesc f v w) : IsProperDesc f u w := by
  rcases h1 with ⟨d1, h1⟩
  rcases h2 with ⟨d2, hd2, h2⟩
  exact ⟨d1 + d2, by omega, by rw [anc_add, h1]; exact h2⟩

lemma isProperDesc_of_proper_desc {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsProperDesc f u v) (h2 : IsDesc f v w) : IsProperDesc f u w := by
  rcases h1 with ⟨d1, hd1, h1⟩
  rcases h2 with ⟨d2, h2⟩
  exact ⟨d1 + d2, by omega, by rw [anc_add, h1]; exact h2⟩

lemma not_isProperDesc_self_of_reach_root {V : Type*} {f : V → Option V} {r : V}
    (hfr : f r = none) (hreach : ∀ v : V, IsDesc f v r) (x : V) :
    ¬ IsProperDesc f x x := by
  rintro ⟨d, hd, hxd⟩
  have hmul : ∀ q : ℕ, anc f x (q * d) = some x := by
    intro q; induction q with
    | zero => simp [anc]
    | succ q ih =>
      rw [Nat.succ_mul, anc_add, ih]; exact hxd
  rcases hreach x with ⟨e, he⟩
  have h1 : anc f x (e + 1) = none := by simp [anc, he, hfr]
  have h2 := anc_none_of_none h1 ((e + 1) * d - (e + 1))
  have hle : e + 1 ≤ (e + 1) * d := Nat.le_mul_of_pos_right (e + 1) hd
  have hsum : e + 1 + ((e + 1) * d - (e + 1)) = (e + 1) * d := Nat.add_sub_of_le hle
  rw [hsum, hmul (e + 1)] at h2
  simp at h2

lemma pf_one {V : Type*} (f : V → Option V) (v : V) : pf f v 1 = f := by
  funext x
  simp only [pf]
  split_ifs with h
  · rcases h with ⟨j, hj, _⟩; omega
  · rfl

lemma pf_step_isProperDesc {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : pf f v L x = some y) : IsProperDesc f x y := by
  simp only [pf] at h
  split_ifs at h with hcond
  · rcases hcond with ⟨j, hj, hxj⟩
    refine ⟨L - j, by omega, ?_⟩
    have hadd := anc_add f v j (L - j)
    have hsum : j + (L - j) = L := by omega
    rw [hsum, hxj] at hadd
    simpa [h] using hadd.symm
  · exact ⟨1, by omega, h⟩

lemma isDesc_of_pf {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : IsDesc (pf f v L) x y) : IsDesc f x y := by
  rcases h with ⟨d, hd⟩
  induction d generalizing x with
  | zero =>
    simp only [anc, Option.some.injEq] at hd
    subst hd; exact ⟨0, rfl⟩
  | succ d ih =>
    have h1 : anc (pf f v L) x (1 + d) = some y := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hfx : pf f v L x with
    | none => simp [anc, hfx] at h1
    | some z =>
      simp [anc, hfx] at h1
      have hstep := pf_step_isProperDesc hfx
      exact isDesc_trans ⟨hstep.choose, hstep.choose_spec.2⟩ (ih h1)

lemma isProperDesc_of_pf {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : IsProperDesc (pf f v L) x y) : IsProperDesc f x y := by
  rcases h with ⟨d, hd, hanc⟩
  cases d with
  | zero => omega
  | succ d =>
    have h1 : anc (pf f v L) x (1 + d) = some y := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hfx : pf f v L x with
    | none => simp [anc, hfx] at h1
    | some z =>
      simp [anc, hfx] at h1
      exact isProperDesc_of_proper_desc (pf_step_isProperDesc hfx) (isDesc_of_pf ⟨d, h1⟩)

lemma pf_root_none {V : Type*} {f : V → Option V} {v r : V} {L : ℕ}
    (hfr : f r = none) (hL : (anc f v L).isSome) : pf f v L r = none := by
  simp only [pf]
  split_ifs with hcond
  · exfalso
    rcases hcond with ⟨j, hj, hjr⟩
    have h1 : anc f v (j + 1) = none := by simp [anc, hjr, hfr]
    have h2 := anc_none_of_none h1 (L - (j + 1))
    have hsum : j + 1 + (L - (j + 1)) = L := by omega
    rw [hsum] at h2
    rw [h2] at hL; simp at hL
  · exact hfr

lemma isDesc_pf_root {V : Type*} {f : V → Option V} {v r : V} {L : ℕ}
    (hfr : f r = none) (hL : (anc f v L).isSome) :
    ∀ x : V, IsDesc f x r → IsDesc (pf f v L) x r := by
  intro x ⟨d, hd⟩
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    cases d with
    | zero =>
      simp only [anc, Option.some.injEq] at hd
      subst hd; exact ⟨0, rfl⟩
    | succ d =>
      cases hfx : pf f v L x with
      | none =>
        exfalso
        simp only [pf] at hfx
        split_ifs at hfx with hcond
        · rw [hfx] at hL; simp at hL
        · have h1 : anc f x 1 = none := hfx
          have h2 := anc_none_of_none h1 d
          have : 1 + d = d + 1 := Nat.add_comm 1 d
          rw [this, hd] at h2; simp at h2
      | some z =>
        obtain ⟨e, hepos, he⟩ := pf_step_isProperDesc hfx
        have hle : e ≤ d + 1 := by
          by_contra hgt
          have h1 : anc f x (d + 1 + 1) = none := by
            rw [anc, hd]; exact hfr
          have h2 := anc_none_of_none h1 (e - (d + 2))
          have hsum : d + 1 + 1 + (e - (d + 2)) = e := by omega
          rw [hsum, he] at h2; simp at h2
        have hz : anc f z (d + 1 - e) = some r := by
          have hadd := anc_add f x e (d + 1 - e)
          have hsum : e + (d + 1 - e) = d + 1 := by omega
          rw [hsum, hd, he] at hadd
          simpa using hadd.symm
        have ihz := ih (d + 1 - e) (by omega) z hz
        exact isDesc_trans ⟨1, hfx⟩ ihz

lemma pf_preserves_leaf {V : Type*} {f : V → Option V} {v x : V} {L : ℕ}
    (hL : 0 < L) (hx : IsLeaf f x) : IsLeaf (pf f v L) x := by
  intro w hw
  simp only [pf] at hw
  split_ifs at hw with hcond
  · cases L with
    | zero => omega
    | succ L' =>
      simp only [anc] at hw
      cases hprev : anc f v L' with
      | none => simp [hprev] at hw
      | some u =>
        simp [hprev] at hw
        exact hx u hw
  · exact hx w hw

lemma pf_eq_on_other_leaf {V : Type*} {f : V → Option V} {v x : V} {L : ℕ}
    (hx : IsLeaf f x) (hne : x ≠ v) : pf f v L x = f x := by
  simp only [pf]
  split_ifs with hcond
  · exfalso
    rcases hcond with ⟨j, _, hj⟩
    cases j with
    | zero =>
      simp only [anc, Option.some.injEq] at hj
      exact hne hj.symm
    | succ j' =>
      simp only [anc] at hj
      cases hprev : anc f v j' with
      | none => simp [hprev] at hj
      | some u =>
        simp [hprev] at hj
        exact hx u hj
  · rfl

/-- Fold `pf` along a list of vertices. -/
noncomputable def pfFold {V : Type*} (c : ℕ) : List V → (V → Option V) → (V → Option V)
  | [], f => f
  | v :: rest, f => pfFold c rest (pf f v c)

lemma pfFold_append {V : Type*} (c : ℕ) (l₁ l₂ : List V) (f : V → Option V) :
    pfFold c (l₁ ++ l₂) f = pfFold c l₂ (pfFold c l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons v rest ih => exact ih (pf f v c)

lemma pfSeq_append {V : Type*} (c : ℕ) (l₁ l₂ : List V) (f : V → Option V) :
    PFSeq c (l₁ ++ l₂) f ↔ PFSeq c l₁ f ∧ PFSeq c l₂ (pfFold c l₁ f) := by
  induction l₁ generalizing f with
  | nil => simp [PFSeq, pfFold]
  | cons v rest ih =>
    simp only [List.cons_append, PFSeq, pfFold, ih, and_assoc]

lemma pfFold_isDesc {V : Type*} {c : ℕ} {l : List V} {f : V → Option V} {x y : V}
    (h : IsDesc (pfFold c l f) x y) : IsDesc f x y := by
  induction l generalizing f with
  | nil => exact h
  | cons v rest ih => exact isDesc_of_pf (ih h)

lemma pfFold_isProperDesc {V : Type*} {c : ℕ} {l : List V} {f : V → Option V} {x y : V}
    (h : IsProperDesc (pfFold c l f) x y) : IsProperDesc f x y := by
  induction l generalizing f with
  | nil => exact h
  | cons v rest ih => exact isProperDesc_of_pf (ih h)

lemma pfFold_preserves_reach_root {V : Type*} {c : ℕ} {l : List V} {f : V → Option V} {r : V}
    (hseq : PFSeq c l f) (hfr : f r = none) :
    pfFold c l f r = none ∧ ∀ x : V, IsDesc f x r → IsDesc (pfFold c l f) x r := by
  induction l generalizing f with
  | nil => exact ⟨hfr, fun _ h => h⟩
  | cons v rest ih =>
    rcases hseq with ⟨hv, hrest⟩
    have hfr' := pf_root_none hfr hv
    obtain ⟨h1, h2⟩ := ih hrest hfr'
    exact ⟨h1, fun x hx => h2 x (isDesc_pf_root hfr hv x hx)⟩

lemma pfFold_eq_on_unvisited_leaf {V : Type*} {c : ℕ} (hc : 0 < c) {l : List V}
    {f : V → Option V} {x : V} (hx : IsLeaf f x) (hnot : x ∉ l) :
    IsLeaf (pfFold c l f) x ∧ pfFold c l f x = f x := by
  induction l generalizing f with
  | nil => exact ⟨hx, rfl⟩
  | cons v rest ih =>
    have hne : x ≠ v := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : x ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    have hleaf' := pf_preserves_leaf (v := v) hc hx
    have heq' := pf_eq_on_other_leaf (L := c) hx hne
    obtain ⟨h1, h2⟩ := ih hleaf' hnot'
    exact ⟨h1, h2.trans heq'⟩

/-! ### Local-subtree embedding and closed-subtree lifting of `PFSeq` -/

lemma anc_local_embed {W V : Type*} {ι : W → V} {w₀ : W}
    {f_W : W → Option W} {f : V → Option V}
    (hroot : f_W w₀ = none)
    (heq : ∀ z : W, z ≠ w₀ → f (ι z) = (f_W z).map ι)
    {v : W} {L : ℕ} (hL : (anc f_W v L).isSome) :
    ∀ j ≤ L, anc f (ι v) j = (anc f_W v j).map ι := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjlt : j < L := hj
    have ih' := ih (Nat.le_of_lt hjlt)
    simp only [anc, ih']
    cases hu : anc f_W v j with
    | none => rfl
    | some u =>
      have hne : u ≠ w₀ := by
        intro h; subst h
        have h1 : anc f_W v (j + 1) = none := by simp [anc, hu, hroot]
        have h2 := anc_none_of_none h1 (L - (j + 1))
        have hsum : j + 1 + (L - (j + 1)) = L := by omega
        rw [hsum] at h2; rw [h2] at hL; simp at hL
      simp only [Option.map_some, Option.bind_some]
      exact heq u hne

lemma pf_local_embed {W V : Type*} {ι : W → V} (hι : Function.Injective ι) {w₀ : W}
    {f_W : W → Option W} {f : V → Option V}
    (hroot : f_W w₀ = none)
    (heq : ∀ z : W, z ≠ w₀ → f (ι z) = (f_W z).map ι)
    {v : W} {L : ℕ} (hL : (anc f_W v L).isSome) :
    (anc f (ι v) L).isSome ∧
    (∀ z : W, z ≠ w₀ → pf f (ι v) L (ι z) = (pf f_W v L z).map ι) ∧
    (∀ y : V, (∀ z : W, z ≠ w₀ → y ≠ ι z) → pf f (ι v) L y = f y) := by
  have hanc := anc_local_embed hroot heq hL
  refine ⟨?_, ?_, ?_⟩
  · rw [hanc L (le_refl _)]; simpa using hL
  · intro z hz
    simp only [pf]
    have hiff : (∃ j, j + 1 < L ∧ anc f (ι v) j = some (ι z)) ↔
        (∃ j, j + 1 < L ∧ anc f_W v j = some z) := by
      constructor <;> rintro ⟨j, hj, h⟩
      · refine ⟨j, hj, ?_⟩
        rw [hanc j (by omega)] at h
        cases hu : anc f_W v j with
        | none => simp [hu] at h
        | some u =>
          simp only [hu, Option.map_some, Option.some.injEq] at h
          rw [hι h]
      · refine ⟨j, hj, ?_⟩
        rw [hanc j (by omega), h]; rfl
    by_cases h1 : ∃ j, j + 1 < L ∧ anc f (ι v) j = some (ι z)
    · have h2 := hiff.mp h1
      simp only [h1, h2, ite_true]
      exact hanc L (le_refl _)
    · have h2 : ¬ ∃ j, j + 1 < L ∧ anc f_W v j = some z := fun h => h1 (hiff.mpr h)
      simp only [h1, h2, ite_false]
      exact heq z hz
  · intro y hy
    simp only [pf]
    split_ifs with hcond
    · exfalso
      rcases hcond with ⟨j, hj, h⟩
      rw [hanc j (by omega)] at h
      cases hu : anc f_W v j with
      | none => simp [hu] at h
      | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at h
        have hne : u ≠ w₀ := by
          intro hequ; subst hequ
          have h1 : anc f_W v (j + 1) = none := by simp [anc, hu, hroot]
          have h2 := anc_none_of_none h1 (L - (j + 1))
          have hsum : j + 1 + (L - (j + 1)) = L := by omega
          rw [hsum] at h2; rw [h2] at hL; simp at hL
        exact hy u hne h.symm
    · rfl

lemma pfSeq_local_embed {W V : Type*} {ι : W → V} (hι : Function.Injective ι) {w₀ : W}
    {f_W : W → Option W} {f : V → Option V}
    (hroot : f_W w₀ = none)
    (heq : ∀ z : W, z ≠ w₀ → f (ι z) = (f_W z).map ι)
    {c : ℕ} {l : List W} (hseq : PFSeq c l f_W) :
    PFSeq c (l.map ι) f ∧
    (∀ z : W, z ≠ w₀ → pfFold c (l.map ι) f (ι z) = (pfFold c l f_W z).map ι) ∧
    (∀ y : V, (∀ z : W, z ≠ w₀ → y ≠ ι z) → pfFold c (l.map ι) f y = f y) := by
  induction l generalizing f_W f with
  | nil => exact ⟨trivial, heq, fun _ _ => rfl⟩
  | cons v rest ih =>
    rcases hseq with ⟨hv, hrest⟩
    obtain ⟨hv', heq', hout'⟩ := pf_local_embed hι hroot heq hv
    have hroot' := pf_root_none hroot hv
    obtain ⟨hseq_r, heq_r, hout_r⟩ := ih hroot' heq' hrest
    refine ⟨⟨hv', hseq_r⟩, heq_r, ?_⟩
    intro y hy
    change pfFold c (rest.map ι) (pf f (ι v) c) y = f y
    rw [hout_r y hy, hout' y hy]

lemma anc_closed_embed {W V : Type*} {ι : W → V}
    {f_W : W → Option W} {f : V → Option V}
    (heq : ∀ z : W, f (ι z) = (f_W z).map ι) (z : W) (j : ℕ) :
    anc f (ι z) j = (anc f_W z j).map ι := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [anc, ih]
    cases anc f_W z j with
    | none => rfl
    | some u => simpa using heq u

lemma pfSeq_lift_one {W V : Type*} {ι : W → V} (hι : Function.Injective ι)
    {f_W : W → Option W} {f : V → Option V}
    (heq : ∀ z : W, f (ι z) = (f_W z).map ι)
    {c : ℕ} {ord : List W} {leafOf : W → V}
    (hord : PFSeq c ord f_W)
    (hnot : ∀ z ∈ ord, leafOf z ∉ Set.range ι)
    (hfat : ∀ z ∈ ord, f (leafOf z) = some (ι z))
    (hinj : ∀ z₁ ∈ ord, ∀ z₂ ∈ ord, leafOf z₁ = leafOf z₂ → z₁ = z₂)
    (hnodup : ord.Nodup) :
    PFSeq (c + 1) (ord.map leafOf) f := by
  induction ord generalizing f_W f with
  | nil => trivial
  | cons z rest ih =>
    rcases hord with ⟨hz, hrest⟩
    rw [List.nodup_cons] at hnodup
    have hnot_z := hnot z (List.mem_cons_self ..)
    have hfat_z := hfat z (List.mem_cons_self ..)
    have hanc_step : ∀ j : ℕ, anc f (leafOf z) (j + 1) = (anc f_W z j).map ι := by
      intro j
      have := anc_add f (leafOf z) 1 j
      rw [Nat.add_comm 1 j] at this
      rw [this]
      simp only [anc, Option.bind_some, hfat_z]
      exact anc_closed_embed heq z j
    have hz' : (anc f (leafOf z) (c + 1)).isSome := by
      rw [hanc_step c]; simpa using hz
    have heq' : ∀ x : W, pf f (leafOf z) (c + 1) (ι x) = (pf f_W z c x).map ι := by
      intro x
      simp only [pf]
      have hiff : (∃ j, j + 1 < c + 1 ∧ anc f (leafOf z) j = some (ι x)) ↔
          (∃ j', j' + 1 < c ∧ anc f_W z j' = some x) := by
        constructor
        · rintro ⟨j, hj, h⟩
          cases j with
          | zero =>
            simp only [anc, Option.some.injEq] at h
            exact absurd ⟨x, h.symm⟩ hnot_z
          | succ j' =>
            rw [hanc_step j'] at h
            cases hu : anc f_W z j' with
            | none => simp [hu] at h
            | some u =>
              simp only [hu, Option.map_some, Option.some.injEq] at h
              exact ⟨j', by omega, by rw [hu, hι h]⟩
        · rintro ⟨j', hj', h⟩
          exact ⟨j' + 1, by omega, by rw [hanc_step j', h]; rfl⟩
      by_cases h1 : ∃ j, j + 1 < c + 1 ∧ anc f (leafOf z) j = some (ι x)
      · have h2 := hiff.mp h1
        simp only [h1, h2, ite_true]
        exact hanc_step c
      · have h2 : ¬ ∃ j', j' + 1 < c ∧ anc f_W z j' = some x := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ite_false]
        exact heq x
    have hfat' : ∀ z' ∈ rest, pf f (leafOf z) (c + 1) (leafOf z') = some (ι z') := by
      intro z' hz'
      have hne : leafOf z' ≠ leafOf z := by
        intro h
        exact hnodup.1 (hinj z' (List.mem_cons_of_mem _ hz') z (List.mem_cons_self ..) h ▸ hz')
      have hnot_z' := hnot z' (List.mem_cons_of_mem _ hz')
      simp only [pf]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨j, _, h⟩
        cases j with
        | zero =>
          simp only [anc, Option.some.injEq] at h
          exact hne h.symm
        | succ j' =>
          rw [hanc_step j'] at h
          cases hu : anc f_W z j' with
          | none => simp [hu] at h
          | some u =>
            simp only [hu, Option.map_some, Option.some.injEq] at h
            exact hnot_z' ⟨u, h⟩
      · exact hfat z' (List.mem_cons_of_mem _ hz')
    refine ⟨hz', ih heq' hrest
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx))
      hfat'
      (fun x₁ hx₁ x₂ hx₂ => hinj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂))
      hnodup.2⟩

/-! ### Properties of `TVertex`, `RVert`, finiteness, and subtree decomposition -/

lemma tValid_length_le {k : ℕ} {l : List ℕ} (h : TValid k l) : l.length ≤ k := by
  cases l with
  | nil => exact Nat.zero_le k
  | cons _ _ => exact Nat.succ_le_of_lt h.1

lemma tValid_zero_eq_nil {l : List ℕ} (h : TValid 0 l) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp [TValid] at h

lemma tValid_append_singleton (k a : ℕ) (l : List ℕ) :
    TValid (k + 1) (l ++ [a]) ↔ a < 2 ^ (k + 1) ∧ TValid k l := by
  induction l with
  | nil => simp [TValid]
  | cons b t ih =>
    simp only [List.cons_append, TValid, List.length_append, List.length_singleton]
    constructor
    · rintro ⟨hlen, hb, hrest⟩
      rw [ih] at hrest
      refine ⟨hrest.1, by omega, ?_, hrest.2⟩
      have hsub : k + 1 - (t.length + 1) = k - t.length := by omega
      rwa [hsub] at hb
    · rintro ⟨ha, hlen, hb, hrest⟩
      refine ⟨by omega, ?_, ih.mpr ⟨ha, hrest⟩⟩
      have hsub : k + 1 - (t.length + 1) = k - t.length := by omega
      rwa [hsub]

instance finite_TVertex : ∀ k : ℕ, Finite (TVertex k)
  | 0 => by
    have : Subsingleton (TVertex 0) :=
      ⟨fun a b => Subtype.ext (by rw [tValid_zero_eq_nil a.2, tValid_zero_eq_nil b.2])⟩
    infer_instance
  | k + 1 => by
    haveI := finite_TVertex k
    let f : Unit ⊕ (Fin (2 ^ (k + 1)) × TVertex k) → TVertex (k + 1)
      | .inl () => ⟨[], trivial⟩
      | .inr ⟨a, y⟩ => ⟨y.1 ++ [a.1], (tValid_append_singleton k a.1 y.1).mpr ⟨a.2, y.2⟩⟩
    have hf : Function.Surjective f := by
      intro x
      by_cases hx : x.1 = []
      · exact ⟨.inl (), Subtype.ext hx.symm⟩
      · have hEq := List.dropLast_append_getLast hx
        have hV := (tValid_append_singleton k (x.1.getLast hx) x.1.dropLast).mp
          (by rw [hEq]; exact x.2)
        exact ⟨.inr ⟨⟨x.1.getLast hx, hV.1⟩, ⟨x.1.dropLast, hV.2⟩⟩, Subtype.ext hEq⟩
    exact Finite.of_surjective f hf

instance finite_RVert {k h l : ℕ} (rep : Replacement k h l) : Finite (RVert rep) := by
  haveI : ∀ u, Finite (rep.R u).V := fun u => (rep.R u).finite
  dsimp only [RVert]
  infer_instance

/-- The root of `RVert rep` when `h ≤ k`. -/
def rVertRoot {k h l : ℕ} (rep : Replacement k h l) (hk : h ≤ k) : RVert rep :=
  if hlt : h < k then
    .inl ⟨⟨[], trivial⟩, Or.inl (by simp [tHeight, hlt])⟩
  else
    have heq : k = h := by omega
    .inr ⟨⟨⟨[], trivial⟩, by simp [tHeight, heq]⟩, (rep.R ⟨⟨[], trivial⟩, by simp [tHeight, heq]⟩).root⟩

lemma replFather_root {k h l : ℕ} (rep : Replacement k h l) (hk : h ≤ k) :
    replFather rep (rVertRoot rep hk) = none := by
  simp only [rVertRoot]
  by_cases hlt : h < k
  · simp [hlt, replFather, upFather]; rfl
  · simp [hlt, replFather, (rep.R _).father_root, upFather]; rfl

lemma replFather_reach_root {k h l : ℕ} (rep : Replacement k h l) (hk : h ≤ k) :
    ∀ v : RVert rep, IsDesc (replFather rep) v (rVertRoot rep hk) := by
  have hkept : ∀ (x : TVertex k) (hx : Kept h x),
      IsDesc (replFather rep) (.inl ⟨x, hx⟩) (rVertRoot rep hk) := by
    rintro ⟨lx, hlx⟩ hx
    induction lx with
    | nil =>
      have hlt : h < k := by
        rcases hx with h1 | h2
        · simp [tHeight] at h1; exact h1
        · omega
      exact ⟨0, by simp [anc, rVertRoot, hlt]⟩
    | cons a t ih =>
      have ht_kept : Kept h ⟨t, hlx.2.2⟩ := by
        rcases hx with h1 | h2
        · left; simp only [tHeight, List.length_cons] at h1 ⊢; omega
        · right; exact h2
      have hstep : replFather rep (.inl ⟨⟨a :: t, hlx⟩, hx⟩) =
          some (.inl ⟨⟨t, hlx.2.2⟩, ht_kept⟩) := by
        simp [replFather, upFather]; rfl
      exact isDesc_trans ⟨1, hstep⟩ (ih hlx.2.2 ht_kept)
  intro v
  cases v with
  | inl x => exact hkept x.1 x.2
  | inr p =>
    rcases p with ⟨u, y⟩
    have hy : IsDesc (rep.R u).father y (rep.R u).root := (rep.R u).reach_root y
    have hy_in : IsDesc (replFather rep) (.inr ⟨u, y⟩) (.inr ⟨u, (rep.R u).root⟩) := by
      rcases hy with ⟨d, hd⟩
      refine ⟨d, ?_⟩
      induction d generalizing y with
      | zero =>
        simp only [anc, Option.some.injEq] at hd
        subst hd; rfl
      | succ d ih =>
        have h1 : anc (rep.R u).father y (1 + d) = some (rep.R u).root := by rwa [Nat.add_comm]
        rw [anc_add] at h1
        cases hf : (rep.R u).father y with
        | none => simp [anc, hf] at h1
        | some z =>
          simp [anc, hf] at h1
          have hstep : replFather rep (.inr ⟨u, y⟩) = some (.inr ⟨u, z⟩) := by
            simp [replFather, hf]
          have ih' := ih z h1
          have hadd := anc_add (replFather rep) (.inr ⟨u, y⟩) 1 d
          rw [Nat.add_comm 1 d] at hadd
          rw [hadd]
          show ((replFather rep (.inr ⟨u, y⟩)).bind fun w => anc (replFather rep) w d) = _
          rw [hstep]; exact ih'
    -- Now from root of R u to rVertRoot
    rcases u with ⟨⟨lu, hlu⟩, hu⟩
    cases lu with
    | nil =>
      have hkeq : k = h := by simp [tHeight] at hu; exact hu
      have hnotlt : ¬ (h < k) := by omega
      simpa [rVertRoot, hnotlt] using hy_in
    | cons a t =>
      have hlen_lt : t.length < k := hlu.1
      have ht_kept : Kept h ⟨t, hlu.2.2⟩ := by
        left; simp only [tHeight, List.length_cons] at hu ⊢; omega
      have hstep : replFather rep (.inr ⟨⟨⟨a :: t, hlu⟩, hu⟩, (rep.R _).root⟩) =
          some (.inl ⟨⟨t, hlu.2.2⟩, ht_kept⟩) := by
        simp [replFather, (rep.R _).father_root, upFather]; rfl
      exact isDesc_trans hy_in (isDesc_trans ⟨1, hstep⟩ (hkept ⟨t, hlu.2.2⟩ ht_kept))

lemma isLeaf_replFather_iff {k h l : ℕ} (rep : Replacement k h l) (hk : h ≤ k) (v : RVert rep) :
    IsLeaf (replFather rep) v ↔ ∃ u y, v = .inr ⟨u, y⟩ ∧ IsLeaf (rep.R u).father y := by
  cases v with
  | inl x =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    intro hleaf
    have hgt : h < tHeight x.1 := by
      rcases x.2 with h1 | h2
      · exact h1
      · omega
    have hlen : x.1.1.length < k := by
      simp only [tHeight] at hgt; omega
    have hchild_valid : TValid k (0 :: x.1.1) :=
      ⟨hlen, Nat.two_pow_pos _, x.1.2⟩
    let cvert : TVertex k := ⟨0 :: x.1.1, hchild_valid⟩
    have hcheight : tHeight cvert = tHeight x.1 - 1 := by
      simp only [tHeight, cvert, List.length_cons]; omega
    by_cases hceq : tHeight cvert = h
    · let u : {z : TVertex k // tHeight z = h} := ⟨cvert, hceq⟩
      have hfat : replFather rep (.inr ⟨u, (rep.R u).root⟩) = some (.inl x) := by
        simp [replFather, (rep.R u).father_root, upFather, u, cvert]; rfl
      exact hleaf _ hfat
    · have hkept : Kept h cvert := Or.inl (by omega)
      have hfat : replFather rep (.inl ⟨cvert, hkept⟩) = some (.inl x) := by
        simp [replFather, upFather, cvert]; rfl
      exact hleaf _ hfat
  | inr p =>
    rcases p with ⟨u, y⟩
    constructor
    · intro hleaf
      refine ⟨u, y, rfl, ?_⟩
      intro w hw
      have hfat : replFather rep (.inr ⟨u, w⟩) = some (.inr ⟨u, y⟩) := by
        simp [replFather, hw]
      exact hleaf _ hfat
    · rintro ⟨u', y', heq, hy'⟩
      cases heq
      intro w hw
      cases w with
      | inl x =>
        dsimp only [replFather] at hw
        cases h : upFather x.1 (x.2.imp le_of_lt id) <;>
          (rw [h] at hw; dsimp only [Option.map, RVert] at hw; cases hw)
      | inr q =>
        rcases q with ⟨u₂, y₂⟩
        dsimp only [replFather] at hw
        cases hf : (rep.R u₂).father y₂ with
        | none =>
          rw [hf] at hw
          cases h : upFather u₂.1 (Or.inl u₂.2.ge) <;>
            (rw [h] at hw; dsimp only [Option.map, RVert] at hw; cases hw)
        | some z =>
          rw [hf] at hw
          dsimp only [RVert] at hw
          cases hw
          exact hy' y₂ hf

lemma leaf_has_father_in_rootedTree {R : AHU.UnionFind.RootedTree}
    (hpos : ∃ v : R.V, R.father v = some R.root)
    {y : R.V} (hy : IsLeaf R.father y) : ∃ z : R.V, R.father y = some z := by
  have hne : y ≠ R.root := by
    rintro rfl
    rcases hpos with ⟨v, hv⟩
    exact hy v hv
  rcases R.reach_root y with ⟨d, hd⟩
  cases d with
  | zero =>
    simp only [anc, Option.some.injEq] at hd
    exact absurd hd hne
  | succ d' =>
    have h1 : anc R.father y (1 + d') = some R.root := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hf : R.father y with
    | none => simp [anc, hf] at h1
    | some z => exact ⟨z, rfl⟩

/-! ### Height-`h` subtree decomposition of `T(k')` at intermediate height `k` (`h ≤ k ≤ k'`) -/

lemma tValid_append_of_height {k k' : ℕ} (hk : k ≤ k')
    {w : TVertex k'} (hw : tHeight w = k) {l : List ℕ} (hl : TValid k l) :
    TValid k' (l ++ w.1) := by
  have hwlen : w.1.length = k' - k := by
    have := tValid_length_le w.2
    simp only [tHeight] at hw; omega
  induction l with
  | nil => simpa using w.2
  | cons a t ih =>
    simp only [List.cons_append, TValid, List.length_append, hwlen]
    refine ⟨by have := hl.1; omega, ?_, ih hl.2.2⟩
    have hsub : k' - (t.length + (k' - k)) = k - t.length := by have := hl.1; omega
    rw [hsub]; exact hl.2.1

def embedSub {k k' : ℕ} (hk : k ≤ k') (w : {x : TVertex k' // tHeight x = k})
    (y : TVertex k) : TVertex k' :=
  ⟨y.1 ++ w.1.1, tValid_append_of_height hk w.2 y.2⟩

lemma tHeight_embedSub {k k' : ℕ} (hk : k ≤ k') (w : {x : TVertex k' // tHeight x = k})
    (y : TVertex k) : tHeight (embedSub hk w y) = tHeight y := by
  have hwlen : w.1.1.length = k' - k := by
    have := tValid_length_le w.1.2
    have hw := w.2
    simp only [tHeight] at hw; omega
  have hylen : y.1.length ≤ k := tValid_length_le y.2
  simp only [tHeight, embedSub, List.length_append, hwlen]
  omega

lemma embedSub_injective {k k' : ℕ} (hk : k ≤ k') :
    Function.Injective (fun p : {x : TVertex k' // tHeight x = k} × TVertex k =>
      embedSub hk p.1 p.2) := by
  rintro ⟨w₁, y₁⟩ ⟨w₂, y₂⟩ heq
  have hlist : y₁.1 ++ w₁.1.1 = y₂.1 ++ w₂.1.1 := congrArg Subtype.val heq
  have hw1 : w₁.1.1.length = k' - k := by
    have := tValid_length_le w₁.1.2; have := w₁.2; simp only [tHeight] at this; omega
  have hw2 : w₂.1.1.length = k' - k := by
    have := tValid_length_le w₂.1.2; have := w₂.2; simp only [tHeight] at this; omega
  have hrev := congrArg List.reverse hlist
  simp only [List.reverse_append] at hrev
  have htake := congrArg (List.take (k' - k)) hrev
  rw [List.take_append_of_le_length (by simp [hw1]), List.take_append_of_le_length (by simp [hw2])] at htake
  rw [List.take_of_length_le (by simp [hw1]), List.take_of_length_le (by simp [hw2])] at htake
  have hw_eq : w₁.1.1 = w₂.1.1 := List.reverse_injective htake
  have hy_eq : y₁.1 = y₂.1 := List.append_cancel_right (hw_eq ▸ hlist)
  exact Prod.ext (Subtype.ext (Subtype.ext hw_eq)) (Subtype.ext hy_eq)

lemma tValid_drop {k : ℕ} {l : List ℕ} (h : TValid k l) (m : ℕ) : TValid k (l.drop m) := by
  induction m generalizing l with
  | zero => simpa using h
  | succ m ih =>
    cases l with
    | nil => simp [TValid]
    | cons a t => simpa using ih h.2.2

lemma tValid_take_of_drop {k k' : ℕ} (hk : k ≤ k') {l : List ℕ} (hl : TValid k' l)
    (m : ℕ) (hm_le : m ≤ l.length) (hm : (l.drop m).length = k' - k) : TValid k (l.take m) := by
  induction m generalizing l with
  | zero => simp [TValid]
  | succ m ih =>
    cases l with
    | nil => simp at hm_le
    | cons a t =>
      simp only [List.length_cons] at hm_le
      simp only [List.take_succ_cons, TValid]
      simp only [List.drop_succ_cons] at hm
      have hmlt : m ≤ t.length := by omega
      have htdrop : t.length = m + (k' - k) := by
        have hlen : (t.drop m).length = t.length - m := List.length_drop
        omega
      have ht_take_len : (t.take m).length = m := by
        rw [List.length_take]; omega
      refine ⟨by have := hl.1; omega, ?_, ih hl.2.2 hmlt hm⟩
      have hsub : k - (t.take m).length = k' - t.length := by omega
      rw [hsub]; exact hl.2.1

/-- Every vertex of `T(k')` of height `≤ k` decomposes uniquely into `(w, y)`. -/
def splitSub {k k' : ℕ} (hk : k ≤ k') (x : TVertex k') (hx : tHeight x ≤ k) :
    {z : TVertex k' // tHeight z = k} × TVertex k :=
  let m := x.1.length - (k' - k)
  have hlen_le : x.1.length ≤ k' := tValid_length_le x.2
  have hge : k' - k ≤ x.1.length := by simp only [tHeight] at hx; omega
  have hdrop_len : (x.1.drop m).length = k' - k := by
    rw [List.length_drop]; omega
  let w : {z : TVertex k' // tHeight z = k} :=
    ⟨⟨x.1.drop m, tValid_drop x.2 m⟩, by simp only [tHeight, hdrop_len]; omega⟩
  let y : TVertex k := ⟨x.1.take m, tValid_take_of_drop hk x.2 m (by omega) hdrop_len⟩
  (w, y)

lemma embedSub_splitSub {k k' : ℕ} (hk : k ≤ k') (x : TVertex k') (hx : tHeight x ≤ k) :
    embedSub hk (splitSub hk x hx).1 (splitSub hk x hx).2 = x := by
  apply Subtype.ext
  exact List.take_append_drop _ _

lemma exists_height_vertex {k h : ℕ} (hk : h ≤ k) :
    Nonempty {x : TVertex k // tHeight x = h} := by
  have hzero : ∀ m ≤ k, TValid k (List.replicate m 0) := by
    intro m hm
    induction m with
    | zero => simp [TValid]
    | succ m ih =>
      simp only [List.replicate_succ, TValid, List.length_replicate]
      exact ⟨by omega, Nat.two_pow_pos _, ih (by omega)⟩
  refine ⟨⟨⟨List.replicate (k - h) 0, hzero (k - h) (by omega)⟩, ?_⟩⟩
  simp only [tHeight, List.length_replicate]; omega

/-! ### Base case `c = 1` of `DProp` -/

lemma dProp_one (l h : ℕ) : DProp 1 l h h := by
  refine ⟨le_refl h, ?_⟩
  intro rep
  classical
  haveI : Fintype (RVert rep) := Fintype.ofFinite (RVert rep)
  let leaves : Finset (RVert rep) := Finset.univ.filter (fun v => IsLeaf (replFather rep) v)
  refine ⟨leaves.toList, leaves.nodup_toList, ?_, ?_⟩
  · intro v; simp [leaves]
  · have hall : ∀ v ∈ leaves.toList, (anc (replFather rep) v 1).isSome := by
      intro v hv
      have hleaf : IsLeaf (replFather rep) v := by
        simpa [leaves] using hv
      rw [isLeaf_replFather_iff rep (le_refl h)] at hleaf
      rcases hleaf with ⟨u, y, rfl, hy⟩
      obtain ⟨z, hz⟩ := leaf_has_father_in_rootedTree (rep.height_pos u) hy
      change (replFather rep (.inr ⟨u, y⟩)).isSome = true
      simp [replFather, hz]; rfl
    -- Since pf f v 1 = f, PFSeq 1 holds for any list of vertices with father.isSome
    suffices ∀ (ord : List (RVert rep)), (∀ v ∈ ord, (anc (replFather rep) v 1).isSome) →
        PFSeq 1 ord (replFather rep) from this leaves.toList hall
    intro ord
    induction ord with
    | nil => intro _; trivial
    | cons v rest ih =>
      intro hmem
      refine ⟨hmem v (List.mem_cons_self ..), ?_⟩
      rw [pf_one]
      exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-! ### Restricting a `Replacement k' h l` to a height-`k` subtree `w` -/

def restrictRep {k k' h l : ℕ} (hk : k ≤ k') (rep : Replacement k' h l)
    (w : {x : TVertex k' // tHeight x = k}) : Replacement k h l where
  R := fun u => rep.R ⟨embedSub hk w u.1, by rw [tHeight_embedSub]; exact u.2⟩
  leaves := fun u => rep.leaves _
  height_pos := fun u => rep.height_pos _

/-- Embed `RVert (restrictRep hk rep w)` into `RVert rep`. -/
def embedRVert {k k' h l : ℕ} (hhk : h < k) (hk : k ≤ k') (rep : Replacement k' h l)
    (w : {x : TVertex k' // tHeight x = k}) :
    RVert (restrictRep hk rep w) → RVert rep
  | .inl ⟨x, hx⟩ =>
    .inl ⟨embedSub hk w x, Or.inl (by
      rw [tHeight_embedSub]
      rcases hx with h1 | h2
      · exact h1
      · omega)⟩
  | .inr ⟨u, y⟩ =>
    .inr ⟨⟨embedSub hk w u.1, by rw [tHeight_embedSub]; exact u.2⟩, y⟩

lemma embedRVert_injective {k k' h l : ℕ} (hhk : h < k) (hk : k ≤ k')
    (rep : Replacement k' h l) (w : {x : TVertex k' // tHeight x = k}) :
    Function.Injective (embedRVert hhk hk rep w) := by
  intro a b hab
  cases a with
  | inl xa =>
    cases b with
    | inl xb =>
      dsimp only [embedRVert, RVert] at hab
      injection hab with hsub
      have hval : embedSub hk w xa.1 = embedSub hk w xb.1 := congrArg Subtype.val hsub
      have := embedSub_injective hk (a₁ := (w, xa.1)) (a₂ := (w, xb.1)) hval
      exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd this))
    | inr pb => simp [embedRVert] at hab
  | inr pa =>
    cases b with
    | inl xb => simp [embedRVert] at hab
    | inr pb =>
      rcases pa with ⟨ua, ya⟩
      rcases pb with ⟨ub, yb⟩
      dsimp only [embedRVert, RVert] at hab
      injection hab with hsig
      have hu : (⟨embedSub hk w ua.1, by rw [tHeight_embedSub]; exact ua.2⟩ :
          {x : TVertex k' // tHeight x = h}) =
          ⟨embedSub hk w ub.1, by rw [tHeight_embedSub]; exact ub.2⟩ := congrArg Sigma.fst hsig
      have hpair := embedSub_injective hk (a₁ := (w, ua.1)) (a₂ := (w, ub.1))
        (congrArg Subtype.val hu)
      have hua : ua = ub := Subtype.ext (congrArg Prod.snd hpair)
      subst hua
      have hyeq : ya = yb := eq_of_heq (Sigma.mk.inj hsig).2
      subst hyeq; rfl

lemma embedRVert_disjoint {k k' h l : ℕ} (hhk : h < k) (hk : k ≤ k')
    (rep : Replacement k' h l) {w₁ w₂ : {x : TVertex k' // tHeight x = k}} (hne : w₁ ≠ w₂)
    (a : RVert (restrictRep hk rep w₁)) (b : RVert (restrictRep hk rep w₂)) :
    embedRVert hhk hk rep w₁ a ≠ embedRVert hhk hk rep w₂ b := by
  intro hab
  cases a with
  | inl xa =>
    cases b with
    | inl xb =>
      dsimp only [embedRVert, RVert] at hab
      injection hab with hsub
      have := embedSub_injective hk (a₁ := (w₁, xa.1)) (a₂ := (w₂, xb.1)) (congrArg Subtype.val hsub)
      exact hne (congrArg Prod.fst this)
    | inr _ => simp [embedRVert] at hab
  | inr pa =>
    cases b with
    | inl _ => simp [embedRVert] at hab
    | inr pb =>
      dsimp only [embedRVert, RVert] at hab
      injection hab with hsig
      have := embedSub_injective hk (a₁ := (w₁, pa.1.1)) (a₂ := (w₂, pb.1.1))
        (congrArg Subtype.val (congrArg Sigma.fst hsig))
      exact hne (congrArg Prod.fst this)

lemma embedRVert_father {k k' h l : ℕ} (hhk : h < k) (hk : k ≤ k')
    (rep : Replacement k' h l) (w : {x : TVertex k' // tHeight x = k})
    (z : RVert (restrictRep hk rep w)) (hz : z ≠ rVertRoot (restrictRep hk rep w) (le_of_lt hhk)) :
    replFather rep (embedRVert hhk hk rep w z) =
      (replFather (restrictRep hk rep w) z).map (embedRVert hhk hk rep w) := by
  cases z with
  | inl x =>
    rcases x with ⟨⟨lx, hlx⟩, hx⟩
    cases lx with
    | nil =>
      exfalso; apply hz
      simp [rVertRoot, hhk]; rfl
    | cons a t =>
      simp [embedRVert, replFather, upFather, embedSub]; rfl
  | inr p =>
    rcases p with ⟨u, y⟩
    rcases u with ⟨u_vert, hu⟩
    dsimp only [embedRVert, replFather, restrictRep]
    cases hf : (rep.R ⟨embedSub hk w u_vert, by rw [tHeight_embedSub]; exact hu⟩).father y with
    | some z' => rfl
    | none =>
      rcases u_vert with ⟨lu, hlu⟩
      cases lu with
      | nil =>
        simp only [tHeight, List.length_nil, Nat.sub_zero] at hu
        omega
      | cons a t =>
        simp [embedSub, upFather, embedRVert]; rfl

/-! ### Inductive step `c → c + 1` (for `c ≥ 1`) via `r = 0, ..., l` rounds -/

lemma isProperDesc_replFather_inr {k h l : ℕ} (rep : Replacement k h l)
    {u₁ u₂ : {x : TVertex k // tHeight x = h}} {y₁ : (rep.R u₁).V} {y₂ : (rep.R u₂).V}
    (hdesc : IsProperDesc (replFather rep) (.inr ⟨u₁, y₁⟩) (.inr ⟨u₂, y₂⟩)) :
    ∃ (heq : u₁ = u₂), IsProperDesc (rep.R u₂).father (heq ▸ y₁) y₂ := by
  have hinl_closed : ∀ (x : {z : TVertex k // Kept h z}) (d : ℕ) (p : Σ u, (rep.R u).V),
      anc (replFather rep) ((.inl x : RVert rep)) d ≠ some (.inr p) := by
    intro x d
    induction d generalizing x with
    | zero =>
      intro p heq; dsimp only [anc, RVert] at heq; cases heq
    | succ d ih =>
      intro p heq
      have h1 := anc_add (replFather rep) (.inl x : RVert rep) 1 d
      rw [Nat.add_comm 1 d, heq] at h1
      change some (.inr p : RVert rep) =
        ((upFather x.1 (x.2.imp le_of_lt id)).map Sum.inl).bind (fun u => anc (replFather rep) u d) at h1
      cases hup : upFather x.1 (x.2.imp le_of_lt id) with
      | none => rw [hup] at h1; dsimp only [Option.map, Option.bind] at h1; cases h1
      | some x' =>
        rw [hup] at h1
        exact ih x' p h1.symm
  rcases hdesc with ⟨d, hd, hanc⟩
  induction d generalizing u₁ y₁ with
  | zero => omega
  | succ d ih =>
    have h1 := anc_add (replFather rep) (.inr ⟨u₁, y₁⟩ : RVert rep) 1 d
    rw [Nat.add_comm 1 d, hanc] at h1
    change some (.inr ⟨u₂, y₂⟩ : RVert rep) =
      (replFather rep (.inr ⟨u₁, y₁⟩)).bind (fun u => anc (replFather rep) u d) at h1
    dsimp only [replFather] at h1
    cases hf : (rep.R u₁).father y₁ with
    | none =>
      rw [hf] at h1
      cases hup : upFather u₁.1 (Or.inl u₁.2.ge) with
      | none => rw [hup] at h1; dsimp only [Option.map, Option.bind] at h1; cases h1
      | some x' =>
        rw [hup] at h1
        exact absurd h1.symm (hinl_closed x' d ⟨u₂, y₂⟩)
    | some z =>
      rw [hf] at h1
      cases d with
      | zero =>
        dsimp only [anc, Option.bind_some, RVert] at h1
        injection h1 with hsum
        injection hsum with hsig
        have hu : u₂ = u₁ := congrArg Sigma.fst hsig
        subst hu
        have hzeq : y₂ = z := eq_of_heq (Sigma.mk.inj hsig).2
        subst hzeq
        exact ⟨rfl, ⟨1, Nat.zero_lt_one, hf⟩⟩
      | succ d' =>
        obtain ⟨rfl, hrest⟩ := ih (Nat.succ_pos d') h1.symm
        exact ⟨rfl, isProperDesc_of_proper_desc ⟨1, Nat.zero_lt_one, hf⟩
          ⟨hrest.choose, hrest.choose_spec.2⟩⟩

lemma dProp_succ_rounds (c l h : ℕ) (hc : 0 < c) (hl : 0 < l) (hh : 0 < h)
    (ih_c : ∀ l' h' : ℕ, 0 < l' → 0 < h' → ∃ k' : ℕ, DProp c l' h' k') :
    ∀ r : ℕ, r ≤ l →
      ∃ k : ℕ, h < k ∧
        ∀ (rep : Replacement k h l)
          (leafEnum : ∀ u : {x : TVertex k // tHeight x = h},
            Fin l ≃ {v : (rep.R u).V // IsLeaf (rep.R u).father v}),
          ∃ ord : List (RVert rep), ord.Nodup ∧
            (∀ v : RVert rep, v ∈ ord ↔
              ∃ (u : {x : TVertex k // tHeight x = h}) (i : Fin l),
                i.1 < r ∧ v = .inr ⟨u, (leafEnum u i).1⟩) ∧
            PFSeq (c + 1) ord (replFather rep) := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨h + 1, by omega, ?_⟩
    intro rep leafEnum
    refine ⟨[], List.nodup_nil, ?_, trivial⟩
    intro v; simp
  | succ r ihr =>
    obtain ⟨k_r, hhk_r, hround_r⟩ := ihr (by omega)
    classical
    haveI : Fintype {x : TVertex k_r // tHeight x = h} := Fintype.ofFinite _
    let L_r : ℕ := Fintype.card {x : TVertex k_r // tHeight x = h}
    have hLr_pos : 0 < L_r := by
      haveI : Nonempty {x : TVertex k_r // tHeight x = h} := exists_height_vertex (le_of_lt hhk_r)
      exact Fintype.card_pos
    obtain ⟨k', hk_le, hD_c⟩ := ih_c L_r k_r hLr_pos (by omega)
    refine ⟨k', by omega, ?_⟩
    intro rep leafEnum
    haveI : Fintype {x : TVertex k' // tHeight x = k_r} := Fintype.ofFinite _
    -- Phase 1: run round r independently inside each height-k_r subtree w
    have hsub_ord : ∀ w : {x : TVertex k' // tHeight x = k_r},
        ∃ ord_w : List (RVert (restrictRep hk_le rep w)),
          ord_w.Nodup ∧
          (∀ v : RVert (restrictRep hk_le rep w), v ∈ ord_w ↔
            ∃ (u : {x : TVertex k_r // tHeight x = h}) (i : Fin l),
              i.1 < r ∧
              v = .inr ⟨u, (leafEnum ⟨embedSub hk_le w u.1,
                by rw [tHeight_embedSub]; exact u.2⟩ i).1⟩) ∧
          PFSeq (c + 1) ord_w (replFather (restrictRep hk_le rep w)) := by
      intro w
      exact hround_r (restrictRep hk_le rep w)
        (fun u => leafEnum ⟨embedSub hk_le w u.1, by rw [tHeight_embedSub]; exact u.2⟩)
    choose ord_w hord_w_nd hord_w_mem hord_w_seq using hsub_ord
    -- Generalized Phase 1 induction over a nodup list of height-k_r vertices ws and any father map f
    have hphase1_gen : ∀ (ws : List {x : TVertex k' // tHeight x = k_r}), ws.Nodup →
        ∀ (f : RVert rep → Option (RVert rep)),
        (∀ w ∈ ws, ∀ z : RVert (restrictRep hk_le rep w),
          z ≠ rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) →
          f (embedRVert hhk_r hk_le rep w z) =
            (replFather (restrictRep hk_le rep w) z).map (embedRVert hhk_r hk_le rep w)) →
        let ord_ws := ws.flatMap (fun w => (ord_w w).map (embedRVert hhk_r hk_le rep w))
        ord_ws.Nodup ∧
        PFSeq (c + 1) ord_ws f ∧
        (∀ w ∈ ws, ∀ z : RVert (restrictRep hk_le rep w),
          z ≠ rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) →
          pfFold (c + 1) ord_ws f (embedRVert hhk_r hk_le rep w z) =
            (pfFold (c + 1) (ord_w w) (replFather (restrictRep hk_le rep w)) z).map
              (embedRVert hhk_r hk_le rep w)) ∧
        (∀ y : RVert rep,
          (∀ w ∈ ws, ∀ z : RVert (restrictRep hk_le rep w),
            z ≠ rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) →
            y ≠ embedRVert hhk_r hk_le rep w z) →
          pfFold (c + 1) ord_ws f y = f y) := by
      intro ws hnd
      induction ws with
      | nil =>
        intro f _
        exact ⟨List.nodup_nil, trivial, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
      | cons w rest ih =>
        intro f hf
        rw [List.nodup_cons] at hnd
        set ord_cur := (ord_w w).map (embedRVert hhk_r hk_le rep w)
        set ord_rest := rest.flatMap (fun w' => (ord_w w').map (embedRVert hhk_r hk_le rep w'))
        have hcur_nd : ord_cur.Nodup :=
          (hord_w_nd w).map (embedRVert_injective hhk_r hk_le rep w)
        obtain ⟨hseq_cur, hin_cur, hout_cur⟩ := pfSeq_local_embed
          (embedRVert_injective hhk_r hk_le rep w)
          (replFather_root (restrictRep hk_le rep w) (le_of_lt hhk_r))
          (hf w (List.mem_cons_self ..))
          (hord_w_seq w)
        set f_mid := pfFold (c + 1) ord_cur f
        have hf_mid : ∀ w' ∈ rest, ∀ z : RVert (restrictRep hk_le rep w'),
            z ≠ rVertRoot (restrictRep hk_le rep w') (le_of_lt hhk_r) →
            f_mid (embedRVert hhk_r hk_le rep w' z) =
              (replFather (restrictRep hk_le rep w') z).map (embedRVert hhk_r hk_le rep w') := by
          intro w' hw' z hz
          have hwne : w' ≠ w := fun h => hnd.1 (h ▸ hw')
          rw [hout_cur _ (fun z₀ _ => embedRVert_disjoint hhk_r hk_le rep hwne z z₀)]
          exact hf w' (List.mem_cons_of_mem _ hw') z hz
        obtain ⟨hnd_r, hseq_r, hin_r, hout_r⟩ := ih hnd.2 f_mid hf_mid
        have hdisj : ∀ a ∈ ord_cur, ∀ b ∈ ord_rest, a ≠ b := by
          intro a hv1 b hv2 hab
          subst hab
          simp only [ord_cur, List.mem_map] at hv1
          simp only [ord_rest, List.mem_flatMap, List.mem_map] at hv2
          rcases hv1 with ⟨z1, _, rfl⟩
          rcases hv2 with ⟨w', hw', z2, _, heq⟩
          have hwne : w' ≠ w := fun h => hnd.1 (h ▸ hw')
          exact embedRVert_disjoint hhk_r hk_le rep hwne z2 z1 heq
        refine ⟨by simpa [List.flatMap_cons] using List.nodup_append.mpr ⟨hcur_nd, hnd_r, hdisj⟩,
          ?_, ?_, ?_⟩
        · rw [List.flatMap_cons, pfSeq_append]
          exact ⟨hseq_cur, hseq_r⟩
        · intro w₀ hw₀ z hz
          rw [List.flatMap_cons, pfFold_append]
          simp only [List.mem_cons] at hw₀
          rcases hw₀ with rfl | hw₀'
          · rw [hout_r _ (fun w' hw' z' _ =>
              embedRVert_disjoint hhk_r hk_le rep (Ne.symm (fun h : w' = w₀ => hnd.1 (h ▸ hw'))) z z')]
            exact hin_cur z hz
          · exact hin_r w₀ hw₀' z hz
        · intro y hy
          rw [List.flatMap_cons, pfFold_append]
          rw [hout_r y (fun w' hw' => hy w' (List.mem_cons_of_mem _ hw'))]
          exact hout_cur y (hy w (List.mem_cons_self ..))
    let wList : List {x : TVertex k' // tHeight x = k_r} := (Finset.univ : Finset _).toList
    have hwList_nd : wList.Nodup := Finset.nodup_toList _
    have hwList_mem : ∀ w, w ∈ wList := fun w => Finset.mem_toList.mpr (Finset.mem_univ w)
    let ord1 : List (RVert rep) :=
      wList.flatMap (fun w => (ord_w w).map (embedRVert hhk_r hk_le rep w))
    obtain ⟨hord1_nd, hord1_seq, hord1_in, hord1_out⟩ := hphase1_gen wList hwList_nd
      (replFather rep) (fun w _ => embedRVert_father hhk_r hk_le rep w)
    set f1 := pfFold (c + 1) ord1 (replFather rep)
    -- Characterize membership in ord1
    have hord1_mem : ∀ v : RVert rep, v ∈ ord1 ↔
        ∃ (u : {x : TVertex k' // tHeight x = h}) (i : Fin l),
          i.1 < r ∧ v = .inr ⟨u, (leafEnum u i).1⟩ := by
      intro v
      simp only [ord1, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨w, _, z, hz, rfl⟩
        rw [hord_w_mem w] at hz
        rcases hz with ⟨u_sub, i, hi, rfl⟩
        exact ⟨⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩, i, hi, rfl⟩
      · rintro ⟨u, i, hi, rfl⟩
        have hule : tHeight u.1 ≤ k_r := by rw [u.2]; omega
        let p := splitSub hk_le u.1 hule
        have hu_eq : embedSub hk_le p.1 p.2 = u.1 := embedSub_splitSub hk_le u.1 hule
        have hu_h : tHeight p.2 = h := by
          have := tHeight_embedSub hk_le p.1 p.2
          rw [hu_eq, u.2] at this; exact this.symm
        let u_sub : {x : TVertex k_r // tHeight x = h} := ⟨p.2, hu_h⟩
        have hu_sub_eq : (⟨embedSub hk_le p.1 u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩ :
            {x : TVertex k' // tHeight x = h}) = u := Subtype.ext hu_eq
        let z_sub : RVert (restrictRep hk_le rep p.1) :=
          .inr ⟨u_sub, (leafEnum ⟨embedSub hk_le p.1 u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩ i).1⟩
        refine ⟨p.1, hwList_mem p.1, z_sub, ?_, ?_⟩
        · exact (hord_w_mem p.1 z_sub).mpr ⟨u_sub, i, hi, rfl⟩
        · dsimp only [z_sub, embedRVert]
          have hcongr : ∀ (a b : {x : TVertex k' // tHeight x = h}), a = b →
              (Sum.inr ⟨a, (leafEnum a i).1⟩ : RVert rep) = Sum.inr ⟨b, (leafEnum b i).1⟩ :=
            fun _ _ h => by subst h; rfl
          exact hcongr _ _ hu_sub_eq
    -- Phase 2: prepare the (r+1)-th leaf v_u and its father p_u for each height-h vertex u
    let rFin : Fin l := ⟨r, hr⟩
    have hq_ex : ∀ u : {x : TVertex k' // tHeight x = h},
        ∃ q : (rep.R u).V, (rep.R u).father (leafEnum u rFin).1 = some q := by
      intro u
      exact leaf_has_father_in_rootedTree (rep.height_pos u) (leafEnum u rFin).2
    choose q_of hq_of using hq_ex
    -- For each w, define local post-Phase-1 father map f_w and pruned RootedTree R'_w
    let f_w (w : {x : TVertex k' // tHeight x = k_r}) :=
      pfFold (c + 1) (ord_w w) (replFather (restrictRep hk_le rep w))
    let p_sub (w : {x : TVertex k' // tHeight x = k_r}) (u_sub : {x : TVertex k_r // tHeight x = h}) :
        RVert (restrictRep hk_le rep w) :=
      .inr ⟨u_sub, q_of ⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩⟩
    have hfw_reach : ∀ w, f_w w (rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)) = none ∧
        ∀ z, IsDesc (f_w w) z (rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)) := by
      intro w
      have ⟨h1, h2⟩ := pfFold_preserves_reach_root (hord_w_seq w)
        (replFather_root (restrictRep hk_le rep w) (le_of_lt hhk_r))
      exact ⟨h1, fun z => h2 z (replFather_reach_root (restrictRep hk_le rep w) (le_of_lt hhk_r) z)⟩
    have hnot_proper_psub : ∀ (w : {x : TVertex k' // tHeight x = k_r})
        (u₁ u₂ : {x : TVertex k_r // tHeight x = h}),
        ¬ IsProperDesc (f_w w) (p_sub w u₁) (p_sub w u₂) := by
      intro w u₁ u₂ hpd
      have hpd0 := pfFold_isProperDesc hpd
      obtain ⟨rfl, hpdR⟩ := isProperDesc_replFather_inr (restrictRep hk_le rep w) hpd0
      exact not_isProperDesc_self_of_reach_root ((restrictRep hk_le rep w).R u₁).father_root
        ((restrictRep hk_le rep w).R u₁).reach_root _ hpdR
    -- Construct the pruned RootedTree R'_w for each height-k_r vertex w
    let R'_w (w : {x : TVertex k' // tHeight x = k_r}) : AHU.UnionFind.RootedTree :=
      let Vw := { z : RVert (restrictRep hk_le rep w) //
        ∃ u_sub : {x : TVertex k_r // tHeight x = h}, IsDesc (f_w w) (p_sub w u_sub) z }
      let fw : Vw → Option Vw := fun z =>
        match h : f_w w z.1 with
        | none => none
        | some y => some ⟨y, by
            rcases z.2 with ⟨u_sub, hu_sub⟩
            exact ⟨u_sub, isDesc_trans hu_sub ⟨1, h⟩⟩⟩
      have hroot_mem : ∃ u_sub : {x : TVertex k_r // tHeight x = h},
          IsDesc (f_w w) (p_sub w u_sub) (rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)) := by
        obtain ⟨u0⟩ := exists_height_vertex (le_of_lt hhk_r)
        exact ⟨u0, (hfw_reach w).2 _⟩
      { V := Vw
        father := fw
        root := ⟨rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r), hroot_mem⟩
        finite := inferInstance
        father_root := by
          dsimp only [fw]
          split
          · rfl
          · next y hy => rw [(hfw_reach w).1] at hy; simp at hy
        reach_root := by
          intro z
          rcases (hfw_reach w).2 z.1 with ⟨d, hd⟩
          refine ⟨d, ?_⟩
          induction d generalizing z with
          | zero =>
            simp only [anc, Option.some.injEq] at hd ⊢
            exact Subtype.ext hd
          | succ d ih =>
            have h1 : anc (f_w w) z.1 (1 + d) =
                some (rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)) := by
              rwa [Nat.add_comm]
            rw [anc_add] at h1
            cases hf : f_w w z.1 with
            | none => simp [anc, hf] at h1
            | some y =>
              simp [anc, hf] at h1
              let y' : Vw := ⟨y, by
                rcases z.2 with ⟨u_sub, hu_sub⟩
                exact ⟨u_sub, isDesc_trans hu_sub ⟨1, hf⟩⟩⟩
              have hstep : fw z = some y' := by
                dsimp only [fw, y']; split
                · next hnone => rw [hf] at hnone; simp at hnone
                · next y0 hy0 =>
                  have hy0eq : y0 = y := Option.some.inj (hy0.symm.trans hf)
                  subst hy0eq; rfl
              have hadd := anc_add fw z 1 d
              rw [Nat.add_comm 1 d] at hadd
              rw [hadd]; simp only [anc, Option.bind_some, hstep]
              exact ih y' h1 }
    -- Helper: father in R'_w matches f_w on values
    have hR'_father : ∀ (w : {x : TVertex k' // tHeight x = k_r}) (z : (R'_w w).V),
        ((R'_w w).father z).map Subtype.val = f_w w z.1 := by
      intro w z
      dsimp only [R'_w]
      split
      · next h => exact h.symm
      · next y hy => exact hy.symm
    -- Characterize leaves of R'_w
    have hR'_leaf : ∀ (w : {x : TVertex k' // tHeight x = k_r}) (z : (R'_w w).V),
        IsLeaf (R'_w w).father z ↔ ∃ u_sub : {x : TVertex k_r // tHeight x = h}, z.1 = p_sub w u_sub := by
      intro w z
      constructor
      · intro hleaf
        rcases z.2 with ⟨u_sub, ⟨d, hd⟩⟩
        cases d with
        | zero =>
          simp only [anc, Option.some.injEq] at hd
          exact ⟨u_sub, hd.symm⟩
        | succ d' =>
          exfalso
          simp only [anc] at hd
          cases hprev : anc (f_w w) (p_sub w u_sub) d' with
          | none => simp [hprev] at hd
          | some x =>
            simp only [hprev, Option.bind_some] at hd
            let x' : (R'_w w).V := ⟨x, ⟨u_sub, ⟨d', hprev⟩⟩⟩
            have hfx : (R'_w w).father x' = some z := by
              have hm := hR'_father w x'
              rw [hd] at hm
              cases h : (R'_w w).father x' with
              | none => simp [h] at hm
              | some a =>
                simp only [h, Option.map_some, Option.some.injEq] at hm
                exact congrArg some (Subtype.ext hm)
            exact hleaf x' hfx
      · rintro ⟨u_sub, hz⟩ x hx
        have hfx : f_w w x.1 = some (p_sub w u_sub) := by
          have hm := hR'_father w x
          rw [hx] at hm
          simpa [hz] using hm.symm
        rcases x.2 with ⟨u_sub', hu'⟩
        exact hnot_proper_psub w u_sub' u_sub (isProperDesc_of_desc_proper hu' ⟨1, Nat.zero_lt_one, hfx⟩)
    -- Build Replacement k' k_r L_r
    let rep' : Replacement k' k_r L_r :=
      { R := R'_w
        leaves := by
          intro w
          let eLeaf : {x : TVertex k_r // tHeight x = h} ≃
              {v : (R'_w w).V // IsLeaf (R'_w w).father v} :=
            { toFun := fun u_sub =>
                ⟨⟨p_sub w u_sub, ⟨u_sub, ⟨0, rfl⟩⟩⟩, (hR'_leaf w _).mpr ⟨u_sub, rfl⟩⟩
              invFun := fun v => Classical.choose ((hR'_leaf w v.1).mp v.2)
              left_inv := fun u_sub => by
                have hspec := Classical.choose_spec
                  ((hR'_leaf w ⟨p_sub w u_sub, ⟨u_sub, ⟨0, rfl⟩⟩⟩).mp
                    ((hR'_leaf w _).mpr ⟨u_sub, rfl⟩))
                dsimp only [p_sub, RVert] at hspec
                injection hspec with hsig
                exact (congrArg Sigma.fst hsig).symm
              right_inv := fun v => by
                apply Subtype.ext; apply Subtype.ext
                exact (Classical.choose_spec ((hR'_leaf w v.1).mp v.2)).symm }
          rw [← Nat.card_congr eLeaf, Nat.card_eq_fintype_card]
        height_pos := by
          intro w
          obtain ⟨u0⟩ := exists_height_vertex (le_of_lt hhk_r)
          let p0 : (R'_w w).V := ⟨p_sub w u0, ⟨u0, ⟨0, rfl⟩⟩⟩
          have hne : p0 ≠ (R'_w w).root := by
            intro heq0
            have hval : p_sub w u0 = rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) :=
              congrArg Subtype.val heq0
            have hrt_eq : rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) =
                .inl ⟨⟨[], trivial⟩, Or.inl (by simp [tHeight, hhk_r])⟩ := dif_pos hhk_r
            rw [hrt_eq] at hval
            dsimp only [p_sub, RVert] at hval
            cases hval
          rcases (R'_w w).reach_root p0 with ⟨d, hd⟩
          cases d with
          | zero =>
            simp only [anc, Option.some.injEq] at hd
            exact absurd hd hne
          | succ d' =>
            simp only [anc] at hd
            cases hprev : anc (R'_w w).father p0 d' with
            | none => simp [hprev] at hd
            | some x =>
              simp only [hprev, Option.bind_some] at hd
              exact ⟨x, hd⟩ }
    -- Embed RVert rep' into RVert rep as a closed subtree of f1
    let ι : RVert rep' → RVert rep :=
      Sum.elim
        (fun x => .inl ⟨x.1, Or.inl (by rcases x.2 with h1 | h2 <;> omega)⟩)
        (fun p => embedRVert hhk_r hk_le rep p.1 p.2.1)
    have hι_inj : Function.Injective ι := by
      intro a b hab
      cases a with
      | inl xa =>
        cases b with
        | inl xb =>
          dsimp only [ι, Sum.elim, RVert] at hab
          injection hab with hsub
          have hxv : xa.1 = xb.1 := congrArg (fun p : {x : TVertex k' // Kept h x} => p.1) hsub
          exact congrArg Sum.inl (Subtype.ext hxv)
        | inr pb =>
          rcases pb with ⟨wb, zb⟩
          cases hzb : zb.1 with
          | inl xb =>
            dsimp only [ι, Sum.elim, RVert] at hab
            rw [hzb] at hab
            dsimp only [embedRVert] at hab
            injection hab with hsub
            have h1 : tHeight xa.1 = tHeight xb.1 := by
              rw [congrArg Subtype.val hsub, tHeight_embedSub]
            have h2 : k_r < tHeight xa.1 := by rcases xa.2 with h | h <;> omega
            have h3 : tHeight xb.1 ≤ k_r := by simp [tHeight]
            omega
          | inr _ =>
            dsimp only [ι, Sum.elim, RVert] at hab
            rw [hzb] at hab; simp [embedRVert] at hab
      | inr pa =>
        cases b with
        | inl xb =>
          rcases pa with ⟨wa, za⟩
          cases hza : za.1 with
          | inl xa =>
            dsimp only [ι, Sum.elim, RVert] at hab
            rw [hza] at hab
            dsimp only [embedRVert] at hab
            injection hab with hsub
            have h1 : tHeight xb.1 = tHeight xa.1 := by
              rw [← congrArg Subtype.val hsub, tHeight_embedSub]
            have h2 : k_r < tHeight xb.1 := by rcases xb.2 with h | h <;> omega
            have h3 : tHeight xa.1 ≤ k_r := by simp [tHeight]
            omega
          | inr _ =>
            dsimp only [ι, Sum.elim, RVert] at hab
            rw [hza] at hab; simp [embedRVert] at hab
        | inr pb =>
          rcases pa with ⟨wa, za⟩
          rcases pb with ⟨wb, zb⟩
          dsimp only [ι, Sum.elim] at hab
          have hweq : wa = wb := by
            by_contra hne
            exact embedRVert_disjoint hhk_r hk_le rep hne za.1 zb.1 hab
          subst hweq
          have hzeq : za = zb := Subtype.ext (embedRVert_injective hhk_r hk_le rep wa hab)
          subst hzeq; rfl
    have hι_eq : ∀ a : RVert rep', f1 (ι a) = (replFather rep' a).map ι := by
      intro a
      cases a with
      | inl x =>
        have hnot : ∀ w ∈ wList, ∀ z : RVert (restrictRep hk_le rep w),
            z ≠ rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r) →
            ι (.inl x) ≠ embedRVert hhk_r hk_le rep w z := by
          intro w _ z _ h
          cases z with
          | inl xz =>
            dsimp only [ι, Sum.elim, embedRVert, RVert] at h
            injection h with hsub
            have h1 : tHeight x.1 = tHeight xz.1 := by
              rw [congrArg Subtype.val hsub, tHeight_embedSub]
            have h2 : k_r < tHeight x.1 := by rcases x.2 with h | h <;> omega
            have h3 : tHeight xz.1 ≤ k_r := by simp [tHeight]
            omega
          | inr _ => simp [ι, Sum.elim, embedRVert] at h
        rw [hord1_out _ hnot]
        rcases x with ⟨⟨lx, hlx⟩, hx⟩
        cases lx with
        | nil => rfl
        | cons a t => rfl
      | inr p =>
        rcases p with ⟨w, z⟩
        by_cases hrt : z.1 = rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)
        · have hnot : ∀ w' ∈ wList, ∀ z' : RVert (restrictRep hk_le rep w'),
              z' ≠ rVertRoot (restrictRep hk_le rep w') (le_of_lt hhk_r) →
              ι (.inr ⟨w, z⟩) ≠ embedRVert hhk_r hk_le rep w' z' := by
            intro w' _ z' hz' h
            dsimp only [ι, Sum.elim] at h
            by_cases hww' : w = w'
            · subst hww'
              exact hz' ((embedRVert_injective hhk_r hk_le rep w h).symm.trans hrt)
            · exact embedRVert_disjoint hhk_r hk_le rep hww' z.1 z' h
          rw [hord1_out _ hnot]
          have hzr : z = (rep'.R w).root := Subtype.ext hrt
          rw [hzr]
          simp only [ι, Sum.elim, replFather, (rep'.R w).father_root]
          have hroot_eq : embedRVert hhk_r hk_le rep w (rep'.R w).root.1 =
              .inl ⟨w.1, Or.inl (by rw [w.2]; omega)⟩ := by
            have hrv : (rep'.R w).root.1 =
                .inl ⟨⟨[], trivial⟩, Or.inl (by simp [tHeight, hhk_r])⟩ := by
              dsimp only [rep', R'_w, rVertRoot]
              exact dif_pos hhk_r
            rw [hrv]
            dsimp only [embedRVert, embedSub]
            exact congrArg Sum.inl (Subtype.ext (Subtype.ext (List.nil_append _)))
          rw [hroot_eq]
          rcases w with ⟨⟨lw, hlw⟩, hw⟩
          cases lw with
          | nil => dsimp only [upFather, Option.map]
          | cons a t => dsimp only [upFather, Option.map, Sum.elim]
        · dsimp only [ι, Sum.elim]
          rw [hord1_in w (hwList_mem w) z.1 hrt]
          have hrf := hR'_father w z
          cases hfz : (rep'.R w).father z with
          | none =>
            exfalso
            have hfw_none : f_w w z.1 = none := by rw [← hrf, hfz]; rfl
            rcases (hfw_reach w).2 z.1 with ⟨d, hd⟩
            cases d with
            | zero =>
              simp only [anc, Option.some.injEq] at hd
              exact hrt hd
            | succ d' =>
              have h1 : anc (f_w w) z.1 (1 + d') = some (rVertRoot (restrictRep hk_le rep w) (le_of_lt hhk_r)) := by
                rwa [Nat.add_comm]
              rw [anc_add] at h1
              simp [anc, hfw_none] at h1
          | some y =>
            have hfwy : f_w w z.1 = some y.1 := by rw [← hrf, hfz]; rfl
            dsimp only [replFather]
            rw [hfz]
            rw [show pfFold (c + 1) (ord_w w) (replFather (restrictRep hk_le rep w)) z.1 = f_w w z.1 from rfl, hfwy]
            rfl
    -- Apply outer IH `hD_c` to `rep'`
    obtain ⟨ord', hord'_nd, hord'_leaf, hord'_seq⟩ := hD_c rep'
    -- Map each leaf of rep' to the corresponding (r+1)-th leaf v_u of rep
    let leafOf : RVert rep' → RVert rep :=
      Sum.elim
        (fun _ => rVertRoot rep (by omega))
        (fun p =>
          if hex0 : ∃ u_sub : {x : TVertex k_r // tHeight x = h}, p.2.1 = p_sub p.1 u_sub then
            let u_sub := Classical.choose hex0
            let u_full : {x : TVertex k' // tHeight x = h} :=
              ⟨embedSub hk_le p.1 u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩
            (Sum.inr ⟨u_full, (leafEnum u_full rFin).1⟩ : RVert rep)
          else rVertRoot rep (by omega))
    have hleafOf_eq : ∀ (w : {x : TVertex k' // tHeight x = k_r})
        (u_sub : {x : TVertex k_r // tHeight x = h})
        {hmem : ∃ u', IsDesc (f_w w) (p_sub w u') (p_sub w u_sub)},
        leafOf (.inr ⟨w, ⟨p_sub w u_sub, hmem⟩⟩) =
          .inr ⟨⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩,
            (leafEnum ⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩ rFin).1⟩ := by
      intro w u_sub hmem
      have hex : ∃ u' : {x : TVertex k_r // tHeight x = h}, p_sub w u_sub = p_sub w u' := ⟨u_sub, rfl⟩
      dsimp only [leafOf, Sum.elim]
      have hspec := Classical.choose_spec hex
      dsimp only [p_sub, RVert] at hspec
      injection hspec with hsig
      have hsub_u : Classical.choose hex = u_sub := (congrArg Sigma.fst hsig).symm
      have hcongr2 : ∀ (u₁ u₂ : {x : TVertex k_r // tHeight x = h}), u₁ = u₂ →
          (Sum.inr ⟨⟨embedSub hk_le w u₁.1, by rw [tHeight_embedSub]; exact u₁.2⟩,
            (leafEnum ⟨embedSub hk_le w u₁.1, by rw [tHeight_embedSub]; exact u₁.2⟩ rFin).1⟩ : RVert rep) =
          Sum.inr ⟨⟨embedSub hk_le w u₂.1, by rw [tHeight_embedSub]; exact u₂.2⟩,
            (leafEnum ⟨embedSub hk_le w u₂.1, by rw [tHeight_embedSub]; exact u₂.2⟩ rFin).1⟩ :=
        fun _ _ hu => by subst hu; rfl
      exact (dif_pos hex).trans (hcongr2 _ _ hsub_u)
    have hmem_ord'_form : ∀ a ∈ ord', ∃ (w : {x : TVertex k' // tHeight x = k_r})
        (u_sub : {x : TVertex k_r // tHeight x = h}),
        a = .inr ⟨w, ⟨p_sub w u_sub, ⟨u_sub, ⟨0, rfl⟩⟩⟩⟩ := by
      intro a ha
      have hleaf := (hord'_leaf a).mpr ha
      rw [isLeaf_replFather_iff rep' hk_le] at hleaf
      rcases hleaf with ⟨w, z, rfl, hz⟩
      rw [hR'_leaf w z] at hz
      rcases hz with ⟨u_sub, hzu⟩
      exact ⟨w, u_sub, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hzu)))⟩
    have hnot_range : ∀ a ∈ ord', leafOf a ∉ Set.range ι := by
      intro a ha ⟨b, hb⟩
      obtain ⟨w, u_sub, rfl⟩ := hmem_ord'_form a ha
      rw [hleafOf_eq w u_sub] at hb
      set u_full : {x : TVertex k' // tHeight x = h} :=
        ⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩
      cases b with
      | inl x => dsimp only [ι, Sum.elim, RVert] at hb; cases hb
      | inr pb =>
        rcases pb with ⟨wb, zb⟩
        dsimp only [ι, Sum.elim] at hb
        cases hzb : zb.1 with
        | inl _ => rw [hzb] at hb; dsimp only [embedRVert, RVert] at hb; cases hb
        | inr q =>
          rcases q with ⟨ub, yb⟩
          rw [hzb] at hb
          dsimp only [embedRVert, RVert] at hb
          injection hb with hsig
          have hu_eq := congrArg Sigma.fst hsig
          have hy_eq := (Sigma.mk.inj hsig).2
          have hpair := embedSub_injective hk_le (a₁ := (wb, ub.1)) (a₂ := (w, u_sub.1))
            (congrArg Subtype.val hu_eq)
          have hwb : wb = w := congrArg Prod.fst hpair
          have hub : ub = u_sub := Subtype.ext (congrArg Prod.snd hpair)
          subst wb; subst ub
          have hyb : yb = (leafEnum u_full rFin).1 := eq_of_heq hy_eq
          -- But zb.1 is an f_w-ancestor of some p_sub w u', hence a replFather-ancestor of p_sub w u'
          rcases zb.2 with ⟨u', hu'⟩
          have hdesc0 := pfFold_isDesc hu'
          rw [hzb, hyb] at hdesc0
          rcases hdesc0 with ⟨d, hd⟩
          cases d with
          | zero =>
            dsimp only [anc, p_sub, RVert] at hd
            injection hd with hsum
            injection hsum with hsig2
            have hu'eq : u' = u_sub := congrArg Sigma.fst hsig2
            subst hu'eq
            have hqeq : q_of u_full = (leafEnum u_full rFin).1 := eq_of_heq (Sigma.mk.inj hsig2).2
            exact (leafEnum u_full rFin).2 (leafEnum u_full rFin).1 (hqeq ▸ hq_of u_full)
          | succ d' =>
            have hpd0 : IsProperDesc (replFather (restrictRep hk_le rep w))
                (p_sub w u') (.inr ⟨u_sub, (leafEnum u_full rFin).1⟩) := ⟨d' + 1, Nat.succ_pos _, hd⟩
            obtain ⟨rfl, hpdR⟩ := isProperDesc_replFather_inr (restrictRep hk_le rep w) hpd0
            rcases hpdR with ⟨e, hepos, he⟩
            cases e with
            | zero => omega
            | succ e' =>
              dsimp only [anc, restrictRep] at he
              cases hprev : anc (rep.R u_full).father (q_of u_full) e' with
              | none => rw [hprev] at he; dsimp only [Option.bind] at he; cases he
              | some prev =>
                rw [hprev] at he
                dsimp only [Option.bind] at he
                exact (leafEnum u_full rFin).2 prev he
    have hfat_ord' : ∀ a ∈ ord', f1 (leafOf a) = some (ι a) := by
      intro a ha
      obtain ⟨w, u_sub, rfl⟩ := hmem_ord'_form a ha
      rw [hleafOf_eq w u_sub]
      set u_full : {x : TVertex k' // tHeight x = h} :=
        ⟨embedSub hk_le w u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩
      have hleaf_v : IsLeaf (replFather rep) (.inr ⟨u_full, (leafEnum u_full rFin).1⟩) :=
        (isLeaf_replFather_iff rep (by omega) _).mpr ⟨u_full, _, rfl, (leafEnum u_full rFin).2⟩
      have hnot_in_ord1 : (Sum.inr ⟨u_full, (leafEnum u_full rFin).1⟩ : RVert rep) ∉ ord1 := by
        intro hmem_ord1
        have h1 := (hord1_mem _).mp hmem_ord1
        rcases h1 with ⟨u', i', hi', heq⟩
        dsimp only [RVert] at heq
        injection heq with hsig
        have hu' : u_full = u' := congrArg Sigma.fst hsig
        subst hu'
        have hli : (leafEnum u_full rFin).1 = (leafEnum u_full i').1 := eq_of_heq (Sigma.mk.inj hsig).2
        have hi_eq : rFin = i' := (leafEnum u_full).injective (Subtype.ext hli)
        have : r = i'.1 := congrArg Fin.val hi_eq
        omega
      have hf1_eq := (pfFold_eq_on_unvisited_leaf (c := c + 1) (Nat.succ_pos c) hleaf_v hnot_in_ord1).2
      exact hf1_eq.trans (by dsimp only [replFather, ι, Sum.elim, embedRVert, p_sub]; rw [hq_of u_full])
    have hinj_ord' : ∀ a₁ ∈ ord', ∀ a₂ ∈ ord', leafOf a₁ = leafOf a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨w₁, u₁, rfl⟩ := hmem_ord'_form a₁ ha₁
      obtain ⟨w₂, u₂, rfl⟩ := hmem_ord'_form a₂ ha₂
      rw [hleafOf_eq w₁ u₁, hleafOf_eq w₂ u₂] at heq
      dsimp only [RVert] at heq
      injection heq with hsig
      have hpair := embedSub_injective hk_le (a₁ := (w₁, u₁.1)) (a₂ := (w₂, u₂.1))
        (congrArg Subtype.val (congrArg Sigma.fst hsig))
      have hw : w₁ = w₂ := congrArg Prod.fst hpair
      have hu : u₁ = u₂ := Subtype.ext (congrArg Prod.snd hpair)
      subst hw; subst hu; rfl
    let ord2 : List (RVert rep) := ord'.map leafOf
    have hord2_seq : PFSeq (c + 1) ord2 f1 :=
      pfSeq_lift_one hι_inj hι_eq hord'_seq hnot_range hfat_ord' hinj_ord' hord'_nd
    have hord2_nd : ord2.Nodup :=
      List.nodup_map_iff_inj_on hord'_nd |>.mpr (fun a ha b hb => hinj_ord' a ha b hb)
    have hord2_mem : ∀ v : RVert rep, v ∈ ord2 ↔
        ∃ u : {x : TVertex k' // tHeight x = h}, v = .inr ⟨u, (leafEnum u rFin).1⟩ := by
      intro v
      simp only [ord2, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨w, u_sub, rfl⟩ := hmem_ord'_form a ha
        rw [hleafOf_eq w u_sub]
        exact ⟨_, rfl⟩
      · rintro ⟨u, rfl⟩
        have hule : tHeight u.1 ≤ k_r := by rw [u.2]; omega
        let p := splitSub hk_le u.1 hule
        have hu_eq : embedSub hk_le p.1 p.2 = u.1 := embedSub_splitSub hk_le u.1 hule
        have hu_h : tHeight p.2 = h := by
          have := tHeight_embedSub hk_le p.1 p.2
          rw [hu_eq, u.2] at this; exact this.symm
        let u_sub : {x : TVertex k_r // tHeight x = h} := ⟨p.2, hu_h⟩
        let a : RVert rep' := .inr ⟨p.1, ⟨p_sub p.1 u_sub, ⟨u_sub, ⟨0, rfl⟩⟩⟩⟩
        have ha_mem : a ∈ ord' := by
          rw [← hord'_leaf a, isLeaf_replFather_iff rep' hk_le]
          exact ⟨p.1, _, rfl, (hR'_leaf p.1 _).mpr ⟨u_sub, rfl⟩⟩
        refine ⟨a, ha_mem, ?_⟩
        rw [hleafOf_eq p.1 u_sub]
        have hu_sub_eq : (⟨embedSub hk_le p.1 u_sub.1, by rw [tHeight_embedSub]; exact u_sub.2⟩ :
            {x : TVertex k' // tHeight x = h}) = u := Subtype.ext hu_eq
        have hcongr : ∀ (a b : {x : TVertex k' // tHeight x = h}), a = b →
            (Sum.inr ⟨a, (leafEnum a rFin).1⟩ : RVert rep) = Sum.inr ⟨b, (leafEnum b rFin).1⟩ :=
          fun _ _ h => by subst h; rfl
        exact hcongr _ _ hu_sub_eq
    have hdisj12 : ∀ a ∈ ord1, ∀ b ∈ ord2, a ≠ b := by
      intro a hv1 b hv2 hab
      subst hab
      rw [hord1_mem] at hv1
      rw [hord2_mem] at hv2
      rcases hv1 with ⟨u1, i1, hi1, rfl⟩
      rcases hv2 with ⟨u2, heq⟩
      dsimp only [RVert] at heq
      injection heq with hsig
      have hu : u1 = u2 := congrArg Sigma.fst hsig
      subst hu
      have hli : (leafEnum u1 i1).1 = (leafEnum u1 rFin).1 := eq_of_heq (Sigma.mk.inj hsig).2
      have hi_eq : i1 = rFin := (leafEnum u1).injective (Subtype.ext hli)
      have : i1.1 = r := congrArg Fin.val hi_eq
      omega
    refine ⟨ord1 ++ ord2, List.nodup_append.mpr ⟨hord1_nd, hord2_nd, hdisj12⟩, ?_, ?_⟩
    · intro v
      rw [List.mem_append, hord1_mem, hord2_mem]
      constructor
      · rintro (⟨u, i, hi, rfl⟩ | ⟨u, rfl⟩)
        · exact ⟨u, i, by omega, rfl⟩
        · exact ⟨u, rFin, by simp [rFin], rfl⟩
      · rintro ⟨u, i, hi, rfl⟩
        by_cases hlt : i.1 < r
        · left; exact ⟨u, i, hlt, rfl⟩
        · right
          have hieq : i = rFin := Fin.ext (by simp [rFin]; omega)
          subst hieq; exact ⟨u, rfl⟩
    · rw [pfSeq_append]
      exact ⟨hord1_seq, hord2_seq⟩

lemma exists_dProp (c : ℕ) (hc : 0 < c) :
    ∀ l h : ℕ, 0 < l → 0 < h → ∃ k : ℕ, DProp c l h k := by
  induction c, hc using Nat.le_induction with
  | base =>
    intro l h _ _
    exact ⟨h, dProp_one l h⟩
  | succ c hc ih =>
    intro l h hl hh
    obtain ⟨k, hhk, hrounds⟩ := dProp_succ_rounds c l h hc hl hh ih l (le_refl l)
    refine ⟨k, le_of_lt hhk, ?_⟩
    intro rep
    classical
    haveI : ∀ u, Finite (rep.R u).V := fun u => (rep.R u).finite
    have hEnum : ∀ u : {x : TVertex k // tHeight x = h},
        Nonempty (Fin l ≃ {v : (rep.R u).V // IsLeaf (rep.R u).father v}) := by
      intro u
      have hcard : Nat.card {v : (rep.R u).V // IsLeaf (rep.R u).father v} = l := rep.leaves u
      haveI : Fintype {v : (rep.R u).V // IsLeaf (rep.R u).father v} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hcard
      exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
    let leafEnum : ∀ u, Fin l ≃ {v : (rep.R u).V // IsLeaf (rep.R u).father v} :=
      fun u => Classical.choice (hEnum u)
    obtain ⟨ord, hnd, hmem, hseq⟩ := hrounds rep leafEnum
    refine ⟨ord, hnd, ?_, hseq⟩
    intro v
    rw [hmem, isLeaf_replFather_iff rep (le_of_lt hhk)]
    constructor
    · rintro ⟨u, y, rfl, hy⟩
      refine ⟨u, (leafEnum u).symm ⟨y, hy⟩, ((leafEnum u).symm ⟨y, hy⟩).2, ?_⟩
      simp; rfl
    · rintro ⟨u, i, _, rfl⟩
      exact ⟨u, (leafEnum u i).1, rfl, (leafEnum u i).2⟩

end SolLemma45

theorem solution (c l h : ℕ) (hc : 0 < c) (hl : 0 < l) (hh : 0 < h) :
    ∃ k : ℕ, IsD c l h k := by
  classical
  have hex := SolLemma45.exists_dProp c hc l h hl hh
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k' hk' => Nat.find_min hex hk'⟩
