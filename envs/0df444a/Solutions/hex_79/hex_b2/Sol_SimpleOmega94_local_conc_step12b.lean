-- Prove2me | solution 1 for SimpleOmega94.local_conc_step12b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:02:34.686901+00:00
-- url     : https://prove2.me/submissions/d2322327-d9db-4ba5-ab8a-98f42b37a230

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

open BigOperators SimpleOmega94
open scoped Classical

noncomputable section

private lemma list_map_eraseIdx_12 {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [List.eraseIdx_cons_succ, list_map_eraseIdx_12 f l i]

private lemma pfaffianList_map_pullback_12 {α β R : Type} [CommRing R]
    (f : α → β) (M : β → β → R) :
    ∀ l : List α, pfaffianList (fun x y => M (f x) (f y)) l = pfaffianList M (l.map f) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match l with
    | [] => simp [pfaffianList]
    | [a] => simp [pfaffianList]
    | a :: b :: rest =>
      let tl := b :: rest
      have hmap : List.map f (a :: b :: rest) = f a :: f b :: rest.map f := rfl
      rw [hmap, pfaffianList, pfaffianList]
      have hlen : (tl.map f).length = tl.length := List.length_map _
      change ∑ j : Fin tl.length, (-1 : R) ^ j.1 * M (f a) (f (tl.get j)) *
          pfaffianList (fun x y => M (f x) (f y)) (tl.eraseIdx j.1) =
        ∑ j : Fin (tl.map f).length, (-1 : R) ^ j.1 * M (f a) ((tl.map f).get j) *
          pfaffianList M ((tl.map f).eraseIdx j.1)
      refine Finset.sum_equiv (finCongr hlen.symm) (by simp) fun j _ => ?_
      have hget : (tl.map f).get (finCongr hlen.symm j) = f (tl.get j) := by
        simp [List.get_eq_getElem]
      have herase : (tl.map f).eraseIdx (finCongr hlen.symm j).1 = (tl.eraseIdx j.1).map f := by
        simpa using list_map_eraseIdx_12 f tl j.1
      rw [hget, herase]
      have hlt : (tl.eraseIdx j.1).length < n := by
        rw [← hn]
        have hj := j.2
        simp only [tl, List.length_eraseIdx, List.length_cons] at hj ⊢
        split_ifs
        omega
      rw [ih _ hlt _ rfl]
      rfl


private lemma nat_sq_sum_le_card_mul_sum_sq {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * ∑ x ∈ s, f x ≤ s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ s, 2 * f a * f x
          ≤ ∑ x ∈ s, ((f a) ^ 2 + (f x) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases le_total (f a) (f x) with hle | hle
            · have : (f x - f a) ^ 2 ≥ 0 := Nat.zero_le _
              have h1 : (f a) ^ 2 + (f x) ^ 2 = 2 * f a * f x + (f x - f a) ^ 2 := by
                zify [hle]; ring
              omega
            · have h1 : (f a) ^ 2 + (f x) ^ 2 = 2 * f a * f x + (f a - f x) ^ 2 := by
                zify [hle]; ring
              omega
        _ = s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    nlinarith


private lemma strictPart_zero_eq_empty (I : StrictPart 0) : I.1 = ∅ := by
  by_contra hne
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : 2 * m + 1 ≤ ∑ i ∈ I.1, (2 * i + 1) :=
    Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hm
  have h2 := I.2
  omega

private lemma list_finRange_add_12 (a b : ℕ) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro n hn1 hn2
    simp only [List.getElem_finRange]
    by_cases hlt : n < a
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      apply Fin.ext; simp; omega

private lemma pfaffianList_lift_prefix {K : Type} [Field K] {k₁ k₂ : ℕ}
    (z : Fin (k₁ + k₂) → K)
    (I₁ : Fin k₁ → Finset ℕ) (I : Fin (k₁ + k₂) → Finset ℕ)
    (h1 : ∀ i : Fin k₁, I (Fin.castAdd k₂ i) = I₁ i)
    (h2 : ∀ j : Fin k₂, I (Fin.natAdd k₁ j) = ∅) :
    pfaffianList (cauchyPairEntry z)
      (cauchyVerts (m := fun w => ∑ m ∈ I w, (2 * m + 1)) (fun w => ⟨I w, rfl⟩)) =
    pfaffianList (cauchyPairEntry (fun i : Fin k₁ => z (Fin.castAdd k₂ i)))
      (cauchyVerts (m := fun i => ∑ m ∈ I₁ i, (2 * m + 1)) (fun i => ⟨I₁ i, rfl⟩)) := by
  have hlist :
      cauchyVerts (m := fun w => ∑ m ∈ I w, (2 * m + 1)) (fun w => ⟨I w, rfl⟩) =
        (cauchyVerts (m := fun i => ∑ m ∈ I₁ i, (2 * m + 1)) (fun i => ⟨I₁ i, rfl⟩)).map
          (fun p => (Fin.castAdd k₂ p.1, p.2)) := by
    unfold cauchyVerts
    rw [list_finRange_add_12, List.flatMap_append]
    have hright :
        ((List.finRange k₂).map (Fin.natAdd k₁)).flatMap
          (fun s => ((I s).sort (· ≤ ·)).map fun g => (s, g)) = [] := by
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro j _
      simp [h2 j]
    rw [hright, List.append_nil, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [h1 i, List.map_map]
    rfl
  rw [hlist, ← pfaffianList_map_pullback_12 (fun p : Fin k₁ × ℕ => (Fin.castAdd k₂ p.1, p.2))]
  congr 1
  funext a b
  unfold cauchyPairEntry
  by_cases hab : a.1 = b.1
  · simp [hab]
  · have hab' : Fin.castAdd k₂ a.1 ≠ Fin.castAdd k₂ b.1 :=
      fun heq => hab (Fin.castAdd_injective _ _ heq)
    simp [hab, hab']

private lemma pfaffianList_lift_middle {K : Type} [Field K] {k₀ k₁ k₂ : ℕ}
    (z : Fin (k₀ + k₁ + k₂) → K)
    (I₁ : Fin k₁ → Finset ℕ) (I : Fin (k₀ + k₁ + k₂) → Finset ℕ)
    (h0 : ∀ i : Fin k₀, I ⟨i.1, by omega⟩ = ∅)
    (h1 : ∀ j : Fin k₁, I ⟨k₀ + j.1, by omega⟩ = I₁ j)
    (h2 : ∀ t : Fin k₂, I ⟨k₀ + k₁ + t.1, by omega⟩ = ∅) :
    pfaffianList (cauchyPairEntry z)
      (cauchyVerts (m := fun w => ∑ m ∈ I w, (2 * m + 1)) (fun w => ⟨I w, rfl⟩)) =
    pfaffianList (cauchyPairEntry (fun j : Fin k₁ => z ⟨k₀ + j.1, by omega⟩))
      (cauchyVerts (m := fun j => ∑ m ∈ I₁ j, (2 * m + 1)) (fun j => ⟨I₁ j, rfl⟩)) := by
  let emb : Fin k₁ → Fin (k₀ + k₁ + k₂) := fun j => ⟨k₀ + j.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have hlist :
      cauchyVerts (m := fun w => ∑ m ∈ I w, (2 * m + 1)) (fun w => ⟨I w, rfl⟩) =
        (cauchyVerts (m := fun j => ∑ m ∈ I₁ j, (2 * m + 1)) (fun j => ⟨I₁ j, rfl⟩)).map
          (fun p => (emb p.1, p.2)) := by
    unfold cauchyVerts
    rw [list_finRange_add_12, List.flatMap_append]
    have hright :
        ((List.finRange k₂).map (Fin.natAdd (k₀ + k₁))).flatMap
          (fun s => ((I s).sort (· ≤ ·)).map fun g => (s, g)) = [] := by
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro t _
      have ht : I (Fin.natAdd (k₀ + k₁) t) = ∅ := h2 t
      simp [ht]
    rw [hright, List.append_nil, List.flatMap_map]
    rw [list_finRange_add_12, List.flatMap_append]
    have hleft :
        ((List.finRange k₀).map (Fin.castAdd k₁)).flatMap
          (fun s => ((I (Fin.castAdd k₂ s)).sort (· ≤ ·)).map fun g => (Fin.castAdd k₂ s, g)) = [] := by
      rw [List.flatMap_map, List.flatMap_eq_nil_iff]
      intro i _
      have hi : I (Fin.castAdd k₂ (Fin.castAdd k₁ i)) = ∅ := h0 i
      simp [hi]
    rw [hleft, List.nil_append, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    dsimp only [Function.comp_apply]
    have hj : Fin.castAdd k₂ (Fin.natAdd k₀ j) = emb j := by
      apply Fin.ext; simp [emb]
    rw [hj, h1 j, List.map_map]
    rfl
  rw [hlist, ← pfaffianList_map_pullback_12 (fun p : Fin k₁ × ℕ => (emb p.1, p.2))]
  congr 1
  funext a b
  unfold cauchyPairEntry
  by_cases hab : a.1 = b.1
  · simp [hab]
  · have hab' : emb a.1 ≠ emb b.1 := fun heq => hab (hemb_inj heq)
    simp [hab, hab', emb]

private lemma sum_sel_pad {K : Type} [CommRing K] {selW selW_max : ℕ} (hle : selW ≤ selW_max)
    (f : (Fin selW → Bool) → K) :
    (∑ sel : Fin selW_max → Bool,
      (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then 1 else 0) *
        f (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩)) =
    ∑ sel' : Fin selW → Bool, f sel' := by
  let S : Finset (Fin selW_max → Bool) :=
    Finset.univ.filter fun sel => ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false
  have h1 :
      (∑ sel : Fin selW_max → Bool,
        (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then 1 else 0) *
          f (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩)) =
      ∑ sel ∈ S, f (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩) := by
    have hite : ∀ sel : Fin selW_max → Bool,
        (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then (1 : K) else 0) *
          f (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩) =
        if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then
          f (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
        else 0 := fun sel => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter]
  rw [h1]
  refine Finset.sum_bij (fun sel _ => fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1' := (Finset.mem_filter.mp hs₁).2
    have h2' := (Finset.mem_filter.mp hs₂).2
    funext i
    by_cases hi : i.1 < selW
    · exact congrFun heq ⟨i.1, hi⟩
    · rw [h1' i (Nat.le_of_not_lt hi), h2' i (Nat.le_of_not_lt hi)]
  · intro sel' _
    refine ⟨fun i => if hi : i.1 < selW then sel' ⟨i.1, hi⟩ else false, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      simp [Nat.not_lt.mpr hi]
    · funext i; simp [i.2]

private lemma prod_fin_mul_div_mod {K : Type} [CommMonoid K] {M_ch r₀ R : ℕ}
    (hr₀ : 0 < r₀) (hR : R = M_ch * r₀) (f : Fin M_ch → Fin r₀ → K) :
    (∏ j : Fin M_ch, ∏ sp : Fin r₀, f j sp) =
    ∏ sp : Fin R,
      f ⟨sp.1 / r₀, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq sp.2 (by rw [hR, mul_comm]))⟩
        ⟨sp.1 % r₀, Nat.mod_lt sp.1 hr₀⟩ := by
  rw [← Fintype.prod_prod_type']
  let eqv : Fin M_ch × Fin r₀ ≃ Fin R :=
    { toFun := fun p => ⟨p.1.1 * r₀ + p.2.1, by
        have hlt : p.1.1 * r₀ + p.2.1 < M_ch * r₀ := by
          have h1 := p.1.2; have h2 := p.2.2
          calc p.1.1 * r₀ + p.2.1 < p.1.1 * r₀ + r₀ := Nat.add_lt_add_left h2 _
            _ = (p.1.1 + 1) * r₀ := by ring
            _ ≤ M_ch * r₀ := Nat.mul_le_mul_right r₀ h1
        omega⟩
      invFun := fun sp =>
        (⟨sp.1 / r₀, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq sp.2 (by rw [hR, mul_comm]))⟩,
         ⟨sp.1 % r₀, Nat.mod_lt sp.1 hr₀⟩)
      left_inv := fun ⟨j, sp⟩ => by
        apply Prod.ext <;> apply Fin.ext
        · dsimp; rw [mul_comm, Nat.mul_add_div hr₀, Nat.div_eq_of_lt sp.2, add_zero]
        · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt sp.2]
      right_inv := fun sp => by
        apply Fin.ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod sp.1 r₀ }
  refine Fintype.prod_equiv eqv _ _ fun ⟨j, sp⟩ => ?_
  have h1 : (eqv (j, sp)).1 / r₀ = j.1 := by
    change (j.1 * r₀ + sp.1) / r₀ = j.1
    rw [mul_comm, Nat.mul_add_div hr₀, Nat.div_eq_of_lt sp.2, add_zero]
  have h2 : (eqv (j, sp)).1 % r₀ = sp.1 := by
    change (j.1 * r₀ + sp.1) % r₀ = sp.1
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt sp.2]
  have hj : (⟨(eqv (j, sp)).1 / r₀,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (eqv (j, sp)).2 (by rw [hR, mul_comm]))⟩ : Fin M_ch) = j :=
    Fin.ext h1
  have hsp : (⟨(eqv (j, sp)).1 % r₀, Nat.mod_lt (eqv (j, sp)).1 hr₀⟩ : Fin r₀) = sp :=
    Fin.ext h2
  rw [hj, hsp]

private lemma bundled_internal_edge_adj {D numHost numCols nExt numVerts numIntEdges : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (extDeg : Fin numVerts → ℕ)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (hInjLoc : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (hCol2 : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (hAdjSym : ∀ u v, adj u v = adj v u)
    (hBwSelf : ∀ u, inBundleW u u = 0)
    (hBwAdj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (hDeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (hExtPort : ∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b)
    (hCanon : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW u v') + j ∧
        wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) :
    ∀ v₁ p₁ v₂ p₂ e,
      wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
      hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true := by
  intro v₁ p₁ v₂ p₂ e hw₁ hw₂
  by_cases hsame : (⟨v₁, p₁⟩ : Σ v, Fin (deg v)) = ⟨v₂, p₂⟩
  · have hv : v₁ = v₂ := congrArg Sigma.fst hsame
    exact Or.inl (congrArg hostOf hv)
  -- `p₁` is an internal port, so `extDeg v₁ ≤ p₁.1`
  have hp₁_ge : extDeg v₁ ≤ p₁.1 := by
    by_contra hlt
    obtain ⟨b, hb⟩ := (hExtPort v₁ p₁).mp (Nat.lt_of_not_le hlt)
    rw [hw₁] at hb; cases hb
  -- Key map `key u = (col (hostOf u)).1 * (100 * D) + (locIdx u).1` is injective on `{u | 0 < inBundleW v₁ u}`
  let key (u : Fin numVerts) : ℕ := (col (hostOf u)).1 * (100 * D) + (locIdx u).1
  let nbrs : Finset (Fin numVerts) := Finset.univ.filter fun u => 0 < inBundleW v₁ u
  have hkey_inj : Set.InjOn key nbrs := by
    intro u₁ hu₁ u₂ hu₂ hkeq
    have hbw1 := (Finset.mem_filter.mp hu₁).2
    have hbw2 := (Finset.mem_filter.mp hu₂).2
    have h1 := hBwAdj v₁ u₁ hbw1
    have h2 := hBwAdj v₁ u₂ hbw2
    have hloc1 := (locIdx u₁).2; have hloc2 := (locIdx u₂).2
    have hcol_eq : col (hostOf u₁) = col (hostOf u₂) := by
      apply Fin.ext
      dsimp only [key] at hkeq
      have hdiv1 : (key u₁) / (100 * D) = (col (hostOf u₁)).1 := by
        dsimp only [key]; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hloc1, add_zero]
      have hdiv2 : (key u₂) / (100 * D) = (col (hostOf u₂)).1 := by
        dsimp only [key]; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hloc2, add_zero]
      rw [← hdiv1, ← hdiv2]; dsimp only [key]; rw [hkeq]
    have hhost_eq : hostOf u₁ = hostOf u₂ := by
      by_contra hne
      apply hCol2 (hostOf u₁) (hostOf u₂) hne _ hcol_eq
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.symm.trans h2)).elim
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inl (h2 ▸ (hAdjSym _ _ ▸ h1))
      · exact Or.inr ⟨hostOf v₁, hAdjSym _ _ ▸ h1, h2⟩
    have hloc_eq : locIdx u₁ = locIdx u₂ := by
      apply Fin.ext
      dsimp only [key] at hkeq
      rw [hhost_eq] at hkeq
      omega
    exact hInjLoc u₁ u₂ hhost_eq hloc_eq
  -- Find `u ∈ nbrs` and `j < inBundleW v₁ u` matching `p₁.1 - extDeg v₁`
  have hsum_nbrs : (∑ u ∈ nbrs, inBundleW v₁ u) = ∑ u : Fin numVerts, inBundleW v₁ u := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hu
    exact hu
  have hrem_lt : p₁.1 - extDeg v₁ < ∑ u ∈ nbrs, inBundleW v₁ u := by
    have hp1_lt := lt_of_lt_of_eq p₁.2 (hDeg v₁)
    rw [← hsum_nbrs] at hp1_lt; omega
  have hex_uj : ∃ u ∈ nbrs,
      (∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v₁ u') ≤ p₁.1 - extDeg v₁ ∧
      p₁.1 - extDeg v₁ <
        (∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v₁ u') + inBundleW v₁ u := by
    -- Pick `u ∈ nbrs` with minimal `key u` such that `∑_{key u' ≤ key u} > p₁.1 - extDeg v₁`
    let good : Finset (Fin numVerts) := nbrs.filter fun u =>
      p₁.1 - extDeg v₁ < ∑ u' ∈ nbrs.filter (fun u' => key u' ≤ key u), inBundleW v₁ u'
    have hgood_ne : good.Nonempty := by
      have hnbrs_ne : nbrs.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hrem_lt; omega
      obtain ⟨u_max, hu_max, hmax⟩ := Finset.exists_max_image nbrs key hnbrs_ne
      refine ⟨u_max, Finset.mem_filter.mpr ⟨hu_max, ?_⟩⟩
      have hfilt_eq : nbrs.filter (fun u' => key u' ≤ key u_max) = nbrs := by
        ext u'; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hmax u'
      rw [hfilt_eq]; exact hrem_lt
    obtain ⟨u, hu_good, hu_min⟩ := Finset.exists_min_image good key hgood_ne
    have hu_nbr : u ∈ nbrs := (Finset.mem_filter.mp hu_good).1
    have hu_gt := (Finset.mem_filter.mp hu_good).2
    have hsplit_le :
        (∑ u' ∈ nbrs.filter (fun u' => key u' ≤ key u), inBundleW v₁ u') =
          (∑ u' ∈ nbrs.filter (fun u' => key u' < key u), inBundleW v₁ u') + inBundleW v₁ u := by
      have hpart : nbrs.filter (fun u' => key u' ≤ key u) =
          insert u (nbrs.filter (fun u' => key u' < key u)) := by
        ext u'
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hu', hle⟩
          by_cases hlt : key u' < key u
          · exact Or.inr ⟨hu', hlt⟩
          · exact Or.inl (hkey_inj hu' hu_nbr (by omega))
        · rintro (rfl | ⟨hu', hlt⟩)
          · exact ⟨hu_nbr, le_refl _⟩
          · exact ⟨hu', le_of_lt hlt⟩
      rw [hpart, Finset.sum_insert (by simp), add_comm]
    have hfilt_univ :
        (∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v₁ u') =
          ∑ u' ∈ nbrs.filter (fun u' => key u' < key u), inBundleW v₁ u' := by
      symm
      refine Finset.sum_subset (fun x hx => ?_) fun x hx hnot => ?_
      · simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
      · simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        have : ¬ 0 < inBundleW v₁ x := fun hpos => hnot ⟨hpos, hx⟩
        omega
    have hlt_le : (∑ u' ∈ nbrs.filter (fun u' => key u' < key u), inBundleW v₁ u') ≤
        p₁.1 - extDeg v₁ := by
      by_cases hlt_ne : (nbrs.filter (fun u' => key u' < key u)).Nonempty
      · obtain ⟨u₀, hu₀, hmax₀⟩ := Finset.exists_max_image _ key hlt_ne
        have hu₀_nbr : u₀ ∈ nbrs := (Finset.mem_filter.mp hu₀).1
        have hu₀_lt : key u₀ < key u := (Finset.mem_filter.mp hu₀).2
        have hu₀_not : u₀ ∉ good := fun h => by
          have := hu_min u₀ h; omega
        simp only [good, Finset.mem_filter, hu₀_nbr, true_and, not_lt] at hu₀_not
        have hsub : nbrs.filter (fun u' => key u' < key u) ⊆
            nbrs.filter (fun u' => key u' ≤ key u₀) := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hmax₀ x hx⟩
        exact le_trans (Finset.sum_le_sum_of_subset hsub) hu₀_not
      · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
        rw [hlt_ne, Finset.sum_empty]; exact Nat.zero_le _
    exact ⟨u, hu_nbr, by rw [hfilt_univ]; exact hlt_le,
      by rw [hfilt_univ, ← hsplit_le]; exact hu_gt⟩
  obtain ⟨u, hu_nbr, hlo, hhi⟩ := hex_uj
  let off := ∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v₁ u'
  let j := p₁.1 - extDeg v₁ - off
  have hj_lt : j < inBundleW v₁ u := by omega
  obtain ⟨e', pv, pu, hpv, hpu, hwv, hwu⟩ := hCanon v₁ u j hj_lt
  have hoff_eq : off = ∑ u' ∈ Finset.univ.filter (fun u' =>
      (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
      (col (hostOf u)).1 * (100 * D) + (locIdx u).1), inBundleW v₁ u' := rfl
  have hpv_eq : pv = p₁ := Fin.ext (by rw [← hoff_eq] at hpv; dsimp only [j] at hpv; omega)
  subst hpv_eq
  have he_eq : e' = e := by rw [hw₁] at hwv; exact Sum.inl.inj hwv.symm
  subst he_eq
  have hne_vu : v₁ ≠ u := fun h => by
    subst h; have := (Finset.mem_filter.mp hu_nbr).2; rw [hBwSelf] at this; omega
  have hpair_ne : (⟨v₁, pv⟩ : Σ v, Fin (deg v)) ≠ ⟨u, pu⟩ :=
    fun h => hne_vu (congrArg Sigma.fst h)
  -- Since `card {vp | wire vp = inl e'} ≤ 2`, `(v₂, p₂)` must be `(u, pu)`!
  let Eset := Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
    wire vp.1 vp.2 = Sum.inl e'
  have hmem1 : (⟨v₁, pv⟩ : Σ v, Fin (deg v)) ∈ Eset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
  have hmemu : (⟨u, pu⟩ : Σ v, Fin (deg v)) ∈ Eset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
  have hmem2 : (⟨v₂, p₂⟩ : Σ v, Fin (deg v)) ∈ Eset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂⟩
  have h2_eq_u : (⟨v₂, p₂⟩ : Σ v, Fin (deg v)) = ⟨u, pu⟩ := by
    by_contra hne2u
    have h3 : ({⟨v₁, pv⟩, ⟨u, pu⟩, ⟨v₂, p₂⟩} : Finset (Σ v, Fin (deg v))) ⊆ Eset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hne_u2 : (⟨u, pu⟩ : Σ v, Fin (deg v)) ≠ ⟨v₂, p₂⟩ := Ne.symm hne2u
    have hcard3 : ({⟨v₁, pv⟩, ⟨u, pu⟩, ⟨v₂, p₂⟩} : Finset (Σ v, Fin (deg v))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_u2]
      · simp [hpair_ne, hsame]
    have hle2 : Eset.card ≤ 2 := hInt e'
    have hge3 : 3 ≤ Eset.card := hcard3 ▸ Finset.card_le_card h3
    omega
  have hv2 : v₂ = u := congrArg Sigma.fst h2_eq_u
  subst hv2
  exact hBwAdj v₁ v₂ (Finset.mem_filter.mp hu_nbr).2

private lemma seam_energy_sum_bound {D W R T H_en numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (hostOf : Fin numVerts → Fin numHost)
    (inBundleW' : Fin numVerts → Fin numVerts → ℕ)
    (hVertsCell : ∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D)
    (hVertEn : T * (∑ v : Fin numVerts, 8 * R * (∑ u : Fin numVerts, inBundleW' v u / R) ^ 2) ≤
      65 * W * H_en) :
    let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    T * (∑ e : SeamIdx, 8 * R * (qSeam' e) ^ 2) ≤ 17688 * D * W * (2 * H_en) := by
  intro SeamIdx qSeam'
  let qV' (v : Fin numVerts) : ℕ := ∑ u : Fin numVerts, inBundleW' v u / R
  -- Group seams by `e.1.1`
  have hgroup :
      (∑ e : SeamIdx, (qSeam' e) ^ 2) =
        ∑ h : Fin numHost, ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hcell : ∀ h : Fin numHost,
      (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2) ≤
        (100 * D) * ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), (qV' v) ^ 2 := by
    intro h
    have hsum_le :
        (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), qSeam' e) ≤
          ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), qV' v := by
      dsimp only [qSeam']
      have hswap :
          (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h),
            ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW' v u / R) =
          ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h),
            ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h),
              ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW' v u / R := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 : e.1.1 = h := (Finset.mem_filter.mp he).2
        rw [he1]
      rw [hswap]
      refine Finset.sum_le_sum fun v _ => ?_
      -- Distinct `e` with `e.1.1 = h` have distinct `e.1.2`, so the `u` fibers are disjoint!
      have hdisj :
          (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h),
            ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2), inBundleW' v u / R) ≤
          ∑ h' : Fin numHost,
            ∑ u ∈ Finset.univ.filter (fun u => hostOf u = h'), inBundleW' v u / R := by
        let f : SeamIdx → Fin numHost := fun e => e.1.2
        have hinj : Set.InjOn f (Finset.univ.filter fun e : SeamIdx => e.1.1 = h) := by
          intro e₁ he₁ e₂ he₂ heq
          have h1 : e₁.1.1 = h := (Finset.mem_filter.mp he₁).2
          have h2 : e₂.1.1 = h := (Finset.mem_filter.mp he₂).2
          exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
        rw [← Finset.sum_image (f := fun h' => ∑ u ∈ Finset.univ.filter (fun u => hostOf u = h'),
          inBundleW' v u / R) hinj]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      refine le_trans hdisj ?_
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    have hsq_sum :
        (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2) ≤
          (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), qSeam' e) ^ 2 := by
      calc
        ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2
          = ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), qSeam' e * qSeam' e :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h),
              qSeam' e * (∑ e' ∈ Finset.univ.filter (fun e' : SeamIdx => e'.1.1 = h), qSeam' e') :=
            Finset.sum_le_sum fun e he => Nat.mul_le_mul_left _
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
        _ = (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), qSeam' e) ^ 2 := by
            rw [← Finset.sum_mul, sq]
    have hcs := nat_sq_sum_le_card_mul_sum_sq
      (Finset.univ.filter fun v : Fin numVerts => hostOf v = h) qV'
    calc
      ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2
        ≤ (∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), qSeam' e) ^ 2 := hsq_sum
      _ ≤ (∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), qV' v) ^ 2 :=
          Nat.pow_le_pow_left hsum_le 2
      _ ≤ (Finset.univ.filter fun v => hostOf v = h).card *
            ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), (qV' v) ^ 2 := hcs
      _ ≤ (100 * D) * ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), (qV' v) ^ 2 :=
          Nat.mul_le_mul_right _ (hVertsCell h)
  have htot :
      (∑ e : SeamIdx, (qSeam' e) ^ 2) ≤ (100 * D) * ∑ v : Fin numVerts, (qV' v) ^ 2 := by
    rw [hgroup]
    calc
      ∑ h : Fin numHost, ∑ e ∈ Finset.univ.filter (fun e : SeamIdx => e.1.1 = h), (qSeam' e) ^ 2
        ≤ ∑ h : Fin numHost, (100 * D) *
            ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), (qV' v) ^ 2 :=
          Finset.sum_le_sum fun h _ => hcell h
      _ = (100 * D) * ∑ h : Fin numHost,
            ∑ v ∈ Finset.univ.filter (fun v => hostOf v = h), (qV' v) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (100 * D) * ∑ v : Fin numVerts, (qV' v) ^ 2 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  calc
    T * (∑ e : SeamIdx, 8 * R * (qSeam' e) ^ 2)
      = 8 * R * T * ∑ e : SeamIdx, (qSeam' e) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 8 * R * T * ((100 * D) * ∑ v : Fin numVerts, (qV' v) ^ 2) := Nat.mul_le_mul_left _ htot
    _ = (100 * D) * (T * ∑ v : Fin numVerts, 8 * R * (qV' v) ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (100 * D) * (65 * W * H_en) := Nat.mul_le_mul_left _ hVertEn
    _ = 6500 * (D * W * H_en) := by ring
    _ ≤ 35376 * (D * W * H_en) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 17688 * D * W * (2 * H_en) := by ring

private lemma sum_prod_occ_extend_12d {K : Type} [CommRing K]
    {numHost : ℕ} {α β γ₁ γ₂ γ₃ γ₄ : Type}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃] [Fintype γ₄]
    (occ : Fin numHost → Bool)
    (P₁ : Fin numHost → γ₁ → Prop) (P₂ : Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → Prop)
    (z₁ : γ₁) (z₂ : γ₂) (z₃ : γ₃) (z₄ : γ₄)
    (Q₁ : γ₁ → Prop) (Q₂ : γ₂ → Prop) (Q₃ : γ₃ → Prop) (Q₄ : γ₄ → Prop)
    (hQ₁ : ∀ x, Q₁ x ↔ x = z₁) (hQ₂ : ∀ x, Q₂ x ↔ x = z₂)
    (hQ₃ : ∀ x, Q₃ x ↔ x = z₃) (hQ₄ : ∀ x, Q₄ x ↔ x = z₄)
    (bulk : β → K) (lhsCell : α → β → Fin numHost → K)
    (rhsCell : α → β → Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → K)
    (hEq : ∀ a b h, occ h = true →
      lhsCell a b h =
        ∑ c₁ : γ₁, ∑ c₂ : γ₂, ∑ c₃ : γ₃, ∑ c₄ : γ₄,
          if P₁ h c₁ ∧ P₂ h c₁ c₂ c₃ c₄ then rhsCell a b h c₁ c₂ c₃ c₄ else 0) :
    (∑ b : β, bulk b * ∑ a : α, ∏ h ∈ Finset.univ.filter (fun h => occ h = true), lhsCell a b h) =
    ∑ c₁ : Fin numHost → γ₁, ∑ c₂ : Fin numHost → γ₂,
      ∑ c₃ : Fin numHost → γ₃, ∑ c₄ : Fin numHost → γ₄,
        if (∀ h : Fin numHost,
              if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
              else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)) then
          ∑ a : α, ∑ b : β, bulk b *
            ∏ h ∈ Finset.univ.filter (fun h => occ h = true),
              rhsCell a b h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
        else 0 := by
  let Occ := Finset.univ.filter fun h : Fin numHost => occ h = true
  have hProd : ∀ (a : α) (b : β),
      (∏ h ∈ Occ, lhsCell a b h) =
      ∑ c₁ : Fin numHost → γ₁, ∑ c₂ : Fin numHost → γ₂,
        ∑ c₃ : Fin numHost → γ₃, ∑ c₄ : Fin numHost → γ₄,
          if (∀ h : Fin numHost,
                if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
                else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)) then
            ∏ h ∈ Occ, rhsCell a b h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
          else 0 := by
    intro a b
    let ct (h : Fin numHost) (x₁ : γ₁) (x₂ : γ₂) (x₃ : γ₃) (x₄ : γ₄) : K :=
      if occ h = true then
        if P₁ h x₁ ∧ P₂ h x₁ x₂ x₃ x₄ then rhsCell a b h x₁ x₂ x₃ x₄ else 0
      else
        if Q₁ x₁ ∧ Q₂ x₂ ∧ Q₃ x₃ ∧ Q₄ x₄ then 1 else 0
    have hunocc : ∀ h : Fin numHost, occ h ≠ true →
        (∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ct h x₁ x₂ x₃ x₄) = 1 := by
      intro h hnot
      rw [Finset.sum_eq_single z₁]
      · rw [Finset.sum_eq_single z₂]
        · rw [Finset.sum_eq_single z₃]
          · rw [Finset.sum_eq_single z₄]
            · simp [ct, hnot, (hQ₁ _).mpr rfl, (hQ₂ _).mpr rfl, (hQ₃ _).mpr rfl, (hQ₄ _).mpr rfl]
            · intro x _ hne; simp [ct, hnot, hQ₄, hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hne
            exact Finset.sum_eq_zero fun _ _ => by simp [ct, hnot, hQ₃, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro x _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ct, hnot, hQ₂, hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [ct, hnot, hQ₁, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h1 : (∏ h ∈ Occ, lhsCell a b h) =
        ∏ h : Fin numHost, ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ct h x₁ x₂ x₃ x₄ := by
      rw [← Finset.prod_subset (Finset.subset_univ Occ) fun h _ hnot =>
        hunocc h fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)]
      refine Finset.prod_congr rfl fun h hh => ?_
      have hocc : occ h = true := (Finset.mem_filter.mp hh).2
      rw [hEq a b h hocc]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [ct, hocc]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₃ _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₄ _ => ?_
    by_cases hAll : ∀ h : Fin numHost,
        if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
        else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)
    · rw [if_pos hAll]
      rw [← Finset.prod_subset (Finset.subset_univ Occ) fun h _ hnot => by
        have hf : occ h ≠ true := fun ht => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        have hh := hAll h; rw [if_neg hf] at hh
        simp only [ct, if_neg hf, if_pos hh]]
      refine Finset.prod_congr rfl fun h hh => ?_
      have hocc : occ h = true := (Finset.mem_filter.mp hh).2
      have hh := hAll h; rw [if_pos hocc] at hh
      simp only [ct, if_pos hocc, if_pos hh]
    · rw [if_neg hAll]
      push Not at hAll
      obtain ⟨h₀, hh₀⟩ := hAll
      refine Finset.prod_eq_zero (Finset.mem_univ h₀) ?_
      by_cases hocc : occ h₀ = true
      · rw [if_pos hocc] at hh₀; simp only [ct, if_pos hocc, if_neg hh₀]
      · rw [if_neg hocc] at hh₀; simp only [ct, if_neg hocc, if_neg hh₀]
  change (∑ b : β, bulk b * ∑ a : α, ∏ h ∈ Occ, lhsCell a b h) = _
  simp_rw [hProd, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₃ _ => ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₄ _ => ?_
  by_cases hAll : ∀ h : Fin numHost,
      if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
      else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)
  · simp only [if_pos hAll]; rfl
  · simp [if_neg hAll]

private lemma cell_chunk_lift_12d {K : Type} [Field K]
    {s_cell ν K_exp M_ch R_blk b P N_max_br N_gen M_B_max E_B_tot_cap selW selW_max : ℕ}
    (hν : 1 < ν) (hRblk : 1 ≤ R_blk) (hb : 1 ≤ b) (hselW : selW ≤ selW_max)
    (pts : Fin (s_cell + ν + K_exp) → K)
    (pt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (cpt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW_max → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (hcpt : ∀ hist s_br EA EB κ sel FA FB,
      cpt hist s_br EA EB κ sel FA FB =
        (if κ.1 = 0 then (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then (1 : K) else 0) else 1) *
        pt hist s_br EA EB κ (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hselW⟩) FA FB)
    (I_A : Fin (R_blk * M_ch * b) → Fin s_cell → Finset ℕ) :
    let R' := R_blk * M_ch
    let R := R' * b
    let BType := Fin ν → Fin (b + 1)
    let z_P : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ P
    let ξ_P : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ P
    let z_b : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ b
    let ξ_b : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ b
    let ξ : Fin ν → K := fun κ => pts ⟨s_cell + κ.1, by omega⟩
    (∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      if ∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk then
        ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
          ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
            ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
              if (∀ j : Fin M_ch,
                    (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                    (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                    (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
                ∏ j : Fin M_ch,
                  ∑ sel : Fin selW → Bool,
                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                        if ∀ (κ : Fin ν) (r : Fin R_blk),
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                          (∏ κ : Fin ν, pt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) *
                          (∏ sp : Fin (R_blk * b),
                            let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                              have hj := j.2; have hsp := sp.2
                              have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                              rw [hR]
                              calc j.1 * (R_blk * b) + sp.1 < j.1 * (R_blk * b) + R_blk * b := by omega
                                _ = (j.1 + 1) * (R_blk * b) := by ring
                                _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                              (cauchyVerts
                                (m := Fin.append
                                  (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append
                                    (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun i => ⟨I_A spFull i, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp : Fin (R_blk * b),
                            pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                              (cauchyVerts
                                (m := Fin.append (fun _ => 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun _ => ⟨∅, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp' : Fin (2 * R_blk),
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts
                                (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                        else 0
              else 0
      else 0) =
    ∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
        ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
          ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
            if (∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk) ∧
               (∀ j : Fin M_ch,
                 (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                 (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                 (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
              ∑ sel : Fin M_ch → Fin selW_max → Bool,
                ∑ F_A : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                  ∑ F_B : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                    if ∀ (j : Fin M_ch) (κ : Fin ν) (r : Fin R_blk),
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1, by omega⟩, (2 * m + 1)) % 2 =
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * m + 1)) % 2 then
                      let toCh (sp : Fin R) : Fin M_ch × Fin (R_blk * b) :=
                        (⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩,
                         ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      let toChB (sp' : Fin (2 * R')) : Fin M_ch × Fin (2 * R_blk) :=
                        (⟨sp'.1 / (2 * R_blk), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp'.2 (by dsimp only [R']; ring))⟩,
                         ⟨sp'.1 % (2 * R_blk), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      (∏ j : Fin M_ch, ∏ κ : Fin ν,
                        cpt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ (sel j) (F_A j κ) (F_B j κ)) *
                      (∏ sp : Fin R,
                        let spSite : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : w.1 < s_cell then I_A sp ⟨w.1, hw⟩
                          else if hw3 : w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ P))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSite w, (2 * m + 1))
                            (fun w => ⟨spSite w, rfl⟩))) *
                      (∏ sp : Fin R,
                        let spSiteO : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ b))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteO w, (2 * m + 1))
                            (fun w => ⟨spSiteO w, rfl⟩))) *
                      (∏ sp' : Fin (2 * R'),
                        let spSiteB : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toChB sp'
                            (F_B p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry pts)
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteB w, (2 * m + 1))
                            (fun w => ⟨spSiteB w, rfl⟩)))
                    else 0
            else 0 := by
  intro R' R BType z_P ξ_P z_b ξ_b ξ
  refine Finset.sum_congr rfl fun hist_h _ => ?_
  by_cases hhist : ∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk
  · rw [if_pos hhist]
    refine Finset.sum_congr rfl fun s_br_h _ =>
      Finset.sum_congr rfl fun E_A_h _ => Finset.sum_congr rfl fun E_B_h _ => ?_
    by_cases hE : ∀ j : Fin M_ch,
        (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
        (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
        (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)
    · rw [if_pos hE, if_pos ⟨hhist, hE⟩]
      have hpad_j : ∀ j : Fin M_ch,
          (∑ sel : Fin selW → Bool,
            ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
              ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                if ∀ (κ : Fin ν) (r : Fin R_blk),
                      (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                      (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                  (∏ κ : Fin ν, pt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) *
                  (∏ sp : Fin (R_blk * b),
                    let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                      have hj := j.2; have hsp := sp.2
                      have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                      rw [hR]
                      calc j.1 * (R_blk * b) + sp.1 < j.1 * (R_blk * b) + R_blk * b := by omega
                        _ = (j.1 + 1) * (R_blk * b) := by ring
                        _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                      (cauchyVerts
                        (m := Fin.append
                          (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                        (Fin.addCases
                          (motive := fun x => StrictPart (Fin.append
                            (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                            (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                          (fun i => ⟨I_A spFull i, by simp⟩)
                          (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                  (∏ sp : Fin (R_blk * b),
                    pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                      (cauchyVerts
                        (m := Fin.append (fun _ => 0)
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                        (Fin.addCases
                          (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                            (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                          (fun _ => ⟨∅, by simp⟩)
                          (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                  (∏ sp' : Fin (2 * R_blk),
                    pfaffianList (cauchyPairEntry ξ)
                      (cauchyVerts
                        (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                        (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                else 0) =
          ∑ sel : Fin selW_max → Bool,
            ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
              ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                if ∀ (κ : Fin ν) (r : Fin R_blk),
                      (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                      (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                  (∏ κ : Fin ν, cpt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) *
                  (∏ sp : Fin (R_blk * b),
                    let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                      have hj := j.2; have hsp := sp.2
                      have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                      rw [hR]
                      calc j.1 * (R_blk * b) + sp.1 < j.1 * (R_blk * b) + R_blk * b := by omega
                        _ = (j.1 + 1) * (R_blk * b) := by ring
                        _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                    pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                      (cauchyVerts
                        (m := Fin.append
                          (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                        (Fin.addCases
                          (motive := fun x => StrictPart (Fin.append
                            (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                            (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                          (fun i => ⟨I_A spFull i, by simp⟩)
                          (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                  (∏ sp : Fin (R_blk * b),
                    pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                      (cauchyVerts
                        (m := Fin.append (fun _ => 0)
                          (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                        (Fin.addCases
                          (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                            (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                          (fun _ => ⟨∅, by simp⟩)
                          (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                  (∏ sp' : Fin (2 * R_blk),
                    pfaffianList (cauchyPairEntry ξ)
                      (cauchyVerts
                        (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                        (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                else 0 := by
        intro j
        rw [← sum_sel_pad hselW]
        refine Finset.sum_congr rfl fun sel _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F_A _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F_B _ => ?_
        by_cases hpar : ∀ (κ : Fin ν) (r : Fin R_blk),
            (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
            (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2
        · rw [if_pos hpar, if_pos hpar]
          have hgate :
              (∏ κ : Fin ν, cpt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) =
              (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then 1 else 0) *
                ∏ κ : Fin ν, pt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ
                  (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hselW⟩) (F_A κ) (F_B κ) := by
            simp_rw [hcpt, Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_eq_single ⟨0, by omega⟩]
            · simp
            · intro κ _ hne; have : κ.1 ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          rw [hgate]; ring
        · rw [if_neg hpar, if_neg hpar]; simp
      simp_rw [hpad_j]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun sel _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun F_A _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun F_B _ => ?_
      by_cases hpar : ∀ (j : Fin M_ch) (κ : Fin ν) (r : Fin R_blk),
          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1, by omega⟩, (2 * m + 1)) % 2 =
          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * m + 1)) % 2
      · rw [if_pos hpar]
        rw [Finset.prod_congr rfl fun j _ => if_pos (hpar j)]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        · congr 1
          · congr 1
            have hR_eq : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
            rw [prod_fin_mul_div_mod (Nat.mul_pos (by omega) (by omega)) hR_eq]
            refine Finset.prod_congr rfl fun sp _ => ?_
            let spSite : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
              if hw : w.1 < s_cell then I_A sp ⟨w.1, hw⟩
              else if hw3 : w.1 < s_cell + ν then
                (F_A ⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩
                  ⟨w.1 - s_cell, by omega⟩).1
                  ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
              else ∅
            let I₁ : Fin (s_cell + ν) → Finset ℕ :=
              Fin.addCases (fun i => I_A sp i)
                (fun κ => (F_A ⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩ κ).1
                  ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
            have hlift := pfaffianList_lift_prefix (k₁ := s_cell + ν) (k₂ := K_exp)
              (fun w => (pts w) ^ P) I₁ spSite
              (fun w => by
                refine Fin.addCases (fun i => ?_) (fun κ => ?_) w
                · simp only [I₁, Fin.addCases_left, spSite, Fin.val_castAdd, dif_pos i.2]
                · simp only [I₁, Fin.addCases_right, spSite, Fin.val_castAdd, Fin.val_natAdd]
                  rw [dif_neg (by omega), dif_pos (by omega)]
                  have hsub : (⟨s_cell + κ.1 - s_cell, by omega⟩ : Fin ν) = κ := Fin.ext (by simp)
                  rw [hsub])
              (fun j => by simp only [spSite, Fin.val_natAdd]; rw [dif_neg (by omega), dif_neg (by omega)])
            rw [hlift]
            have hz_eq : (fun w : Fin (s_cell + ν) => (pts (Fin.castAdd K_exp w)) ^ P) =
                Fin.append z_P ξ_P := by
              funext w
              refine Fin.addCases (fun i => ?_) (fun κ => ?_) w
              · simp only [Fin.append_left, z_P]; rfl
              · simp only [Fin.append_right, ξ_P]; rfl
            rw [hz_eq]
            have hsp_rec : (⟨sp.1 / (R_blk * b) * (R_blk * b) + sp.1 % (R_blk * b), by
                have hdm : sp.1 / (R_blk * b) * (R_blk * b) + sp.1 % (R_blk * b) = sp.1 := by
                  rw [mul_comm]; exact Nat.div_add_mod sp.1 (R_blk * b)
                rw [hdm]; exact sp.2⟩ : Fin R) = sp := by
              apply Fin.ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod sp.1 (R_blk * b)
            congr 1; unfold cauchyVerts
            refine List.flatMap_congr fun w _ => ?_
            refine Fin.addCases (fun i => ?_) (fun κ => ?_) w
            · simp [I₁, hsp_rec]
            · simp [I₁]
          · have hR_eq : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
            rw [prod_fin_mul_div_mod (Nat.mul_pos (by omega) (by omega)) hR_eq]
            refine Finset.prod_congr rfl fun sp _ => ?_
            let spSiteO : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
              if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                (F_A ⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩
                  ⟨w.1 - s_cell, by omega⟩).1
                  ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
              else ∅
            let I₁ : Fin (s_cell + ν) → Finset ℕ :=
              Fin.addCases (fun _ => ∅)
                (fun κ => (F_A ⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                    (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩ κ).1
                  ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
            have hlift := pfaffianList_lift_prefix (k₁ := s_cell + ν) (k₂ := K_exp)
              (fun w => (pts w) ^ b) I₁ spSiteO
              (fun w => by
                refine Fin.addCases (fun i => ?_) (fun κ => ?_) w
                · simp only [I₁, Fin.addCases_left, spSiteO, Fin.val_castAdd]; rw [dif_neg (by omega)]
                · simp only [I₁, Fin.addCases_right, spSiteO, Fin.val_castAdd, Fin.val_natAdd]
                  rw [dif_pos (by omega)]
                  have hsub : (⟨s_cell + κ.1 - s_cell, by omega⟩ : Fin ν) = κ := Fin.ext (by simp)
                  rw [hsub])
              (fun j => by simp only [spSiteO, Fin.val_natAdd]; rw [dif_neg (by omega)])
            rw [hlift]
            have hz_eq : (fun w : Fin (s_cell + ν) => (pts (Fin.castAdd K_exp w)) ^ b) =
                Fin.append z_b ξ_b := by
              funext w
              refine Fin.addCases (fun i => ?_) (fun κ => ?_) w
              · simp only [Fin.append_left, z_b]; rfl
              · simp only [Fin.append_right, ξ_b]; rfl
            rw [hz_eq]
            congr 1; unfold cauchyVerts
            refine List.flatMap_congr fun w _ => ?_
            refine Fin.addCases (fun i => ?_) (fun κ => ?_) w <;> simp [I₁]
        · have h2R'_eq : 2 * R' = M_ch * (2 * R_blk) := by dsimp only [R']; ring
          rw [prod_fin_mul_div_mod (Nat.mul_pos (by omega) (by omega)) h2R'_eq]
          refine Finset.prod_congr rfl fun sp' _ => ?_
          let spSiteB : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
            if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
              (F_B ⟨sp'.1 / (2 * R_blk), Nat.div_lt_of_lt_mul
                  (lt_of_lt_of_eq sp'.2 (by dsimp only [R']; ring))⟩
                ⟨w.1 - s_cell, by omega⟩).1
                ⟨sp'.1 % (2 * R_blk), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
            else ∅
          have hlift := pfaffianList_lift_middle (k₀ := s_cell) (k₁ := ν) (k₂ := K_exp)
            pts (fun κ => (F_B ⟨sp'.1 / (2 * R_blk), Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq sp'.2 (by dsimp only [R']; ring))⟩ κ).1
              ⟨sp'.1 % (2 * R_blk), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
            spSiteB
            (fun i => by simp only [spSiteB]; rw [dif_neg (by omega)])
            (fun κ => by
              simp only [spSiteB]; rw [dif_pos (by omega)]
              have hsub : (⟨s_cell + κ.1 - s_cell, by omega⟩ : Fin ν) = κ := Fin.ext (by simp)
              rw [hsub])
            (fun t => by simp only [spSiteB]; rw [dif_neg (by omega)])
          rw [hlift]
      · rw [if_neg hpar]
        push Not at hpar
        obtain ⟨j₀, κ₀, r₀, hne⟩ := hpar
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [if_neg]; push Not; exact ⟨κ₀, r₀, hne⟩
    · rw [if_neg hE, if_neg (fun h => hE h.2)]
  · rw [if_neg hhist]
    symm
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by rw [if_neg (fun h => hhist h.1)]

/-! ## Section 4b: Modular `part12d` helper lemmas -/


end

/-! ## Top-level `solution` matching `SimpleOmega94.local_conc_step12b` -/

theorem solution :
    -- (12b.1) Bundled internal-edge adjacency
    (∀ {D numHost numCols nExt numVerts numIntEdges : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (col : Fin numHost → Fin numCols)
    (deg : Fin numVerts → ℕ)
    (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin (100 * D))
    (extDeg : Fin numVerts → ℕ)
    (inBundleW : Fin numVerts → Fin numVerts → ℕ)
    (_hInjLoc : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (_hCol2 : ∀ u v, u ≠ v →
      (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v)
    (_hAdjSym : ∀ u v, adj u v = adj v u)
    (_hBwSelf : ∀ u, inBundleW u u = 0)
    (_hBwAdj : ∀ u v, 0 < inBundleW u v → hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true)
    (_hDeg : ∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u)
    (_hExtPort : ∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b)
    (_hCanon : ∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
      ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
        pv.1 = extDeg v +
          (∑ u' ∈ Finset.univ.filter (fun u' =>
            (col (hostOf u')).1 * (100 * D) + (locIdx u').1 <
            (col (hostOf u)).1 * (100 * D) + (locIdx u).1),
            inBundleW v u') + j ∧
        pu.1 = extDeg u +
          (∑ v' ∈ Finset.univ.filter (fun v' =>
            (col (hostOf v')).1 * (100 * D) + (locIdx v').1 <
            (col (hostOf v)).1 * (100 * D) + (locIdx v).1),
            inBundleW u v') + j ∧
        wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e),
      ∀ v₁ p₁ v₂ p₂ e,
      wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
      hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
    -- (12b.2) Global seam energy sum bound
    (∀ {D W R T H_en numHost numVerts : ℕ}
    (adj : Fin numHost → Fin numHost → Bool)
    (hostOf : Fin numVerts → Fin numHost)
    (inBundleW' : Fin numVerts → Fin numVerts → ℕ)
    (hVertsCell : ∀ h : Fin numHost, (Finset.univ.filter fun v => hostOf v = h).card ≤ 100 * D)
    (hVertEn : T * (∑ v : Fin numVerts, 8 * R * (∑ u : Fin numVerts, inBundleW' v u / R) ^ 2) ≤
      65 * W * H_en),
      let SeamIdx := { e : Fin numHost × Fin numHost // e.1.1 < e.2.1 ∧ adj e.1 e.2 = true }
    let qSeam' (e : SeamIdx) : ℕ :=
      ∑ v ∈ Finset.univ.filter (fun v => hostOf v = e.1.1),
        ∑ u ∈ Finset.univ.filter (fun u => hostOf u = e.1.2),
          inBundleW' v u / R
    T * (∑ e : SeamIdx, 8 * R * (qSeam' e) ^ 2) ≤ 17688 * D * W * (2 * H_en)) ∧
    -- (12b.3) Occupied-cell sum/product extension
    (∀ {K : Type} [CommRing K]
    {numHost : ℕ} {α β γ₁ γ₂ γ₃ γ₄ : Type}
    [Fintype α] [Fintype β] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃] [Fintype γ₄]
    (occ : Fin numHost → Bool)
    (P₁ : Fin numHost → γ₁ → Prop) (P₂ : Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → Prop)
    (z₁ : γ₁) (z₂ : γ₂) (z₃ : γ₃) (z₄ : γ₄)
    (Q₁ : γ₁ → Prop) (Q₂ : γ₂ → Prop) (Q₃ : γ₃ → Prop) (Q₄ : γ₄ → Prop)
    (_hQ₁ : ∀ x, Q₁ x ↔ x = z₁) (_hQ₂ : ∀ x, Q₂ x ↔ x = z₂)
    (_hQ₃ : ∀ x, Q₃ x ↔ x = z₃) (_hQ₄ : ∀ x, Q₄ x ↔ x = z₄)
    (bulk : β → K) (lhsCell : α → β → Fin numHost → K)
    (rhsCell : α → β → Fin numHost → γ₁ → γ₂ → γ₃ → γ₄ → K)
    (_hEq : ∀ a b h, occ h = true →
      lhsCell a b h =
        ∑ c₁ : γ₁, ∑ c₂ : γ₂, ∑ c₃ : γ₃, ∑ c₄ : γ₄,
          if P₁ h c₁ ∧ P₂ h c₁ c₂ c₃ c₄ then rhsCell a b h c₁ c₂ c₃ c₄ else 0),
      (∑ b : β, bulk b * ∑ a : α, ∏ h ∈ Finset.univ.filter (fun h => occ h = true), lhsCell a b h) =
    ∑ c₁ : Fin numHost → γ₁, ∑ c₂ : Fin numHost → γ₂,
      ∑ c₃ : Fin numHost → γ₃, ∑ c₄ : Fin numHost → γ₄,
        if (∀ h : Fin numHost,
              if occ h = true then P₁ h (c₁ h) ∧ P₂ h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
              else Q₁ (c₁ h) ∧ Q₂ (c₂ h) ∧ Q₃ (c₃ h) ∧ Q₄ (c₄ h)) then
          ∑ a : α, ∑ b : β, bulk b *
            ∏ h ∈ Finset.univ.filter (fun h => occ h = true),
              rhsCell a b h (c₁ h) (c₂ h) (c₃ h) (c₄ h)
        else 0) ∧
    -- (12b.4) Single-cell chunk Pfaffian lift
    (∀ {K : Type} [Field K]
    {s_cell ν K_exp M_ch R_blk b P N_max_br N_gen M_B_max E_B_tot_cap selW selW_max : ℕ}
    (hν : 1 < ν) (hRblk : 1 ≤ R_blk) (hb : 1 ≤ b) (hselW : selW ≤ selW_max)
    (pts : Fin (s_cell + ν + K_exp) → K)
    (pt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (cpt :
      ∀ (_hist : (Fin ν → Fin (b + 1)) → Fin (R_blk + 1))
        (_s_br : (Fin ν → Fin (b + 1)) → Fin N_max_br)
        (E_A_ch : Fin ν → Fin (R_blk * b + 1))
        (E_B_ch : Fin ν → Fin (2 * R_blk * M_B_max + 1))
        (κ : Fin ν),
        (Fin selW_max → Bool) →
        StrictPartPow (R_blk * b) (E_A_ch κ).1 →
        StrictPartPow (2 * R_blk) (E_B_ch κ).1 → K)
    (_hcpt : ∀ hist s_br EA EB κ sel FA FB,
      cpt hist s_br EA EB κ sel FA FB =
        (if κ.1 = 0 then (if ∀ i : Fin selW_max, selW ≤ i.1 → sel i = false then (1 : K) else 0) else 1) *
        pt hist s_br EA EB κ (fun i : Fin selW => sel ⟨i.1, lt_of_lt_of_le i.2 hselW⟩) FA FB)
    (I_A : Fin (R_blk * M_ch * b) → Fin s_cell → Finset ℕ),
      let R' := R_blk * M_ch
    let R := R' * b
    let BType := Fin ν → Fin (b + 1)
    let z_P : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ P
    let ξ_P : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ P
    let z_b : Fin s_cell → K := fun i => (pts ⟨i.1, by omega⟩) ^ b
    let ξ_b : Fin ν → K := fun κ => (pts ⟨s_cell + κ.1, by omega⟩) ^ b
    let ξ : Fin ν → K := fun κ => pts ⟨s_cell + κ.1, by omega⟩
    (∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      if ∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk then
        ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
          ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
            ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
              if (∀ j : Fin M_ch,
                    (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                    (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                    (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
                ∏ j : Fin M_ch,
                  ∑ sel : Fin selW → Bool,
                    ∑ F_A : ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                      ∑ F_B : ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                        if ∀ (κ : Fin ν) (r : Fin R_blk),
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1, by omega⟩, (2 * x + 1)) % 2 =
                              (∑ x ∈ (F_B κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * x + 1)) % 2 then
                          (∏ κ : Fin ν, pt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ sel (F_A κ) (F_B κ)) *
                          (∏ sp : Fin (R_blk * b),
                            let spFull : Fin R := ⟨j.1 * (R_blk * b) + sp.1, by
                              have hj := j.2; have hsp := sp.2
                              have hR : R = M_ch * (R_blk * b) := by dsimp only [R, R']; ring
                              rw [hR]
                              calc j.1 * (R_blk * b) + sp.1 < j.1 * (R_blk * b) + R_blk * b := by omega
                                _ = (j.1 + 1) * (R_blk * b) := by ring
                                _ ≤ M_ch * (R_blk * b) := Nat.mul_le_mul_right _ hj⟩
                            pfaffianList (cauchyPairEntry (Fin.append z_P ξ_P))
                              (cauchyVerts
                                (m := Fin.append
                                  (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append
                                    (fun i => ∑ x ∈ I_A spFull i, (2 * x + 1))
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun i => ⟨I_A spFull i, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp : Fin (R_blk * b),
                            pfaffianList (cauchyPairEntry (Fin.append z_b ξ_b))
                              (cauchyVerts
                                (m := Fin.append (fun _ => 0)
                                  (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)))
                                (Fin.addCases
                                  (motive := fun x => StrictPart (Fin.append (fun _ => 0)
                                    (fun κ => ∑ x ∈ (F_A κ).1 sp, (2 * x + 1)) x))
                                  (fun _ => ⟨∅, by simp⟩)
                                  (fun κ => ⟨(F_A κ).1 sp, by simp⟩)))) *
                          (∏ sp' : Fin (2 * R_blk),
                            pfaffianList (cauchyPairEntry ξ)
                              (cauchyVerts
                                (m := fun κ => ∑ x ∈ (F_B κ).1 sp', (2 * x + 1))
                                (fun κ => ⟨(F_B κ).1 sp', rfl⟩)))
                        else 0
              else 0
      else 0) =
    ∑ hist_h : Fin M_ch → BType → Fin (R_blk + 1),
      ∑ s_br_h : Fin M_ch → BType → Fin N_max_br,
        ∑ E_A_h : Fin M_ch → Fin ν → Fin (R_blk * b + 1),
          ∑ E_B_h : Fin M_ch → Fin ν → Fin (2 * R_blk * M_B_max + 1),
            if (∀ j : Fin M_ch, (∑ τ : BType, (hist_h j τ).1) = R_blk) ∧
               (∀ j : Fin M_ch,
                 (∑ κ : Fin ν, (E_A_h j κ).1) ≤ R_blk * b * N_gen ∧
                 (∑ κ : Fin ν, (E_B_h j κ).1) ≤ E_B_tot_cap ∧
                 (∀ κ : Fin ν, (E_B_h j κ).1 % 2 = 0)) then
              ∑ sel : Fin M_ch → Fin selW_max → Bool,
                ∑ F_A : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (R_blk * b) (E_A_h j κ).1,
                  ∑ F_B : ∀ j : Fin M_ch, ∀ κ : Fin ν, StrictPartPow (2 * R_blk) (E_B_h j κ).1,
                    if ∀ (j : Fin M_ch) (κ : Fin ν) (r : Fin R_blk),
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1, by omega⟩, (2 * m + 1)) % 2 =
                          (∑ m ∈ (F_B j κ).1 ⟨2 * r.1 + 1, by omega⟩, (2 * m + 1)) % 2 then
                      let toCh (sp : Fin R) : Fin M_ch × Fin (R_blk * b) :=
                        (⟨sp.1 / (R_blk * b), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp.2 (by dsimp only [R, R']; ring))⟩,
                         ⟨sp.1 % (R_blk * b), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      let toChB (sp' : Fin (2 * R')) : Fin M_ch × Fin (2 * R_blk) :=
                        (⟨sp'.1 / (2 * R_blk), Nat.div_lt_of_lt_mul
                            (lt_of_lt_of_eq sp'.2 (by dsimp only [R']; ring))⟩,
                         ⟨sp'.1 % (2 * R_blk), Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩)
                      (∏ j : Fin M_ch, ∏ κ : Fin ν,
                        cpt (hist_h j) (s_br_h j) (E_A_h j) (E_B_h j) κ (sel j) (F_A j κ) (F_B j κ)) *
                      (∏ sp : Fin R,
                        let spSite : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : w.1 < s_cell then I_A sp ⟨w.1, hw⟩
                          else if hw3 : w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ P))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSite w, (2 * m + 1))
                            (fun w => ⟨spSite w, rfl⟩))) *
                      (∏ sp : Fin R,
                        let spSiteO : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toCh sp
                            (F_A p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry (fun w => (pts w) ^ b))
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteO w, (2 * m + 1))
                            (fun w => ⟨spSiteO w, rfl⟩))) *
                      (∏ sp' : Fin (2 * R'),
                        let spSiteB : Fin (s_cell + ν + K_exp) → Finset ℕ := fun w =>
                          if hw : s_cell ≤ w.1 ∧ w.1 < s_cell + ν then
                            let p := toChB sp'
                            (F_B p.1 ⟨w.1 - s_cell, by omega⟩).1 p.2
                          else ∅
                        pfaffianList (cauchyPairEntry pts)
                          (cauchyVerts (m := fun w => ∑ m ∈ spSiteB w, (2 * m + 1))
                            (fun w => ⟨spSiteB w, rfl⟩)))
                    else 0
            else 0) :=
  ⟨fun {_ _ _ _ _ _} => bundled_internal_edge_adj,
   fun {_ _ _ _ _ _ _} => seam_energy_sum_bound,
   fun {_} _ {_ _ _ _ _ _ _} _ _ _ _ _ _ => sum_prod_occ_extend_12d,
   fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _} => cell_chunk_lift_12d⟩
