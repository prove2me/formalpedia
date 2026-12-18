-- Prove2me | solution 1 for InterdepComplexity.optD_two_reachability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:32:48.92487+00:00
-- url     : https://prove2.me/submissions/3d406035-2c08-4a6b-a7b9-d4bdbdf1c9e8

import Theorems.hex_79.hex_2c.Thm_InterdepComplexity_conflict_pair_formulas

-- ===== Solutions/P410/Math.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P410

open InterdepComplexity

theorem iSup_fin2 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (s : Profile 2 k) :
    (⨆ j, v j s) = max (v 0 s) (v 1 s) := by
  apply le_antisymm
  · apply ciSup_le; intro j; fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_ciSup (f := fun j => v j s) (Set.finite_range _).bddAbove (0 : Fin 2))
      (le_ciSup (f := fun j => v j s) (Set.finite_range _).bddAbove (1 : Fin 2))

theorem inv_rho1 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s) (s : Profile 2 k) :
    1 / valueRatios v 1 s = max 1 (v 0 s / v 1 s) := by
  unfold valueRatios; rw [iSup_fin2]
  have h0 := hv 0 s; have h1 := hv 1 s
  rw [one_div_div]
  rcases le_total (v 0 s) (v 1 s) with h | h
  · rw [max_eq_right h, div_self h1.ne', max_eq_left]
    rw [div_le_one h1]; exact h
  · rw [max_eq_left h, max_eq_right]; rw [one_le_div h1]; exact h

theorem inv_rho0 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s) (s : Profile 2 k) :
    1 / valueRatios v 0 s = max 1 (v 1 s / v 0 s) := by
  unfold valueRatios; rw [iSup_fin2]
  have h0 := hv 0 s; have h1 := hv 1 s
  rw [one_div_div]
  rcases le_total (v 0 s) (v 1 s) with h | h
  · rw [max_eq_right h, max_eq_right]; rw [one_le_div h0]; exact h
  · rw [max_eq_left h, div_self h0.ne', max_eq_left]
    rw [div_le_one h0]; exact h

theorem ratio_coll {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s) :
    IsRatioCollection (valueRatios v) := by
  refine ⟨fun i s => ?_, fun s => ?_⟩
  · unfold valueRatios; rw [iSup_fin2]
    have hm : 0 < max (v 0 s) (v 1 s) := lt_max_of_lt_left (hv 0 s)
    refine ⟨div_pos (hv i s) hm, (div_le_one hm).2 ?_⟩
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · unfold valueRatios; rw [iSup_fin2]
    rcases le_total (v 0 s) (v 1 s) with h | h
    · exact ⟨1, by rw [max_eq_right h, div_self (hv 1 s).ne']⟩
    · exact ⟨0, by rw [max_eq_left h, div_self (hv 0 s).ne']⟩

/-- The reachability form of the deterministic ratio. -/
noncomputable def reachD {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) : ℝ :=
  sSup ({1} ∪ {r | ∃ a b, Relation.ReflTransGen (arc (valueOrders v)) a b ∧
    r = min (v 0 a / v 1 a) (v 1 b / v 0 b)})

theorem fin_set {k : ℕ} (f : Profile 2 k → Profile 2 k → ℝ) (R : Profile 2 k → Profile 2 k → Prop) :
    ({1} ∪ {r | ∃ a b, R a b ∧ r = f a b} : Set ℝ).Finite := by
  refine (Set.finite_singleton 1).union ?_
  refine (Set.finite_range (fun p : Profile 2 k × Profile 2 k => f p.1 p.2)).subset ?_
  rintro r ⟨a, b, -, rfl⟩; exact ⟨(a, b), rfl⟩

theorem formulaD_eq {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s) :
    formulaD (valueRatios v) (valueOrders v) = reachD v := by
  unfold formulaD reachD
  set T1 : Set ℝ := {1} ∪ {r | ∃ a b, Prec (valueOrders v) a b ∧
    r = min (1 / valueRatios v 1 a) (1 / valueRatios v 0 b)}
  set T2 : Set ℝ := {1} ∪ {r | ∃ a b, Relation.ReflTransGen (arc (valueOrders v)) a b ∧
    r = min (v 0 a / v 1 a) (v 1 b / v 0 b)}
  have hf1 : T1.Finite := fin_set _ _
  have hf2 : T2.Finite := fin_set _ _
  have hn1 : T1.Nonempty := ⟨1, Or.inl rfl⟩
  have hn2 : T2.Nonempty := ⟨1, Or.inl rfl⟩
  have h1T2 : (1 : ℝ) ≤ sSup T2 := le_csSup hf2.bddAbove (Or.inl rfl)
  have h1T1 : (1 : ℝ) ≤ sSup T1 := le_csSup hf1.bddAbove (Or.inl rfl)
  apply le_antisymm
  · apply csSup_le hn1
    rintro x (hx | ⟨a, b, hab, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]; exact h1T2
    · rw [inv_rho1 v hv, inv_rho0 v hv, ← max_min_distrib_left]
      refine max_le h1T2 (le_csSup hf2.bddAbove (Or.inr ⟨a, b, hab.1.to_reflTransGen, rfl⟩))
  · apply csSup_le hn2
    rintro x (hx | ⟨a, b, hab, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hx]; exact h1T1
    · by_cases he : a = b
      · subst he
        refine le_trans ?_ h1T1
        have h0 := hv 0 a; have h1 := hv 1 a
        rcases le_total (v 0 a) (v 1 a) with h | h
        · exact (min_le_left _ _).trans ((div_le_one h1).2 h)
        · exact (min_le_right _ _).trans ((div_le_one h0).2 h)
      · have hp : Prec (valueOrders v) a b :=
          ⟨(Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm he), he⟩
        refine le_trans ?_ (le_csSup hf1.bddAbove (Or.inr ⟨a, b, hp, rfl⟩))
        rw [inv_rho1 v hv, inv_rho0 v hv, ← max_min_distrib_left]
        exact le_max_right _ _

/-- `R*_D(v) = max(1, max_{a →* b} min(v₁(a)/v₂(a), v₂(b)/v₁(b)))` for two agents. -/
theorem optD_eq_reachD {k : ℕ} (hk : 0 < k) (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ i s, 0 < v i s) :
    optD (valueRatios v) (valueOrders v) = reachD v := by
  rw [← formulaD_eq v hv]
  exact ((conflict_pair_formulas hk _ (ratio_coll v hv) (valueOrders v)).2.2).csInf_eq

end InterdepComplexity.P410
end

-- ===== Solutions/P410/M1Sol.lean =====
section
open InterdepComplexity in
theorem solution {k : ℕ} (hk : 0 < k) (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ i s, 0 < v i s) :
    optD (valueRatios v) (valueOrders v) =
      sSup ({1} ∪ {r | ∃ a b, Relation.ReflTransGen (arc (valueOrders v)) a b ∧
        r = min (v 0 a / v 1 a) (v 1 b / v 0 b)}) :=
  InterdepComplexity.P410.optD_eq_reachD hk v hv
end
