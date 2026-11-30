-- Prove2me | solution 1 for OnlineSteinitz.Reduction.router_ancestor_dependence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:55.936447+00:00
-- url     : https://prove2.me/submissions/457bcccc-39c4-4121-92d8-d720a3f321fd

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction
namespace RMeasAux

theorem leftSize_lt {m : ℕ} (h : ¬ m ≤ 1) : leftSize m < m := by unfold leftSize; omega
theorem rightSize_lt {m : ℕ} (h : ¬ m ≤ 1) : rightSize m < m := by unfold rightSize; omega
theorem left_add_right (m : ℕ) : leftSize m + rightSize m = m := by unfold leftSize rightSize; omega

theorem internalRaw_succ {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw (fuel + 1) a m = {(a, m)} ∪ internalRaw fuel a (leftSize m) ∪
      internalRaw fuel (a + leftSize m) (rightSize m) := by
  rw [internalRaw, if_neg h]

theorem mem_internalRaw {fuel a m b m' : ℕ} (h : (b, m') ∈ internalRaw fuel a m) :
    a ≤ b ∧ b + m' ≤ a + m ∧ m' ≤ m ∧ (m' = m → b = a) ∧ 2 ≤ m' := by
  induction fuel generalizing a m with
  | zero => simp [internalRaw] at h
  | succ f ih =>
    by_cases hm : m ≤ 1
    · simp [internalRaw, hm] at h
    · rw [internalRaw_succ hm] at h
      simp only [Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at h
      have h1 := leftSize_lt hm
      have h2 := rightSize_lt hm
      have h3 := left_add_right m
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · refine ⟨by omega, by omega, by omega, fun _ => rfl, by omega⟩
      · have := ih h
        refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩
      · have := ih h
        refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩

theorem self_mem_internalRaw {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    (a, m) ∈ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; simp

theorem left_sub {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw fuel a (leftSize m) ⊆ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; intro p hp; simp [hp]

theorem right_sub {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw fuel (a + leftSize m) (rightSize m) ⊆ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; intro p hp; simp [hp]

theorem nodeKey_fst {T a m : ℕ} (h : a ≤ T) : (nodeKey T a m).1.val = a := by
  simp [nodeKey, Fin.val_ofNat, Nat.mod_eq_of_lt (show a < T + 1 by omega)]

theorem nodeKey_snd {T a m : ℕ} (h : m ≤ T) : (nodeKey T a m).2.val = m := by
  simp [nodeKey, Fin.val_ofNat, Nat.mod_eq_of_lt (show m < T + 1 by omega)]

theorem descend_frame {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (tapes : Node T → Ω) (x : E) : ∀ (fuel a m : ℕ) (H : Node T → List (Visit E)) (w : Node T),
    (∀ p ∈ internalRaw fuel a m, nodeKey T p.1 p.2 ≠ w) →
    (descend rules tapes fuel a m H x).2 w = H w := by
  intro fuel
  induction fuel with
  | zero => intro a m H w _; simp [descend]
  | succ f ih =>
    intro a m H w hw
    by_cases hm : m ≤ 1
    · simp [descend, hm]
    · have hne : nodeKey T a m ≠ w := hw (a, m) (self_mem_internalRaw hm)
      simp only [descend, hm, if_false]
      split
      · rw [ih _ _ _ _ (fun p hp => hw p (left_sub hm hp))]
        exact Function.update_of_ne hne.symm _ _
      · rw [ih _ _ _ _ (fun p hp => hw p (right_sub hm hp))]
        exact Function.update_of_ne hne.symm _ _

theorem raw_bound {T b m' : ℕ} (h : (b, m') ∈ internalRaw T 0 T) : b + m' ≤ T := by
  have := mem_internalRaw h; omega

theorem key_not {T f a m : ℕ} (u w : Node T) (hsub : internalRaw (f + 1) a m ⊆ internalRaw T 0 T)
    (hm : ¬ m ≤ 1) (hkA : nodeKey T a m ∉ ancestors u) (hku : nodeKey T a m ≠ u)
    (hw : w ∈ ancestors u ∨ w = u) :
    ∀ p ∈ internalRaw (f + 1) a m, nodeKey T p.1 p.2 ≠ w := by
  rintro ⟨b, m'⟩ hp hkey
  have h1 := mem_internalRaw hp
  have h2 := raw_bound (hsub hp)
  have h3 := raw_bound (hsub (self_mem_internalRaw hm))
  have hwb : w.1.val = b := by rw [← hkey]; exact nodeKey_fst (by omega)
  have hwm : w.2.val = m' := by rw [← hkey]; exact nodeKey_snd (by omega)
  have hka : (nodeKey T a m).1.val = a := nodeKey_fst (by omega)
  have hkm : (nodeKey T a m).2.val = m := nodeKey_snd (by omega)
  have hcont : w.1.val ≤ u.1.val ∧ u.1.val + u.2.val ≤ w.1.val + w.2.val ∧ u.2.val ≤ w.2.val := by
    rcases hw with hw | rfl
    · simp only [ancestors, Finset.mem_filter] at hw
      exact ⟨hw.2.1, hw.2.2.1, le_of_lt hw.2.2.2⟩
    · exact ⟨le_refl _, le_refl _, le_refl _⟩
  rw [hwb, hwm] at hcont
  by_cases hlt : u.2.val < m
  · apply hkA
    simp only [ancestors, Finset.mem_filter]
    refine ⟨Finset.mem_image_of_mem _ (hsub (self_mem_internalRaw hm)), ?_, ?_, ?_⟩ <;>
      simp only [hka, hkm] <;> omega
  · apply hku
    have hmm : m' = m := by omega
    have hba := h1.2.2.2.1 hmm
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [hka]; omega
    · rw [hkm]; omega

theorem descend_dep {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω) (x : E)
    (u : Node T) (η η' : Node T → Ω) (hη : ∀ w ∈ ancestors u, η w = η' w) :
    ∀ (fuel a m : ℕ) (H H' : Node T → List (Visit E)),
    internalRaw fuel a m ⊆ internalRaw T 0 T →
    (∀ w ∈ ancestors u, H w = H' w) → (H u).map Visit.vector = (H' u).map Visit.vector →
    (∀ w ∈ ancestors u, (descend rules η fuel a m H x).2 w = (descend rules η' fuel a m H' x).2 w) ∧
    ((descend rules η fuel a m H x).2 u).map Visit.vector =
      ((descend rules η' fuel a m H' x).2 u).map Visit.vector := by
  have huA : u ∉ ancestors u := by simp [ancestors]
  intro fuel
  induction fuel with
  | zero => intro a m H H' _ hA hu; simp only [descend]; exact ⟨hA, hu⟩
  | succ f ih =>
    intro a m H H' hsub hA hu
    by_cases hm : m ≤ 1
    · simp only [descend, hm, if_true]; exact ⟨hA, hu⟩
    have h3 := raw_bound (hsub (self_mem_internalRaw hm))
    have hkm : (nodeKey T a m).2.val = m := nodeKey_snd (by omega)
    by_cases hkA : nodeKey T a m ∈ ancestors u
    · have hku : nodeKey T a m ≠ u := fun h => huA (h ▸ hkA)
      simp only [descend, hm, if_false]
      rw [hη _ hkA, hA _ hkA]
      have hA' : ∀ V, ∀ w ∈ ancestors u,
          Function.update H (nodeKey T a m) V w = Function.update H' (nodeKey T a m) V w := by
        intro V w hw
        by_cases hwk : w = nodeKey T a m
        · subst hwk; simp
        · rw [Function.update_of_ne hwk, Function.update_of_ne hwk]; exact hA w hw
      have hu' : ∀ V, (Function.update H (nodeKey T a m) V u).map Visit.vector =
          (Function.update H' (nodeKey T a m) V u).map Visit.vector := by
        intro V
        rw [Function.update_of_ne hku.symm, Function.update_of_ne hku.symm]; exact hu
      split_ifs
      · exact ih _ _ _ _ ((left_sub hm).trans hsub) (hA' _) (hu' _)
      · exact ih _ _ _ _ ((right_sub hm).trans hsub) (hA' _) (hu' _)
    by_cases hku : nodeKey T a m = u
    · -- the node is u itself: only its own history changes, by one more visit of x
      have hch : ∀ (w : Node T), (w ∈ ancestors u ∨ w = u) →
          ∀ p ∈ internalRaw f a (leftSize m) ∪ internalRaw f (a + leftSize m) (rightSize m),
            nodeKey T p.1 p.2 ≠ w := by
        rintro w hw ⟨b, m'⟩ hp hkey
        have hp' : (b, m') ∈ internalRaw (f + 1) a m := by
          rcases Finset.mem_union.1 hp with hp | hp
          · exact left_sub hm hp
          · exact right_sub hm hp
        have hlt : m' < m := by
          have := leftSize_lt hm
          have := rightSize_lt hm
          rcases Finset.mem_union.1 hp with hp | hp <;> have := mem_internalRaw hp <;> omega
        have h2 := raw_bound (hsub hp')
        have hwm : w.2.val = m' := by rw [← hkey]; exact nodeKey_snd (by omega)
        have hum : u.2.val = m := by rw [← hku]; exact hkm
        rcases hw with hw | rfl
        · simp only [ancestors, Finset.mem_filter] at hw; omega
        · omega
      have step : ∀ (τ : Node T → Ω) (G : Node T → List (Visit E)) (w : Node T),
          (w ∈ ancestors u ∨ w = u) →
          (descend rules τ (f + 1) a m G x).2 w =
            Function.update G (nodeKey T a m) (G (nodeKey T a m) ++
              [⟨x, rules (nodeKey T a m) (τ (nodeKey T a m)) (proposedHistory (G (nodeKey T a m))) x,
                quotaSign m (G (nodeKey T a m))
                  (rules (nodeKey T a m) (τ (nodeKey T a m))
                    (proposedHistory (G (nodeKey T a m))) x)⟩]) w := by
        intro τ G w hw
        simp only [descend, hm, if_false]
        split
        · exact descend_frame rules τ x _ _ _ _ _
            (fun p hp => hch w hw p (Finset.mem_union_left _ hp))
        · exact descend_frame rules τ x _ _ _ _ _
            (fun p hp => hch w hw p (Finset.mem_union_right _ hp))
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [step η H w (Or.inl hw), step η' H' w (Or.inl hw)]
        have hwk : w ≠ nodeKey T a m := by
          intro h; apply huA; rw [h, hku] at hw; exact hw
        rw [Function.update_of_ne hwk, Function.update_of_ne hwk]; exact hA w hw
      · rw [step η H u (Or.inr rfl), step η' H' u (Or.inr rfl), ← hku]
        simp only [Function.update_self, List.map_append, List.map_cons, List.map_nil]
        rw [hku, hu]
    · have hfr := key_not (f := f) (a := a) (m := m) u
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [descend_frame rules η x _ _ _ _ _ (hfr w hsub hm hkA hku (Or.inl hw)),
          descend_frame rules η' x _ _ _ _ _ (hfr w hsub hm hkA hku (Or.inl hw))]
        exact hA w hw
      · rw [descend_frame rules η x _ _ _ _ _ (hfr u hsub hm hkA hku (Or.inr rfl)),
          descend_frame rules η' x _ _ _ _ _ (hfr u hsub hm hkA hku (Or.inr rfl))]
        exact hu

theorem foldl_dep {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (u : Node T) (η η' : Node T → Ω) (hη : ∀ w ∈ ancestors u, η w = η' w) :
    ∀ (xs : List E) (R R' : Run T E),
    (∀ w ∈ ancestors u, R.localHistory w = R'.localHistory w) →
    (R.localHistory u).map Visit.vector = (R'.localHistory u).map Visit.vector →
    (∀ w ∈ ancestors u, (xs.foldl (place rules η) R).localHistory w =
        (xs.foldl (place rules η') R').localHistory w) ∧
    ((xs.foldl (place rules η) R).localHistory u).map Visit.vector =
      ((xs.foldl (place rules η') R').localHistory u).map Visit.vector := by
  intro xs
  induction xs with
  | nil => intro R R' hA hu; exact ⟨hA, hu⟩
  | cons x xs ih =>
    intro R R' hA hu
    simp only [List.foldl_cons]
    have := descend_dep rules x u η η' hη T 0 T R.localHistory R'.localHistory
      (fun _ h => h) hA hu
    exact ih _ _ this.1 this.2

end RMeasAux

theorem router_ancestor_dependence_aux {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (xs : List E) (u : Node T) (hu : u ∈ internalNodes T) (η η' : Node T → Ω)
    (h : ∀ w ∈ ancestors u, η w = η' w) :
    ((execute rules η xs).localHistory u).map Visit.vector =
      ((execute rules η' xs).localHistory u).map Visit.vector :=
  (RMeasAux.foldl_dep rules u η η' h xs (emptyRun T E) (emptyRun T E)
    (fun _ _ => rfl) rfl).2

end OnlineSteinitz.Reduction

open OnlineSteinitz.Reduction in
theorem solution {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (xs : List E) (u : Node T) (hu : u ∈ internalNodes T) (η η' : Node T → Ω)
    (h : ∀ w ∈ ancestors u, η w = η' w) :
    ((execute rules η xs).localHistory u).map Visit.vector =
      ((execute rules η' xs).localHistory u).map Visit.vector :=
  router_ancestor_dependence_aux rules xs u hu η η' h
