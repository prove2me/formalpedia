-- Prove2me | solution 1 for KidneyCore.theorem_7_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:27:38.361053+00:00
-- url     : https://prove2.me/submissions/4ea41fdf-7ba9-480a-9e7e-a28941866a02

import Theorems.hex_89.hex_d9.Thm_KidneyCore_lemma_7
import Theorems.hex_d8.hex_84.Thm_KidneyCore_transport_rounding
import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

open KidneyCore Classical
noncomputable section

namespace KT7

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)

def cls (v : V) : Φ × Bool := (M.group v, decide (M.utilityBearing v))

def Adm (a b : Φ × Bool) : Prop := b.2 = false ∨ 0 < M.arcProb a.1 b.1

def Ext (ω : Ω) (h : ℕ) : Prop :=
  ∀ (α β γ : Φ × Bool) (closing : Bool), Adm M α β → (closing = true → Adm M β γ) →
  ∀ (A B Z : Fin h → V), Function.Injective A → Function.Injective B → Function.Injective Z →
    (∀ a b, Z b ≠ A a) → (∀ a b, Z b ≠ B a) →
    (∀ a, cls M (B a) = α) → (∀ a, cls M (A a) = γ) → (∀ b, cls M (Z b) = β) →
    ∃ a b, M.edge ω (B a) (Z b) ∧ (closing = true → M.edge ω (Z b) (A a))

/-- enumerate a finset of known cardinality -/
def enum {α : Type*} (X : Finset α) {h : ℕ} (hX : X.card = h) (a : Fin h) : α :=
  (X.equivFin.symm (Fin.cast hX.symm a)).1

theorem enum_mem {α : Type*} (X : Finset α) {h : ℕ} (hX : X.card = h) (a : Fin h) :
    enum X hX a ∈ X := (X.equivFin.symm (Fin.cast hX.symm a)).2

theorem enum_inj {α : Type*} (X : Finset α) {h : ℕ} (hX : X.card = h) :
    Function.Injective (enum X hX) := by
  intro a b hab
  have := X.equivFin.symm.injective (Subtype.ext hab)
  exact Fin.cast_injective _ this

theorem extend [Fintype V] (ω : Ω) (h : ℕ) (hExt : Ext M ω h)
    (α β γ : Φ × Bool) (closing : Bool) (hαβ : Adm M α β) (hβγ : closing = true → Adm M β γ)
    (r m : ℕ) (hr : 1 ≤ r) (P : Fin m → Fin r → V)
    (hPinj : Function.Injective (fun x : Fin m × Fin r => P x.1 x.2))
    (hα : ∀ a, cls M (P a ⟨r - 1, by omega⟩) = α) (hγ : ∀ a, cls M (P a ⟨0, by omega⟩) = γ)
    (T : Finset V) (hT : m ≤ T.card) (hTβ : ∀ z ∈ T, cls M z = β)
    (hTdisj : ∀ z ∈ T, ∀ a j, P a j ≠ z) :
    ∃ m', m ≤ m' + h ∧ ∃ (left : Fin m' → Fin m) (right : Fin m' → V),
      Function.Injective left ∧ Function.Injective right ∧ (∀ a, right a ∈ T) ∧
      ∀ a, M.edge ω (P (left a) ⟨r - 1, by omega⟩) (right a) ∧
        (closing = true → M.edge ω (right a) (P (left a) ⟨0, by omega⟩)) := by
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hT
  let edge : Fin m → {z // z ∈ T'} → Prop := fun a z =>
    M.edge ω (P a ⟨r - 1, by omega⟩) z.1 ∧ (closing = true → M.edge ω z.1 (P a ⟨0, by omega⟩))
  have hrect : ¬ ∃ X : Finset (Fin m), ∃ Y : Finset {z // z ∈ T'},
      h ≤ X.card ∧ h ≤ Y.card ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ edge x y := by
    rintro ⟨X, Y, hX, hY, hno⟩
    obtain ⟨X', hX'X, hX'⟩ := Finset.exists_subset_card_eq hX
    obtain ⟨Y', hY'Y, hY'⟩ := Finset.exists_subset_card_eq hY
    let ex := enum X' hX'
    let ey := enum Y' hY'
    have hPi : ∀ a a' j j', P a j = P a' j' → a = a' ∧ j = j' := fun a a' j j' hh => by
      have := @hPinj (a, j) (a', j') hh
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    obtain ⟨a, b, hab⟩ := hExt α β γ closing hαβ hβγ (fun a => P (ex a) ⟨0, by omega⟩)
      (fun a => P (ex a) ⟨r - 1, by omega⟩) (fun b => (ey b).1)
      (fun a a' hh => enum_inj X' hX' (hPi _ _ _ _ hh).1)
      (fun a a' hh => enum_inj X' hX' (hPi _ _ _ _ hh).1)
      (fun b b' hh => enum_inj Y' hY' (Subtype.ext hh))
      (fun a b => (hTdisj _ (hT'T (ey b).2) _ _).symm)
      (fun a b => (hTdisj _ (hT'T (ey b).2) _ _).symm)
      (fun a => hα _) (fun a => hγ _) (fun b => hTβ _ (hT'T (ey b).2))
    exact hno (ex a) (hX'X (enum_mem X' hX' a)) (ey b) (hY'Y (enum_mem Y' hY' b)) hab
  have hcardR : Fintype.card {z // z ∈ T'} = m := by simp [hT'card]
  obtain ⟨left, right, hl, hrinj, he⟩ := lemma_7 edge m h (by simp) hcardR hrect
  refine ⟨m - h, by omega, left, fun a => (right a).1, hl,
    fun a b hh => hrinj (Subtype.ext hh), fun a => hT'T (right a).2, fun a => he a⟩

theorem cyclicSucc_val {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (cyclicSucc hk j).val = if j.val + 1 < k then j.val + 1 else 0 := by
  simp only [cyclicSucc]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : j.val + 1 = k := by omega
    rw [this, Nat.mod_self]

theorem realize [Fintype V] (ω : Ω) (h : ℕ) (hExt : Ext M ω h)
    (k : ℕ) (hk : 2 ≤ k) (θ : Fin k → Φ × Bool)
    (hadm : ∀ j : Fin k, Adm M (θ j) (θ (cyclicSucc (by omega) j)))
    (q : ℕ) (S : Fin k → Finset V) (hcard : ∀ j, (S j).card = q)
    (hcls : ∀ j, ∀ v ∈ S j, cls M v = θ j) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ c : ℕ, q ≤ c + (k - 1) * h ∧ ∃ x : Fin c → Fin k → V, (∀ a j, x a j ∈ S j) ∧
      Function.Injective (fun p : Fin c × Fin k => x p.1 p.2) ∧
      ∀ a j, M.edge ω (x a j) (x a (cyclicSucc (by omega) j)) := by
  have hk0 : 0 < k := by omega
  -- claim by induction on the path length r
  have claim : ∀ r (_hr1 : 1 ≤ r) (_hrk : r ≤ k), ∃ m, m ≤ q ∧ q ≤ m + (r - 1) * h ∧
      ∃ P : Fin m → Fin r → V, (∀ a (j : Fin r), P a j ∈ S ⟨j, by omega⟩) ∧
        Function.Injective (fun x : Fin m × Fin r => P x.1 x.2) ∧
        (∀ a (j : ℕ) (hj : j + 1 < r), M.edge ω (P a ⟨j, by omega⟩) (P a ⟨j + 1, hj⟩)) ∧
        (r = k → ∀ a, M.edge ω (P a ⟨r - 1, by omega⟩) (P a ⟨0, by omega⟩)) := by
    intro r hr1
    induction r, hr1 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨q, le_rfl, by simp, fun a _ => enum (S ⟨0, hk0⟩) (hcard _) a, ?_, ?_, ?_, ?_⟩
      · intro a j
        have : (⟨j, by have := j.2; omega⟩ : Fin k) = ⟨0, hk0⟩ := Fin.ext (by have := j.2; simp only [Fin.val_mk]; omega)
        rw [this]; exact enum_mem _ _ a
      · intro x y hxy
        have h1 := enum_inj _ _ hxy
        exact Prod.ext h1 (Fin.ext (by have := x.2.2; have := y.2.2; omega))
      · intro a j hj; omega
      · intro h1; omega
    | succ r hr ih =>
      intro hrk
      obtain ⟨m, hmq, hqm, P, hPS, hPinj, hParc, -⟩ := ih (by omega)
      have hPi : ∀ a a' j j', P a j = P a' j' → a = a' ∧ j = j' := fun a a' j j' hh => by
        have := @hPinj (a, j) (a', j') hh
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      have hαβ : Adm M (θ ⟨r - 1, by omega⟩) (θ ⟨r, by omega⟩) := by
        have := hadm ⟨r - 1, by omega⟩
        have hc : cyclicSucc hk0 ⟨r - 1, by omega⟩ = ⟨r, by omega⟩ := by
          apply Fin.ext; rw [cyclicSucc_val]; simp only [Fin.val_mk]; split_ifs <;> omega
        rwa [hc] at this
      have hβγ : decide (r + 1 = k) = true → Adm M (θ ⟨r, by omega⟩) (θ ⟨0, hk0⟩) := by
        intro hc'
        have hc'' : r + 1 = k := of_decide_eq_true hc'
        have := hadm ⟨r, by omega⟩
        have hc : cyclicSucc hk0 ⟨r, by omega⟩ = ⟨0, hk0⟩ := by
          apply Fin.ext; rw [cyclicSucc_val]; simp only [Fin.val_mk]; split_ifs <;> omega
        rwa [hc] at this
      obtain ⟨m', hmm', left, right, hl, hrinj, hrT, harc⟩ :=
        extend M ω h hExt _ _ _ (decide (r + 1 = k)) hαβ hβγ r m (by omega) P hPinj
          (fun a => hcls _ _ (hPS a _)) (fun a => hcls _ _ (hPS a _))
          (S ⟨r, by omega⟩) (by rw [hcard]; exact hmq) (fun z hz => hcls _ _ hz)
          (fun z hz a j hh => by
            have h1 := hPS a j
            rw [hh] at h1
            exact Finset.disjoint_left.1 (hdisj ⟨j, by omega⟩ ⟨r, by omega⟩
              (by intro h'; have := congrArg Fin.val h'; simp at this; omega)) h1 hz)
      have hm'm : m' ≤ m := by simpa using Fintype.card_le_of_injective left hl
      have hPR : ∀ a j b, P a j ≠ right b := by
        intro a j b hh
        have h1 := hPS a j
        rw [hh] at h1
        exact Finset.disjoint_left.1 (hdisj ⟨j, by omega⟩ ⟨r, by omega⟩
          (by intro h'; have := congrArg Fin.val h'; simp at this; omega)) h1 (hrT b)
      let P' : Fin m' → Fin (r + 1) → V := fun a j =>
        if hj : j.val < r then P (left a) ⟨j, hj⟩ else right a
      refine ⟨m', by omega, ?_, P', ?_, ?_, ?_, ?_⟩
      · have : (r + 1 - 1) * h = (r - 1) * h + h := by
          rw [show r + 1 - 1 = (r - 1) + 1 by omega, add_mul, one_mul]
        rw [this]; omega
      · intro a j
        simp only [P']
        split_ifs with hj
        · exact hPS _ _
        · have : (⟨j, by omega⟩ : Fin k) = ⟨r, by omega⟩ := Fin.ext (by have := j.2; simp only [Fin.val_mk]; omega)
          rw [this]; exact hrT a
      · intro x y hxy
        simp only [P'] at hxy
        split_ifs at hxy with h1 h2 h2
        · obtain ⟨ha, hj⟩ := hPi _ _ _ _ hxy
          exact Prod.ext (hl ha) (Fin.ext (by simpa using congrArg Fin.val hj))
        · exact absurd hxy (hPR _ _ _)
        · exact absurd hxy.symm (hPR _ _ _)
        · exact Prod.ext (hrinj hxy) (Fin.ext (by have := x.2.2; have := y.2.2; omega))
      · intro a j hj
        simp only [P']
        by_cases hjr : j + 1 < r
        · rw [dif_pos (show j < r by omega), dif_pos (show j + 1 < r by omega)]
          exact hParc _ j hjr
        · rw [dif_pos (show j < r by omega), dif_neg (show ¬ (j + 1 < r) by omega)]
          have : j = r - 1 := by omega
          subst this
          exact (harc a).1
      · intro hrk' a
        simp only [P']
        rw [dif_neg (show ¬ (r + 1 - 1 < r) by omega), dif_pos (show 0 < r by omega)]
        exact (harc a).2 (decide_eq_true (by omega))
  obtain ⟨m, -, hqm, P, hPS, hPinj, hParc, hclose⟩ := claim k (by omega) le_rfl
  refine ⟨m, hqm, P, fun a j => hPS a j, hPinj, ?_⟩
  intro a j
  by_cases hj : j.val + 1 < k
  · have hc : cyclicSucc hk0 j = ⟨j.val + 1, hj⟩ := by
      apply Fin.ext; rw [cyclicSucc_val, if_pos hj]
    rw [hc]; exact hParc a j hj
  · have hc : cyclicSucc hk0 j = ⟨0, hk0⟩ := by
      apply Fin.ext; rw [cyclicSucc_val, if_neg hj]
    have hj' : j = ⟨k - 1, by omega⟩ := Fin.ext (by have := j.2; simp only [Fin.val_mk]; omega)
    rw [hc, hj']; exact hclose rfl a


end KT7

namespace KT7
open MeasureTheory

theorem compl_indep {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ι → Prop) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hprod : ∀ S : Finset ι, (∀ i ∈ S, good i) → μ (⋂ i ∈ S, A i) = ∏ i ∈ S, μ (A i))
    (D : κ → Finset ι) (hDg : ∀ k, ∀ i ∈ D k, good i) :
    ∀ (T : Finset κ) (S : Finset ι), (∀ i ∈ S, good i) →
      (∀ k ∈ T, Disjoint S (D k)) → (Set.PairwiseDisjoint ↑T D) →
      μ ((⋂ i ∈ S, A i) ∩ ⋂ k ∈ T, (⋂ i ∈ D k, A i)ᶜ) =
        (∏ i ∈ S, μ (A i)) * ∏ k ∈ T, (1 - ∏ i ∈ D k, μ (A i)) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro S hS _ _; simp [hprod S hS]
  | insert k T hk ih =>
    intro S hS hdisj hpw
    have hpw' : Set.PairwiseDisjoint ↑T D := hpw.subset (by simp)
    set F := (⋂ i ∈ S, A i) ∩ ⋂ j ∈ T, (⋂ i ∈ D j, A i)ᶜ with hFdef
    set C := ⋂ i ∈ D k, A i with hCdef
    have hF : μ F = (∏ i ∈ S, μ (A i)) * ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i)) :=
      ih S hS (fun j hj => hdisj j (Finset.mem_insert_of_mem hj)) hpw'
    have hSD : Disjoint S (D k) := hdisj k (Finset.mem_insert_self _ _)
    have hFC : μ (F ∩ C) = (∏ i ∈ S, μ (A i)) * (∏ i ∈ D k, μ (A i)) *
        ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i)) := by
      have h := ih (S ∪ D k) (by
          intro i hi; rcases Finset.mem_union.1 hi with h | h
          exacts [hS i h, hDg k i h]) (by
          intro j hj; rw [Finset.disjoint_union_left]
          exact ⟨hdisj j (Finset.mem_insert_of_mem hj),
            hpw (Finset.mem_insert_self k T) (Finset.mem_insert_of_mem hj)
              (by rintro rfl; exact hk hj)⟩) hpw'
      rw [Finset.prod_union hSD] at h
      rw [← h]; congr 1; ext ω
      simp only [F, C, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i hi => hi.elim (h1 i) (h3 i), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun i hi => h1 i (Or.inl hi), h2⟩, fun i hi => h1 i (Or.inr hi)⟩
    have hsplit : μ (F ∩ C) + μ (F \ C) = μ F :=
      measure_inter_add_sdiff F (Finset.measurableSet_biInter _ fun i _ => hA i)
    have hset : (⋂ i ∈ S, A i) ∩ ⋂ j ∈ insert k T, (⋂ i ∈ D j, A i)ᶜ = F \ C := by
      ext ω
      simp only [F, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_diff, Finset.mem_insert,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j hj => h2 j (Or.inr hj)⟩, h2 k (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, fun j hj => hj.elim (fun h => h ▸ h3) (h2 j)⟩
    rw [hset, Finset.prod_insert hk]
    have hfin : μ (F ∩ C) ≠ ⊤ := measure_ne_top _ _
    have hdiff : μ (F \ C) = μ F - μ (F ∩ C) := by
      rw [← hsplit, ENNReal.add_sub_cancel_left hfin]
    rw [hdiff, hF, hFC]
    set a := ∏ i ∈ S, μ (A i)
    set c := ∏ i ∈ D k, μ (A i)
    set P := ∏ j ∈ T, (1 - ∏ i ∈ D j, μ (A i))
    have ha : a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have hc : c ≠ ⊤ := ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have hP : P ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.sub_ne_top ENNReal.one_ne_top
    rw [mul_comm (1 - c) P, ← mul_assoc, ENNReal.mul_sub (fun _ _ => ENNReal.mul_ne_top ha hP), mul_one]
    ring_nf



section Model
variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)

def rnd (e : V × V) : Prop := e.1 ≠ e.2 ∧ M.hasRealDonor e.1 ∧ M.utilityBearing e.2
def A (e : V × V) : Set Ω := {ω | M.edge ω e.1 e.2}
theorem arc_cases (x y : V) (h : x ≠ y) :
    (¬ M.utilityBearing y ∧ A M (x, y) = Set.univ) ∨
    (M.utilityBearing y ∧ ¬ M.hasRealDonor x ∧ A M (x, y) = ∅) ∨ rnd M (x, y) := by
  by_cases hU : M.utilityBearing y
  · by_cases hD : M.hasRealDonor x
    · exact Or.inr (Or.inr ⟨h, hD, hU⟩)
    · refine Or.inr (Or.inl ⟨hU, hD, ?_⟩)
      ext ω; simp only [A, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact M.dummy_donor_only_targets_dummy x y h hD hU ω
  · refine Or.inl ⟨hU, ?_⟩
    ext ω; simp only [A, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact M.deterministic_dummy_target x y h hU ω

theorem prod_axiom (S : Finset (V × V)) (hS : ∀ e ∈ S, rnd M e) :
    M.μ (⋂ e ∈ S, A M e) = ∏ e ∈ S, M.μ (A M e) := by
  have h := M.independent_random_arcs S hS
  have : (⋂ e ∈ S, A M e) = {ω | ∀ e ∈ S, M.edge ω e.1 e.2} := by
    ext ω; simp [A]
  rw [this, h]; rfl


end Model

section Prob
variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)

theorem adm_arc (x y : V) (hxy : x ≠ y) (hadm : Adm M (cls M x) (cls M y)) :
    (A M (x, y) = Set.univ ∧ ¬ rnd M (x, y)) ∨
      (rnd M (x, y) ∧ 0 < M.arcProb (M.group x) (M.group y)) := by
  rcases arc_cases M x y hxy with ⟨h1, h1'⟩ | ⟨h1, h1', _⟩ | h1
  · left; exact ⟨h1', fun h => h1 h.2.2⟩
  · exfalso
    rcases hadm with h | h
    · simp [cls, h1] at h
    · simp only [cls] at h
      rw [M.dummy_donor_group_zero x h1'] at h; exact lt_irrefl _ h
  · right; refine ⟨h1, ?_⟩
    rcases hadm with h | h
    · simp [cls, h1.2.2] at h
    · exact h

theorem mem_iff_rnd (e : V × V) (he : (A M e = Set.univ ∧ ¬ rnd M e) ∨ rnd M e) (ω : Ω) :
    ω ∈ A M e ↔ (rnd M e → ω ∈ A M e) := by
  rcases he with ⟨h1, _⟩ | h1
  · rw [h1]; simp
  · exact ⟨fun h _ => h, fun h => h h1⟩

theorem mem_biInter_filter (s : Finset (V × V))
    (hs : ∀ e ∈ s, (A M e = Set.univ ∧ ¬ rnd M e) ∨ rnd M e) (ω : Ω) :
    ω ∈ (⋂ e ∈ s.filter (rnd M), A M e) ↔ ∀ e ∈ s, ω ∈ A M e := by
  simp only [Set.mem_iInter, Finset.mem_filter]
  constructor
  · intro h e he; exact (mem_iff_rnd M e (hs e he) ω).2 fun hr => h e ⟨he, hr⟩
  · intro h e ⟨he, _⟩; exact h e he

theorem fail_bound [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.μ]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (h : ℕ) (α β γ : Φ × Bool) (closing : Bool) (hαβ : Adm M α β)
    (hβγ : closing = true → Adm M β γ)
    (Af Bf Zf : Fin h → V) (hA : Function.Injective Af) (hB : Function.Injective Bf)
    (hZ : Function.Injective Zf)
    (hZA : ∀ a b, Zf b ≠ Af a) (hZB : ∀ a b, Zf b ≠ Bf a)
    (hBc : ∀ a, cls M (Bf a) = α) (hAc : ∀ a, cls M (Af a) = γ) (hZc : ∀ b, cls M (Zf b) = β) :
    M.μ {ω | ∀ a b, ¬ (M.edge ω (Bf a) (Zf b) ∧ (closing = true → M.edge ω (Zf b) (Af a)))} ≤
      (1 - ENNReal.ofReal (p ^ 2)) ^ (h * h) := by
  let sk : Fin h × Fin h → Finset (V × V) := fun k =>
    {(Bf k.1, Zf k.2)} ∪ (if closing = true then {(Zf k.2, Af k.1)} else ∅)
  let Dk : Fin h × Fin h → Finset (V × V) := fun k => (sk k).filter (rnd M)
  have hsk : ∀ k, ∀ e ∈ sk k, (A M e = Set.univ ∧ ¬ rnd M e) ∨
      (rnd M e ∧ 0 < M.arcProb (M.group e.1) (M.group e.2)) := by
    intro k e he
    simp only [sk, Finset.mem_union, Finset.mem_singleton] at he
    rcases he with rfl | he
    · exact adm_arc M _ _ (hZB _ _).symm (by rw [hBc, hZc]; exact hαβ)
    · split_ifs at he with hc
      · rw [Finset.mem_singleton] at he; subst he
        exact adm_arc M _ _ (hZA _ _) (by rw [hZc, hAc]; exact hβγ hc)
      · simp at he
  have hsk' : ∀ k, ∀ e ∈ sk k, (A M e = Set.univ ∧ ¬ rnd M e) ∨ rnd M e := fun k e he =>
    (hsk k e he).imp id And.left
  have hev : ∀ (k : Fin h × Fin h) (ω : Ω),
      (M.edge ω (Bf k.1) (Zf k.2) ∧ (closing = true → M.edge ω (Zf k.2) (Af k.1))) ↔
        ω ∈ ⋂ e ∈ Dk k, A M e := by
    intro k ω
    rw [mem_biInter_filter M _ (hsk' k) ω]
    simp only [sk, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ e (rfl | he)
      · exact h1
      · split_ifs at he with hc
        · rw [Finset.mem_singleton] at he; subst he; exact h2 hc
        · simp at he
    · intro h'
      exact ⟨h' _ (Or.inl rfl), fun hc => h' (Zf k.2, Af k.1)
        (Or.inr (by rw [if_pos hc]; exact Finset.mem_singleton_self _))⟩
  have hAm : ∀ e, MeasurableSet (A M e) := fun e => (Set.toFinite _).measurableSet
  have hDg : ∀ k, ∀ e ∈ Dk k, rnd M e := fun k e he => (Finset.mem_filter.1 he).2
  have hpw : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin h × Fin h)) Dk := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.2 fun e he he' => hne ?_
    have he1 := (Finset.mem_filter.1 he).1
    have he2 := (Finset.mem_filter.1 he').1
    simp only [sk, Finset.mem_union, Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | he1 <;> rcases he2 with h2 | he2
    · simp only [Prod.mk.injEq] at h2
      exact Prod.ext (hB h2.1) (hZ h2.2)
    · split_ifs at he2
      · rw [Finset.mem_singleton, Prod.mk.injEq] at he2; exact absurd he2.1.symm (hZB _ _)
      · simp at he2
    · split_ifs at he1
      · rw [Finset.mem_singleton] at he1; subst he1
        simp only [Prod.mk.injEq] at h2; exact absurd h2.1 (hZB _ _)
      · simp at he1
    · split_ifs at he1 he2
      · rw [Finset.mem_singleton] at he1 he2; subst he1
        simp only [Prod.mk.injEq] at he2
        exact Prod.ext (hA he2.2) (hZ he2.1)
      · simp at he1
  have hci := compl_indep M.μ (rnd M) (A M) hAm (prod_axiom M) Dk hDg Finset.univ ∅
    (by simp) (by simp) hpw
  have hsub : {ω | ∀ a b, ¬ (M.edge ω (Bf a) (Zf b) ∧
      (closing = true → M.edge ω (Zf b) (Af a)))} ⊆
      (⋂ e ∈ (∅ : Finset (V × V)), A M e) ∩ ⋂ k ∈ (Finset.univ : Finset (Fin h × Fin h)),
        (⋂ e ∈ Dk k, A M e)ᶜ := by
    intro ω hω
    refine Set.mem_inter (by simp) ?_
    rw [Set.mem_iInter₂]
    intro k _
    rw [Set.mem_compl_iff, ← hev k ω]
    exact hω k.1 k.2
  refine (measure_mono hsub).trans ?_
  rw [hci, Finset.prod_empty, one_mul]
  have hcard : (Finset.univ : Finset (Fin h × Fin h)).card = h * h := by simp
  rw [← hcard]
  apply Finset.prod_le_pow_card
  intro k _
  refine tsub_le_tsub_left ?_ _
  have hge : ∀ e ∈ Dk k, ENNReal.ofReal p ≤ M.μ (A M e) := by
    intro e he
    obtain ⟨he1, hr⟩ := Finset.mem_filter.1 he
    rcases hsk k e he1 with ⟨_, hnr⟩ | ⟨hr', hpos⟩
    · exact absurd hr hnr
    · rw [A, M.random_arc_probability e.1 e.2 hr'.1 hr'.2.1 hr'.2.2]
      exact ENNReal.ofReal_le_ofReal (hpmin _ _ hpos)
  have hcardD : (Dk k).card ≤ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    split_ifs <;> simp
  have hp1' : ENNReal.ofReal p ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  calc ENNReal.ofReal (p ^ 2) = ENNReal.ofReal p ^ 2 := ENNReal.ofReal_pow hp0.le 2
    _ ≤ ENNReal.ofReal p ^ (Dk k).card := pow_le_pow_of_le_one bot_le hp1' hcardD
    _ ≤ ∏ e ∈ Dk k, M.μ (A M e) := Finset.pow_card_le_prod _ _ _ hge

def Null (ω : Ω) : Prop :=
  ∀ u v, u ≠ v → M.utilityBearing v → M.edge ω u v → 0 < M.arcProb (M.group u) (M.group v)

theorem null_bad [Fintype V] [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure M.μ] :
    M.μ {ω | ¬ Null M ω} = 0 := by
  have hsub : {ω | ¬ Null M ω} ⊆ ⋃ e : V × V,
      (if e.1 ≠ e.2 ∧ M.utilityBearing e.2 ∧ M.arcProb (M.group e.1) (M.group e.2) ≤ 0
        then A M e else ∅) := by
    intro ω hω
    simp only [Null, not_forall, Set.mem_setOf_eq] at hω
    obtain ⟨u, v, huv, hU, he, hp⟩ := hω
    refine Set.mem_iUnion.2 ⟨(u, v), ?_⟩
    rw [if_pos ⟨huv, hU, not_lt.1 hp⟩]; exact he
  refine measure_mono_null hsub (measure_iUnion_null fun e => ?_)
  obtain ⟨x, y⟩ := e
  split_ifs with hc
  · rcases arc_cases M x y hc.1 with ⟨h1, _⟩ | ⟨_, _, h3⟩ | hr
    · exact absurd hc.2.1 h1
    · rw [h3, measure_empty]
    · rw [A, M.random_arc_probability _ _ hr.1 hr.2.1 hr.2.2]
      rw [le_antisymm hc.2.2 (M.arc_prob_range _ _).1]; simp
  · exact measure_empty

theorem ext_bad [Fintype V] [Fintype Φ] [Finite Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure M.μ]
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpmin : ∀ a b, 0 < M.arcProb a b → p ≤ M.arcProb a b)
    (h : ℕ) :
    M.μ {ω | ¬ Ext M ω h} ≤
      ((Fintype.card (Φ × Bool) ^ 3 * 2 * (Fintype.card V ^ h) ^ 3 : ℕ) : ENNReal) *
        (1 - ENNReal.ofReal (p ^ 2)) ^ (h * h) := by
  let I := ((Φ × Bool) × (Φ × Bool) × (Φ × Bool) × Bool) × ((Fin h → V) × (Fin h → V) × (Fin h → V))
  let valid : I → Prop := fun i =>
    Adm M i.1.1 i.1.2.1 ∧ (i.1.2.2.2 = true → Adm M i.1.2.1 i.1.2.2.1) ∧
    Function.Injective i.2.1 ∧ Function.Injective i.2.2.1 ∧ Function.Injective i.2.2.2 ∧
    (∀ a b, i.2.2.2 b ≠ i.2.1 a) ∧ (∀ a b, i.2.2.2 b ≠ i.2.2.1 a) ∧
    (∀ a, cls M (i.2.2.1 a) = i.1.1) ∧ (∀ a, cls M (i.2.1 a) = i.1.2.2.1) ∧
    (∀ b, cls M (i.2.2.2 b) = i.1.2.1)
  let Fail : I → Set Ω := fun i => {ω | ∀ a b, ¬ (M.edge ω (i.2.2.1 a) (i.2.2.2 b) ∧
    (i.1.2.2.2 = true → M.edge ω (i.2.2.2 b) (i.2.1 a)))}
  let Bad : I → Set Ω := fun i => if valid i then Fail i else ∅
  have hsub : {ω | ¬ Ext M ω h} ⊆ ⋃ i, Bad i := by
    intro ω hω
    by_contra hnot
    apply hω
    intro α β γ closing hαβ hβγ Af Bf Zf hA hB hZ hZA hZB hBc hAc hZc
    by_contra hne
    apply hnot
    refine Set.mem_iUnion.2 ⟨((α, β, γ, closing), (Af, Bf, Zf)), ?_⟩
    simp only [Bad]
    rw [if_pos ⟨hαβ, hβγ, hA, hB, hZ, hZA, hZB, hBc, hAc, hZc⟩]
    intro a b hab; exact hne ⟨a, b, hab⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ i, M.μ (Bad i) ≤ ∑ _i : I, (1 - ENNReal.ofReal (p ^ 2)) ^ (h * h) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Bad]
        split_ifs with hv
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hv
          exact fail_bound M p hp0 hp1 hpmin h _ _ _ _ h1 h2 _ _ _ h3 h4 h5 h6 h7 h8 h9 h10
        · simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        push_cast; ring

end Prob

end KT7

end


open KidneyCore Classical
noncomputable section

namespace KT7

abbrev Pat (Φ : Type*) (Δ : ℕ) := Σ k : Fin (Δ + 1), (Fin k.val → Φ × Bool)

theorem list_sum_comm {α ι : Type*} [Fintype ι] (l : List α) (f : α → ι → ℝ) :
    ∑ v, (l.map fun t => f t v).sum = (l.map fun t => ∑ v, f t v).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem list_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ t ∈ l, 0 ≤ f t) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf t (List.mem_cons_self ..)) (ih fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'))

theorem list_mul_sum {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ) :
    a * (l.map f).sum = (l.map fun t => a * f t).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

section Agg
variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)
variable [Fintype V] (ω : Ω)

def patOf (c : DirectedCycle (M.economyAt ω).graph) : Pat Φ M.cycleBound :=
  ⟨⟨c.length, Nat.lt_succ_of_le c.length_le_bound⟩, fun j => cls M (c.vertex j)⟩

theorem sum_covers {G : CompatibilityGraph V} (c : DirectedCycle G) (P : V → Prop) [DecidablePred P] (x : ℝ) :
    ∑ v, (if P v then (if c.Covers v then x else 0) else 0) =
      ∑ j, (if P (c.vertex j) then x else 0) := by
  have h1 : ∀ v, (if P v then (if c.Covers v then x else 0) else (0 : ℝ)) =
      if v ∈ Finset.univ.image c.vertex then (if P v then x else 0) else 0 := by
    intro v
    have : c.Covers v ↔ v ∈ Finset.univ.image c.vertex := by
      simp [DirectedCycle.Covers]
    by_cases hP : P v <;> by_cases hc : c.Covers v <;> simp_all
  rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image fun a _ b _ hab => c.vertex_injective hab]

/-- weighted count of `P`-vertices: `∑_v [P v] load v = ∑_t y_t #{j : P (c_t j)}`. -/
theorem sum_load (y : FractionalExchange (M.economyAt ω).graph) (P : V → Prop) [DecidablePred P] :
    ∑ v, (if P v then y.vertexLoad v else 0) =
      (y.terms.map fun t => t.2 * ∑ j, (if P (t.1.vertex j) then (1 : ℝ) else 0)).sum := by
  unfold FractionalExchange.vertexLoad
  have : ∀ v, (if P v then (y.terms.map fun t => if t.1.Covers v then t.2 else 0).sum else 0) =
      (y.terms.map fun t => if P v then (if t.1.Covers v then t.2 else 0) else 0).sum := by
    intro v; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => this v, list_sum_comm]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [sum_covers, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

def lam (y : FractionalExchange (M.economyAt ω).graph) (π : Pat Φ M.cycleBound) : ℝ :=
  (y.terms.map fun t => if patOf M ω t.1 = π then t.2 else 0).sum

def mult (θ : Φ × Bool) {Δ : ℕ} (π : Pat Φ Δ) : ℕ := (Finset.univ.filter fun j => π.2 j = θ).card

theorem lam_nonneg (y : FractionalExchange (M.economyAt ω).graph) (hy : y.IsFeasible)
    (π : Pat Φ M.cycleBound) : 0 ≤ lam M ω y π :=
  list_sum_nonneg _ _ fun t ht => by split_ifs; exacts [hy.1 t ht, le_rfl]

theorem sum_mult_lam [Fintype Φ] (y : FractionalExchange (M.economyAt ω).graph) (θ : Φ × Bool) :
    ∑ π : Pat Φ M.cycleBound, (mult θ π : ℝ) * lam M ω y π =
      (y.terms.map fun t => t.2 * ∑ j, (if cls M (t.1.vertex j) = θ then (1 : ℝ) else 0)).sum := by
  unfold lam
  rw [Finset.sum_congr rfl fun π _ => list_mul_sum _ _ _, list_sum_comm]
  congr 1; apply List.map_congr_left; intro t _
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [mul_comm]; congr 1
  simp only [mult, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [patOf]
  split_ifs <;> simp_all

end Agg

end KT7

end


open KidneyCore Classical
noncomputable section
set_option linter.unusedSectionVars false

namespace KT7

section Det
variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] (M : RandomCompatibilityModel Org V Φ Ω)
variable [Fintype Org] [Fintype V] [Fintype Φ] (ω : Ω)

theorem utility_eq (y : FractionalExchange (M.economyAt ω).graph) (i : Org) :
    y.utility (M.economyAt ω) i =
      ∑ v, (if M.owner v = i ∧ M.utilityBearing v then y.vertexLoad v else 0) := by
  rw [sum_load M ω y (fun v => M.owner v = i ∧ M.utilityBearing v)]
  unfold FractionalExchange.utility
  rfl

theorem cnt_eq {Δ : ℕ} (qn : Pat Φ Δ → ℕ) (θ : Φ × Bool) :
    Fintype.card {s : Σ π : Pat Φ Δ, Fin π.1.val × Fin (qn π) // s.1.2 s.2.1 = θ} =
      ∑ π, mult θ π * qn π := by
  have : (Finset.univ.filter fun s : Σ π : Pat Φ Δ, Fin π.1.val × Fin (qn π) => s.1.2 s.2.1 = θ) =
      Finset.univ.sigma fun π => (Finset.univ.filter fun j => π.2 j = θ) ×ˢ Finset.univ := by
    ext s; simp
  rw [Fintype.card_subtype, this, Finset.card_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mult, Finset.card_product, Finset.card_univ, Fintype.card_fin]

theorem loss_bound (y : FractionalExchange (M.economyAt ω).graph) (hy : y.IsFeasible) :
    ∑ θ : Φ × Bool, ((∑ v, (if cls M v = θ then y.vertexLoad v else 0)) -
      ((∑ π : Pat Φ M.cycleBound, mult θ π * ⌊lam M ω y π⌋₊ : ℕ) : ℝ)) ≤
      Fintype.card (Pat Φ M.cycleBound) * M.cycleBound := by
  have h1 : ∀ θ, (∑ v, (if cls M v = θ then y.vertexLoad v else 0)) =
      ∑ π : Pat Φ M.cycleBound, (mult θ π : ℝ) * lam M ω y π := by
    intro θ
    rw [sum_mult_lam, sum_load]
  simp_rw [h1]
  push_cast
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  have hk : ∀ π : Pat Φ M.cycleBound, ∑ θ : Φ × Bool, (mult θ π : ℝ) = π.1.val := by
    intro π
    have := (Finset.card_eq_sum_card_fiberwise (f := π.2) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [this]; push_cast; rfl
  calc ∑ π : Pat Φ M.cycleBound, ∑ θ : Φ × Bool, (mult θ π : ℝ) * (lam M ω y π - ⌊lam M ω y π⌋₊)
      = ∑ π : Pat Φ M.cycleBound, (π.1.val : ℝ) * (lam M ω y π - ⌊lam M ω y π⌋₊) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← Finset.sum_mul, hk]
    _ ≤ ∑ _π : Pat Φ M.cycleBound, (M.cycleBound : ℝ) := by
        refine Finset.sum_le_sum fun π _ => ?_
        have h0 := lam_nonneg M ω y hy π
        have hf1 := Nat.floor_le h0
        have hf2 := Nat.lt_floor_add_one (lam M ω y π)
        have hkΔ : (π.1.val : ℝ) ≤ M.cycleBound := by exact_mod_cast Nat.le_of_lt_succ π.1.2
        calc (π.1.val : ℝ) * (lam M ω y π - ⌊lam M ω y π⌋₊) ≤ π.1.val * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ ≤ M.cycleBound := by linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- transport step: from the fractional loads to integral per-organization class counts -/
theorem transport_step (y : FractionalExchange (M.economyAt ω).graph) (hy : y.IsFeasible)
    (S : Φ → ℕ) (hS : ∀ a, (S a : ℝ) ≤ ∑ v, (if cls M v = (a, true) then y.vertexLoad v else 0)) :
    ∃ m : Org → Φ → ℕ,
      (∀ i a, m i a ≤ (Finset.univ.filter fun v =>
          M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a).card) ∧
      (∀ a, ∑ i, m i a = S a) ∧
      ((∑ i, (y.utilityFloor (M.economyAt ω) i - ∑ a, m i a : ℕ) : ℕ) : ℝ) ≤
        (∑ a, ((∑ v, (if cls M v = (a, true) then y.vertexLoad v else 0)) - S a)) + 1 := by
  set R : Φ → ℝ := fun a => ∑ v, (if cls M v = (a, true) then y.vertexLoad v else 0) with hRdef
  set Ria : Org → Φ → ℝ := fun i a =>
    ∑ v, (if M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a then y.vertexLoad v else 0)
  set n : Org → Φ → ℕ := fun i a => (Finset.univ.filter fun v =>
    M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a).card
  have hload0 : ∀ v, 0 ≤ y.vertexLoad v := fun v =>
    list_sum_nonneg _ _ fun t ht => by split_ifs; exacts [hy.1 t ht, le_rfl]
  have hRia0 : ∀ i a, 0 ≤ Ria i a := fun i a =>
    Finset.sum_nonneg fun v _ => by split_ifs; exacts [hload0 v, le_rfl]
  have hRian : ∀ i a, Ria i a ≤ n i a := by
    intro i a
    simp only [Ria, n, Finset.card_filter]; push_cast
    exact Finset.sum_le_sum fun v _ => by split_ifs; exacts [hy.2 v, le_rfl]
  have hRsum : ∀ a, ∑ i, Ria i a = R a := by
    intro a
    simp only [Ria, R]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [cls, Prod.mk.injEq, decide_eq_true_eq]
    by_cases hU : M.utilityBearing v <;> by_cases hg : M.group v = a
    · rw [Finset.sum_eq_single (M.owner v)]
      · simp [hU, hg]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    all_goals simp [hU, hg]
  have hutil : ∀ i, y.utility (M.economyAt ω) i = ∑ a, Ria i a := by
    intro i
    rw [utility_eq]
    simp only [Ria]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (M.group v)]
    · split_ifs <;> simp_all
    · intro b _ hb; rw [if_neg]; tauto
    · simp
  set F : Org → Φ → ℝ := fun i a => if R a = 0 then 0 else Ria i a * S a / R a
  have hSR : ∀ a, (S a : ℝ) ≤ R a := hS
  have hF0 : ∀ i a, 0 ≤ F i a := by
    intro i a; simp only [F]; split_ifs with h
    · exact le_rfl
    · have : 0 ≤ R a := le_trans (Nat.cast_nonneg _) (hSR a)
      exact div_nonneg (mul_nonneg (hRia0 i a) (Nat.cast_nonneg _)) this
  have hFR : ∀ i a, F i a ≤ Ria i a := by
    intro i a; simp only [F]; split_ifs with h
    · exact hRia0 i a
    · have hR0 : 0 < R a := lt_of_le_of_ne (le_trans (Nat.cast_nonneg _) (hSR a)) (Ne.symm h)
      rw [mul_div_assoc]
      have : (S a : ℝ) / R a ≤ 1 := (div_le_one hR0).2 (hSR a)
      nlinarith [hRia0 i a, div_nonneg (Nat.cast_nonneg (S a)) hR0.le]
  have hFS : ∀ a, ∑ i, F i a = S a := by
    intro a; simp only [F]; split_ifs with h
    · simp only [Finset.sum_const_zero]
      have := hSR a; rw [h] at this
      have : (S a : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact this.symm
    · rw [← Finset.sum_div, ← Finset.sum_mul, hRsum]; field_simp
  obtain ⟨m, hmn, hmS, hdef⟩ := transport_rounding S n (y.utilityFloor (M.economyAt ω)) F hF0
    (fun i a => (hFR i a).trans (hRian i a)) hFS
  refine ⟨m, hmn, hmS, hdef.trans ?_⟩
  have hb : ∀ i, (y.utilityFloor (M.economyAt ω) i : ℝ) ≤ ∑ a, Ria i a := by
    intro i
    rw [← hutil]
    unfold FractionalExchange.utilityFloor
    have h0 : 0 ≤ y.utility (M.economyAt ω) i := by
      rw [hutil]; exact Finset.sum_nonneg fun a _ => hRia0 i a
    have := Int.floor_le (y.utility (M.economyAt ω) i)
    have h2 : ((Int.toNat ⌊y.utility (M.economyAt ω) i⌋ : ℕ) : ℝ) = (⌊y.utility (M.economyAt ω) i⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.2 h0)]
    linarith
  have hterm : ∀ i, max 0 ((y.utilityFloor (M.economyAt ω) i : ℝ) - ∑ a, F i a) ≤
      ∑ a, (Ria i a - F i a) := by
    intro i
    refine max_le (Finset.sum_nonneg fun a _ => by linarith [hFR i a]) ?_
    rw [Finset.sum_sub_distrib]; linarith [hb i]
  calc (∑ i, max 0 ((y.utilityFloor (M.economyAt ω) i : ℝ) - ∑ a, F i a)) + 1
      ≤ (∑ i, ∑ a, (Ria i a - F i a)) + 1 := by
        linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i]
    _ = (∑ a, (R a - S a)) + 1 := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_sub_distrib, hRsum, hFS]

/-- selection of the slot vertices of each class -/
theorem select (cnt : Φ × Bool → ℕ) (m : Org → Φ → ℕ)
    (hm : ∀ i a, m i a ≤ (Finset.univ.filter fun v =>
          M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a).card)
    (hmS : ∀ a, ∑ i, m i a = cnt (a, true))
    (hcntA : ∀ a, cnt (a, false) ≤ (Finset.univ.filter fun v => cls M v = (a, false)).card) :
    ∃ Sel : Φ × Bool → Finset V, (∀ θ, ∀ v ∈ Sel θ, cls M v = θ) ∧ (∀ θ, (Sel θ).card = cnt θ) ∧
      (∀ a i, ((Sel (a, true)).filter fun v => M.owner v = i).card = m i a) := by
  have hT : ∀ i a, ∃ T : Finset V, T ⊆ (Finset.univ.filter fun v =>
      M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a) ∧ T.card = m i a :=
    fun i a => Finset.exists_subset_card_eq (hm i a)
  choose T hTsub hTcard using hT
  have hA : ∀ a, ∃ T : Finset V, T ⊆ (Finset.univ.filter fun v => cls M v = (a, false)) ∧
      T.card = cnt (a, false) := fun a => Finset.exists_subset_card_eq (hcntA a)
  choose TA hTAsub hTAcard using hA
  let Sel : Φ × Bool → Finset V := fun θ =>
    if θ.2 = true then Finset.univ.biUnion (fun i => T i θ.1) else TA θ.1
  have hmemT : ∀ i a v, v ∈ T i a → M.owner v = i ∧ M.utilityBearing v ∧ M.group v = a :=
    fun i a v hv => (Finset.mem_filter.1 (hTsub i a hv)).2
  have hdisjT : ∀ a, Set.PairwiseDisjoint (↑(Finset.univ : Finset Org)) (fun i => T i a) := by
    intro a i _ i' _ hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne ?_
    exact (hmemT i a v hv).1.symm.trans (hmemT i' a v hv').1
  refine ⟨Sel, ?_, ?_, ?_⟩
  · rintro ⟨a, bb⟩ v hv
    cases bb
    · simp only [Sel, Bool.false_eq_true, if_false] at hv
      exact (Finset.mem_filter.1 (hTAsub a hv)).2
    · simp only [Sel, if_true, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
      obtain ⟨i, hi⟩ := hv
      obtain ⟨_, hU, hg⟩ := hmemT i a v hi
      simp [cls, hU, hg]
  · rintro ⟨a, bb⟩
    cases bb
    · simp only [Sel, Bool.false_eq_true, if_false]; exact hTAcard a
    · simp only [Sel, if_true]
      rw [Finset.card_biUnion (hdisjT a)]
      simp only [hTcard]; exact hmS a
  · intro a i
    simp only [Sel, if_true]
    have : ((Finset.univ.biUnion fun i => T i a).filter fun v => M.owner v = i) = T i a := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i', hi'⟩, ho⟩
        have := (hmemT i' a v hi').1
        rw [this] at ho; subst ho; exact hi'
      · intro hv; exact ⟨⟨i, hv⟩, (hmemT i a v hv).1⟩
    rw [this, hTcard]

theorem lam_pos_exists (y : FractionalExchange (M.economyAt ω).graph) (π : Pat Φ M.cycleBound)
    (h : lam M ω y π ≠ 0) : ∃ t ∈ y.terms, patOf M ω t.1 = π := by
  by_contra hne
  push_neg at hne
  apply h
  unfold lam
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [if_neg (hne t ht)]

theorem cyclicSucc_ne {k : ℕ} (i : Fin k) (hk : 2 ≤ k) : i ≠ cyclicSucc (Fin.pos i) i := by
  intro h
  have := congrArg Fin.val h
  rw [cyclicSucc_val] at this
  split_ifs at this <;> omega

theorem pat_adm (hNull : Null M ω) (c : DirectedCycle (M.economyAt ω).graph) :
    2 ≤ (patOf M ω c).1.val ∧ ∀ j, Adm M ((patOf M ω c).2 j)
      ((patOf M ω c).2 (cyclicSucc (Fin.pos j) j)) := by
  refine ⟨c.length_ge_two, fun j => ?_⟩
  simp only [patOf]
  have hne : c.vertex j ≠ c.vertex (cyclicSucc (Fin.pos j) j) := by
    intro h
    exact cyclicSucc_ne j (show 2 ≤ (patOf M ω c).1.val from c.length_ge_two) (c.vertex_injective h)
  have harc : M.edge ω (c.vertex j) (c.vertex (cyclicSucc (Fin.pos j) j)) := c.compatible j
  by_cases hU : M.utilityBearing (c.vertex (cyclicSucc (Fin.pos j) j))
  · right; exact hNull _ _ hne hU harc
  · left; simp [cls, hU]

theorem realize_all (h : ℕ) (hExt : Ext M ω h) (hNull : Null M ω)
    (y : FractionalExchange (M.economyAt ω).graph)
    (qn : Pat Φ M.cycleBound → ℕ) (hqn : ∀ π, 1 ≤ qn π → lam M ω y π ≠ 0)
    (σ : (Σ π : Pat Φ M.cycleBound, Fin π.1.val × Fin (qn π)) → V) (hσinj : Function.Injective σ)
    (hσcls : ∀ s, cls M (σ s) = s.1.2 s.2.1) :
    ∃ X : Exchange (M.economyAt ω).graph,
      (Finset.univ.filter fun s => ¬ X.Covers (σ s)).card ≤
        Fintype.card (Pat Φ M.cycleBound) * (M.cycleBound * ((M.cycleBound - 1) * h)) := by
  have hσ2 : ∀ π π' (j : Fin π.1.val) (j' : Fin π'.1.val) (c : Fin (qn π)) (c' : Fin (qn π')),
      σ ⟨π, (j, c)⟩ = σ ⟨π', (j', c')⟩ → π = π' ∧ j.val = j'.val ∧ c.val = c'.val := by
    intro π π' j j' c c' hh
    have := hσinj hh
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 this
    have h3 := eq_of_heq h2
    simp only [Prod.mk.injEq] at h3
    exact ⟨rfl, congrArg Fin.val h3.1, congrArg Fin.val h3.2⟩
  let Sπ : ∀ π : Pat Φ M.cycleBound, Fin π.1.val → Finset V := fun π j =>
    Finset.univ.image fun c => σ ⟨π, (j, c)⟩
  have hSπcard : ∀ π j, (Sπ π j).card = qn π := by
    intro π j
    rw [Finset.card_image_of_injective _ (fun c c' hc => Fin.ext (hσ2 _ _ _ _ _ _ hc).2.2)]
    simp
  have hSπcls : ∀ π j, ∀ v ∈ Sπ π j, cls M v = π.2 j := by
    intro π j v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hv
    exact hσcls _
  have hSπdisj : ∀ π i j, i ≠ j → Disjoint (Sπ π i) (Sπ π j) := by
    intro π i j hij
    refine Finset.disjoint_left.2 fun v hv hv' => hij ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c', _, hc'⟩ := Finset.mem_image.1 hv'
    exact Fin.ext (hσ2 _ _ _ _ _ _ hc'.symm).2.1
  have hreal : ∀ π : Pat Φ M.cycleBound, ∃ c : ℕ, qn π ≤ c + (π.1.val - 1) * h ∧ c ≤ qn π ∧
      ∃ x : Fin c → Fin π.1.val → V, (∀ a j, x a j ∈ Sπ π j) ∧
        Function.Injective (fun p : Fin c × Fin π.1.val => x p.1 p.2) ∧
        (∀ a j, M.edge ω (x a j) (x a (cyclicSucc (Fin.pos j) j))) ∧ (0 < c → 2 ≤ π.1.val) := by
    intro π
    by_cases hq : 1 ≤ qn π
    · obtain ⟨t, _, ht⟩ := lam_pos_exists M ω y π (hqn π hq)
      have hadm := pat_adm M ω hNull t.1
      rw [ht] at hadm
      obtain ⟨c, hc, x, hxS, hxinj, hxarc⟩ := realize M ω h hExt π.1.val hadm.1 π.2 hadm.2
        (qn π) (Sπ π) (hSπcard π) (hSπcls π) (hSπdisj π)
      refine ⟨c, hc, ?_, x, hxS, hxinj, hxarc, fun _ => hadm.1⟩
      have h0 : 0 < π.1.val := by have := hadm.1; omega
      have hinj : Function.Injective fun a : Fin c => (⟨x a ⟨0, h0⟩, hxS a _⟩ : {v // v ∈ Sπ π ⟨0, h0⟩}) := by
        intro a a' haa
        have := @hxinj (a, ⟨0, h0⟩) (a', ⟨0, h0⟩) (congrArg Subtype.val haa)
        exact congrArg Prod.fst this
      have := Fintype.card_le_of_injective _ hinj
      simpa [hSπcard] using this
    · refine ⟨0, by omega, by omega, fun a => a.elim0, fun a => a.elim0, fun p => p.1.elim0,
        fun a => a.elim0, fun h => absurd h (lt_irrefl 0)⟩
  choose cc hqc hcq xx hxS hxinj hxarc hk2 using hreal
  -- the vertices of realized cycles come from distinct slots
  have hxmem : ∀ π a j, ∃ c : Fin (qn π), σ ⟨π, (j, c)⟩ = xx π a j := by
    intro π a j
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 (hxS π a j)
    exact ⟨c, hc⟩
  have hxx : ∀ (π π' : Pat Φ M.cycleBound) (a : Fin (cc π)) (a' : Fin (cc π')) i i',
      xx π a i = xx π' a' i' → (⟨π, a⟩ : Σ π, Fin (cc π)) = ⟨π', a'⟩ := by
    intro π π' a a' i i' hh
    obtain ⟨c, hc⟩ := hxmem π a i
    obtain ⟨c', hc'⟩ := hxmem π' a' i'
    obtain ⟨rfl, -, -⟩ := hσ2 _ _ _ _ _ _ (hc.trans (hh.trans hc'.symm))
    have := @hxinj π (a, i) (a', i') hh
    simp only [Prod.mk.injEq] at this
    rw [this.1]
  let J := Σ π : Pat Φ M.cycleBound, Fin (cc π)
  let mk : J → DirectedCycle (M.economyAt ω).graph := fun jj =>
    { length := jj.1.1.val
      length_ge_two := hk2 jj.1 (Fin.pos jj.2)
      length_le_bound := Nat.le_of_lt_succ jj.1.1.2
      vertex := xx jj.1 jj.2
      vertex_injective := fun i i' hii => by
        have := @hxinj jj.1 (jj.2, i) (jj.2, i') hii
        exact congrArg Prod.snd this
      compatible := fun i => hxarc jj.1 jj.2 i }
  have hmk : ∀ jj jj' v, (mk jj).Covers v → (mk jj').Covers v → jj = jj' := by
    rintro ⟨π, a⟩ ⟨π', a'⟩ v ⟨i, hi⟩ ⟨i', hi'⟩
    exact hxx π π' a a' i i' (hi.trans hi'.symm)
  let X : Exchange (M.economyAt ω).graph :=
    { cycles := (Finset.univ : Finset J).toList.map mk
      vertex_disjoint := by
        intro c₁ h1 c₂ h2 hne v ⟨hv1, hv2⟩
        obtain ⟨jj, -, rfl⟩ := List.mem_map.1 h1
        obtain ⟨jj', -, rfl⟩ := List.mem_map.1 h2
        exact hne (congrArg mk (hmk jj jj' v hv1 hv2)) }
  have hcov : ∀ π (a : Fin (cc π)) j, X.Covers (xx π a j) := by
    intro π a j
    exact ⟨mk ⟨π, a⟩, List.mem_map.2 ⟨⟨π, a⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩, j, rfl⟩
  refine ⟨X, ?_⟩
  -- counting
  have hfib : ∀ π (j : Fin π.1.val),
      (Finset.univ.filter fun c : Fin (qn π) => ¬ X.Covers (σ ⟨π, (j, c)⟩)).card ≤ qn π - cc π := by
    intro π j
    choose cidx hcidx using fun a => hxmem π a j
    have hcinj : Function.Injective cidx := by
      intro a a' haa
      have h1 := hcidx a
      have h2 := hcidx a'
      rw [haa, h2] at h1
      have := @hxinj π (a', j) (a, j) h1
      exact (congrArg Prod.fst this).symm
    have hsub : Finset.univ.image cidx ⊆ Finset.univ.filter fun c : Fin (qn π) => X.Covers (σ ⟨π, (j, c)⟩) := by
      intro c hc
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hcidx a]; exact hcov π a j⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (qn π))))
      (fun c => X.Covers (σ ⟨π, (j, c)⟩))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hsig : (Finset.univ.filter fun s : (Σ π : Pat Φ M.cycleBound, Fin π.1.val × Fin (qn π)) =>
      ¬ X.Covers (σ s)) = Finset.univ.sigma fun π =>
        Finset.univ.filter fun p : Fin π.1.val × Fin (qn π) => ¬ X.Covers (σ ⟨π, p⟩) := by
    ext s; simp
  rw [hsig, Finset.card_sigma]
  calc ∑ π, (Finset.univ.filter fun p : Fin π.1.val × Fin (qn π) => ¬ X.Covers (σ ⟨π, p⟩)).card
      ≤ ∑ _π : Pat Φ M.cycleBound, M.cycleBound * ((M.cycleBound - 1) * h) := by
        refine Finset.sum_le_sum fun π _ => ?_
        have hprod : (Finset.univ.filter fun p : Fin π.1.val × Fin (qn π) => ¬ X.Covers (σ ⟨π, p⟩)) =
            (Finset.univ.sigma (fun j : Fin π.1.val => Finset.univ.filter fun c : Fin (qn π) =>
              ¬ X.Covers (σ ⟨π, (j, c)⟩))).map (Equiv.sigmaEquivProd _ _).toEmbedding := by
          ext ⟨j, c⟩; simp
        rw [hprod, Finset.card_map, Finset.card_sigma]
        have hkΔ : π.1.val ≤ M.cycleBound := Nat.le_of_lt_succ π.1.2
        calc ∑ j : Fin π.1.val, (Finset.univ.filter fun c : Fin (qn π) =>
              ¬ X.Covers (σ ⟨π, (j, c)⟩)).card ≤ ∑ _j : Fin π.1.val, (M.cycleBound - 1) * h := by
              refine Finset.sum_le_sum fun j _ => (hfib π j).trans ?_
              have := hqc π
              have : (π.1.val - 1) * h ≤ (M.cycleBound - 1) * h :=
                Nat.mul_le_mul_right _ (by omega)
              omega
          _ = π.1.val * ((M.cycleBound - 1) * h) := by simp
          _ ≤ M.cycleBound * ((M.cycleBound - 1) * h) := Nat.mul_le_mul_right _ hkΔ
    _ = _ := by simp

theorem det_round (h : ℕ) (hExt : Ext M ω h) (hNull : Null M ω)
    (y : FractionalExchange (M.economyAt ω).graph) (hy : y.IsFeasible) :
    ∃ X : Exchange (M.economyAt ω).graph,
      (aggregateDeficit (M.economyAt ω) (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
        (Fintype.card (Pat Φ M.cycleBound) * M.cycleBound : ℕ) + 1 +
          (Fintype.card (Pat Φ M.cycleBound) * (M.cycleBound * ((M.cycleBound - 1) * h)) : ℕ) := by
  set Δ := M.cycleBound with hΔ
  set qn : Pat Φ Δ → ℕ := fun π => ⌊lam M ω y π⌋₊ with hqndef
  let I := Σ π : Pat Φ Δ, Fin π.1.val × Fin (qn π)
  let slotCls : I → Φ × Bool := fun s => s.1.2 s.2.1
  set cnt : Φ × Bool → ℕ := fun θ => Fintype.card {s : I // slotCls s = θ} with hcntdef
  have hcnt : ∀ θ, cnt θ = ∑ π, mult θ π * qn π := fun θ => cnt_eq qn θ
  set R : Φ × Bool → ℝ := fun θ => ∑ v, (if cls M v = θ then y.vertexLoad v else 0) with hRdef
  have hR : ∀ θ, R θ = ∑ π : Pat Φ Δ, (mult θ π : ℝ) * lam M ω y π := by
    intro θ; simp only [hRdef]; rw [sum_mult_lam, sum_load]
  have hcntR : ∀ θ, (cnt θ : ℝ) ≤ R θ := by
    intro θ; rw [hcnt, hR]; push_cast
    exact Finset.sum_le_sum fun π _ =>
      mul_le_mul_of_nonneg_left (Nat.floor_le (lam_nonneg M ω y hy π)) (Nat.cast_nonneg _)
  have hRle : ∀ θ, R θ ≤ (Finset.univ.filter fun v => cls M v = θ).card := by
    intro θ; simp only [hRdef, Finset.card_filter]; push_cast
    exact Finset.sum_le_sum fun v _ => by split_ifs; exacts [hy.2 v, le_rfl]
  obtain ⟨m, hm, hmS, hdef⟩ := transport_step M ω y hy (fun a => cnt (a, true)) (fun a => hcntR _)
  obtain ⟨Sel, hSelcls, hSelcard, hSelorg⟩ := select M cnt m hm hmS
    (fun a => by have := (hcntR (a, false)).trans (hRle (a, false)); exact_mod_cast this)
  have hcardeq : ∀ θ, Fintype.card {s : I // slotCls s = θ} = Fintype.card {v // v ∈ Sel θ} := by
    intro θ; rw [Fintype.card_coe, hSelcard]
  let e : ∀ θ, {s : I // slotCls s = θ} ≃ {v // v ∈ Sel θ} := fun θ =>
    Fintype.equivOfCardEq (hcardeq θ)
  let σ : I → V := fun s => (e (slotCls s) ⟨s, rfl⟩).1
  have hσmem : ∀ s, σ s ∈ Sel (slotCls s) := fun s => (e (slotCls s) ⟨s, rfl⟩).2
  have hσcls : ∀ s, cls M (σ s) = slotCls s := fun s => hSelcls _ _ (hσmem s)
  have key : ∀ θ θ' (hθ : θ = θ') (x : {s : I // slotCls s = θ}) (x' : {s : I // slotCls s = θ'}),
      (e θ x).1 = (e θ' x').1 → x.1 = x'.1 := by
    intro θ θ' hθ; subst hθ; intro x x' hh
    exact congrArg Subtype.val ((e θ).injective (Subtype.ext hh))
  have hσinj : Function.Injective σ := by
    intro s s' hh
    have hθ : slotCls s = slotCls s' := by rw [← hσcls, ← hσcls, hh]
    exact key _ _ hθ ⟨s, rfl⟩ ⟨s', rfl⟩ hh
  have hσsurj : ∀ θ, ∀ v ∈ Sel θ, ∃ s, σ s = v := by
    intro θ v hv
    let x := (e θ).symm ⟨v, hv⟩
    refine ⟨x.1, ?_⟩
    have h1 : ∀ θ' (x' : {s : I // slotCls s = θ'}), σ x'.1 = (e θ' x').1 := by
      intro θ' x'; obtain ⟨s, rfl⟩ := x'; rfl
    rw [h1 θ x]; simp [x]
  obtain ⟨X, hunc⟩ := realize_all M ω h hExt hNull y qn
    (fun π hq hl => by simp only [hqndef, hl, Nat.floor_zero] at hq; omega) σ hσinj hσcls
  -- deficit accounting
  set SelAll : Finset V := Finset.univ.biUnion Sel with hSelAll
  have hSeldisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Φ × Bool))) Sel := by
    intro θ _ θ' _ hne
    exact Finset.disjoint_left.2 fun v hv hv' => hne ((hSelcls θ v hv).symm.trans (hSelcls θ' v hv'))
  set b := y.utilityFloor (M.economyAt ω) with hbdef
  set Msel : Org → ℕ := fun i => (SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v).card
  set unc : Org → ℕ := fun i =>
    (SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v ∧ ¬ X.Covers v).card
  have hMsel : ∀ i, Msel i = ∑ a, m i a := by
    intro i
    simp only [Msel, hSelAll]
    rw [Finset.filter_biUnion, Finset.card_biUnion (fun θ _ θ' _ hne => Finset.disjoint_filter_filter
      (hSeldisj (Finset.mem_coe.2 (Finset.mem_univ θ)) (Finset.mem_coe.2 (Finset.mem_univ θ')) hne))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    have hT : ((Sel (a, true)).filter fun v => M.owner v = i ∧ M.utilityBearing v) =
        (Sel (a, true)).filter fun v => M.owner v = i := by
      apply Finset.filter_congr
      intro v hv
      have := hSelcls _ v hv
      simp only [cls, Prod.mk.injEq, decide_eq_true_eq] at this
      tauto
    have hF : ((Sel (a, false)).filter fun v => M.owner v = i ∧ M.utilityBearing v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro v hv
      have := hSelcls _ v hv
      simp only [cls, Prod.mk.injEq, decide_eq_false_iff_not] at this
      tauto
    rw [hT, hF, hSelorg, Finset.card_empty, add_zero]
  have hu : ∀ i, Msel i ≤ organizationUtility (M.economyAt ω) X i + unc i := by
    intro i
    have h1 : (SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v ∧ X.Covers v).card ≤
        organizationUtility (M.economyAt ω) X i := by
      unfold organizationUtility
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.2
    have h2 := Finset.card_filter_add_card_filter_not
      (s := SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v) (fun v => X.Covers v)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : (SelAll.filter fun v => (M.owner v = i ∧ M.utilityBearing v) ∧ X.Covers v) =
        SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v ∧ X.Covers v := by
      apply Finset.filter_congr; intro v _; tauto
    have e2 : (SelAll.filter fun v => (M.owner v = i ∧ M.utilityBearing v) ∧ ¬ X.Covers v) =
        SelAll.filter fun v => M.owner v = i ∧ M.utilityBearing v ∧ ¬ X.Covers v := by
      apply Finset.filter_congr; intro v _; tauto
    rw [e1, e2] at h2
    simp only [Msel, unc]; omega
  have hunc_sum : ∑ i, unc i ≤ Fintype.card (Pat Φ Δ) * (Δ * ((Δ - 1) * h)) := by
    have h1 : ∑ i, unc i ≤ (SelAll.filter fun v => ¬ X.Covers v).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := M.owner) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨⟨hv.1, hv.2.2.2⟩, hv.2.1⟩
    have h2 : (SelAll.filter fun v => ¬ X.Covers v) ⊆
        (Finset.univ.filter fun s => ¬ X.Covers (σ s)).image σ := by
      intro v hv
      obtain ⟨hvS, hvc⟩ := Finset.mem_filter.1 hv
      obtain ⟨θ, _, hθ⟩ := Finset.mem_biUnion.1 hvS
      obtain ⟨s, rfl⟩ := hσsurj θ v hθ
      exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvc⟩, rfl⟩
    exact h1.trans ((Finset.card_le_card h2).trans (Finset.card_image_le.trans hunc))
  have hbM : ((∑ i, (b i - Msel i : ℕ) : ℕ) : ℝ) ≤ (Fintype.card (Pat Φ Δ) * Δ : ℕ) + 1 := by
    have h1 : (∑ i, (b i - Msel i : ℕ) : ℕ) = ∑ i, (b i - ∑ a, m i a : ℕ) := by
      simp only [hMsel]
    rw [h1]
    refine hdef.trans ?_
    have hl := loss_bound M ω y hy
    have h2 : ∑ a, (R (a, true) - (cnt (a, true) : ℝ)) ≤
        ∑ θ : Φ × Bool, (R θ - (cnt θ : ℝ)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Fintype.sum_bool]
      linarith [hcntR (a, false)]
    have h3 : ∑ θ : Φ × Bool, (R θ - (cnt θ : ℝ)) ≤ (Fintype.card (Pat Φ Δ) * Δ : ℕ) := by
      push_cast
      convert hl using 3 with θ
      rw [hcnt]
    linarith
  -- assemble
  have hfinal : aggregateDeficit (M.economyAt ω) b X ≤
      (∑ i, (b i - Msel i : ℕ)) + ∑ i, unc i := by
    unfold aggregateDeficit
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hu i
    unfold positiveDeficit
    split_ifs <;> omega
  have hf' : (aggregateDeficit (M.economyAt ω) b X : ℝ) ≤
      ((∑ i, (b i - Msel i : ℕ) : ℕ) : ℝ) + ((∑ i, unc i : ℕ) : ℝ) := by
    exact_mod_cast hfinal
  have hu' : ((∑ i, unc i : ℕ) : ℝ) ≤ (Fintype.card (Pat Φ Δ) * (Δ * ((Δ - 1) * h)) : ℕ) := by
    exact_mod_cast hunc_sum
  refine ⟨X, ?_⟩
  linarith

end Det


theorem num7 (n g : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (h : ℕ) (hh1 : 1 ≤ h)
    (hh : (8 + 6 * g) * Real.log (n + 2) / p ^ 2 ≤ h) :
    (((2 * g) ^ 3 * 2 * (n ^ h) ^ 3 : ℕ) : ℝ) * (1 - p ^ 2) ^ (h * h) ≤ ((n + 2 : ℝ)⁻¹) ^ 4 := by
  set L := Real.log (n + 2) with hL
  have hx : (0 : ℝ) < n + 2 := by positivity
  have hx2 : (2 : ℝ) ≤ n + 2 := by have := n.cast_nonneg (α := ℝ); linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hexpL : Real.exp L = n + 2 := Real.exp_log hx
  have hp2 : 0 < p ^ 2 := by positivity
  have hp21 : p ^ 2 ≤ 1 := by nlinarith
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hkey : (8 + 6 * g) * L ≤ p ^ 2 * h := by
    rw [div_le_iff₀ hp2] at hh; linarith
  -- pieces
  have h1 : (((n ^ h) ^ 3 : ℕ) : ℝ) ≤ Real.exp (3 * h * L) := by
    have : ((n : ℝ) ^ (3 * h)) ≤ (n + 2 : ℝ) ^ (3 * h) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    calc (((n ^ h) ^ 3 : ℕ) : ℝ) = (n : ℝ) ^ (3 * h) := by push_cast; ring
      _ ≤ (n + 2 : ℝ) ^ (3 * h) := this
      _ = Real.exp (3 * h * L) := by
          rw [← hexpL, ← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : (1 - p ^ 2) ^ (h * h) ≤ Real.exp (-(p ^ 2 * (h * h : ℕ))) := by
    have : 1 - p ^ 2 ≤ Real.exp (-p ^ 2) := by linarith [Real.add_one_le_exp (-p ^ 2)]
    calc (1 - p ^ 2) ^ (h * h) ≤ Real.exp (-p ^ 2) ^ (h * h) :=
          pow_le_pow_left₀ (by linarith) this _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : 3 * h * L + -(p ^ 2 * (h * h : ℕ)) ≤ -((5 + 6 * g : ℕ) * L) := by
    push_cast
    have : p ^ 2 * ((h : ℝ) * h) = h * (p ^ 2 * h) := by ring
    rw [this]
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hkey (show (0:ℝ) ≤ h by linarith),
      mul_nonneg (sub_nonneg.2 hhr) (show 0 ≤ (5 + 6 * (g : ℝ)) * L by positivity)]
  have hexp : Real.exp (-((5 + 6 * g : ℕ) * L)) = ((n + 2 : ℝ) ^ (5 + 6 * g))⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, hexpL]
  have hc : (((2 * g) ^ 3 * 2 : ℕ) : ℝ) ≤ (n + 2 : ℝ) ^ (1 + 6 * g) := by
    have h4 : (2 * g) ^ 3 * 2 ≤ 2 ^ (1 + 6 * g) := by
      have := Nat.lt_two_pow_self (n := 2 * g)
      have : (2 * g) ^ 3 ≤ (2 ^ (2 * g)) ^ 3 := Nat.pow_le_pow_left this.le 3
      calc (2 * g) ^ 3 * 2 ≤ (2 ^ (2 * g)) ^ 3 * 2 := Nat.mul_le_mul_right _ this
        _ = 2 ^ (1 + 6 * g) := by rw [← pow_mul, pow_add]; ring_nf
    calc (((2 * g) ^ 3 * 2 : ℕ) : ℝ) ≤ ((2 ^ (1 + 6 * g) : ℕ) : ℝ) := by exact_mod_cast h4
      _ = (2 : ℝ) ^ (1 + 6 * g) := by push_cast; ring
      _ ≤ (n + 2 : ℝ) ^ (1 + 6 * g) := pow_le_pow_left₀ (by norm_num) hx2 _
  have hpos : (0 : ℝ) < (n + 2) ^ (5 + 6 * g) := by positivity
  calc (((2 * g) ^ 3 * 2 * (n ^ h) ^ 3 : ℕ) : ℝ) * (1 - p ^ 2) ^ (h * h)
      = (((2 * g) ^ 3 * 2 : ℕ) : ℝ) * ((((n ^ h) ^ 3 : ℕ) : ℝ) * (1 - p ^ 2) ^ (h * h)) := by
        push_cast; ring
    _ ≤ (((2 * g) ^ 3 * 2 : ℕ) : ℝ) * (Real.exp (3 * h * L) * Real.exp (-(p ^ 2 * (h * h : ℕ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_nonneg (by linarith) _)
          (Real.exp_pos _).le) (Nat.cast_nonneg _)
    _ ≤ (((2 * g) ^ 3 * 2 : ℕ) : ℝ) * Real.exp (-((5 + 6 * g : ℕ) * L)) := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (Nat.cast_nonneg _)
    _ ≤ (n + 2 : ℝ) ^ (1 + 6 * g) * ((n + 2 : ℝ) ^ (5 + 6 * g))⁻¹ := by
        rw [hexp]; exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hpos.le)
    _ = ((n + 2 : ℝ)⁻¹) ^ 4 := by
        have : (n + 2 : ℝ) ^ (5 + 6 * g) = (n + 2) ^ (1 + 6 * g) * (n + 2) ^ 4 := by
          rw [← pow_add]; ring_nf
        rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow]

open MeasureTheory in
theorem main :
    ∀ (g : ℕ) (p : ℝ) (Δ : ℕ), 0 < g → 0 < p → p ≤ 1 → 2 ≤ Δ →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p Δ →
          M.μ {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : Exchange (M.economyAt ω).graph,
              (aggregateDeficit (M.economyAt ω)
                (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  logarithmicBound C₀ (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) := by
  intro g p Δ hg hp0 hp1 hΔ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set P : ℕ := ∑ k ∈ Finset.range (Δ + 1), (2 * g) ^ k with hPdef
  set K : ℝ := (8 + 6 * g) / p ^ 2 with hKdef
  have hK : 0 < K := by positivity
  set Q : ℕ := P * (Δ * (Δ - 1)) with hQdef
  set C₀ : ℝ := ((P * Δ : ℕ) + 1) / Real.log 2 + (Q : ℝ) * (K + 1 / Real.log 2) with hC₀
  refine ⟨C₀, by positivity, ?_⟩
  intro Org V Φ Ω _ _ _ _ _ _ M hpar
  obtain ⟨hgΦ, hΔM, -, -, hpmin, -⟩ := hpar
  haveI : Fintype Φ := Fintype.ofFinite Φ
  haveI : IsProbabilityMeasure M.μ := ⟨M.probability⟩
  have hn : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  set n := Nat.card V with hndef
  set L := Real.log (n + 2) with hLdef
  have hL2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
  have hL0 : 0 < L := hlog2.trans_le hL2
  set h := ⌈K * L⌉₊ with hhdef
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hhK : (h : ℝ) ≤ K * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hcardPat : Fintype.card (Pat Φ M.cycleBound) = P := by
    rw [hΔM]
    simp only [Pat, Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card, hgΦ, hPdef]
    rw [Fin.sum_univ_eq_sum_range (fun k => (g * 2) ^ k)]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsub : {ω | Ext M ω h ∧ Null M ω} ⊆
      {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
        ∃ X : Exchange (M.economyAt ω).graph,
          (aggregateDeficit (M.economyAt ω) (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
            logarithmicBound C₀ (Nat.card V)} := by
    rintro ω ⟨hE, hN⟩ y hy
    obtain ⟨X, hX⟩ := det_round M ω h hE hN y hy
    refine ⟨X, hX.trans ?_⟩
    rw [hcardPat, hΔM]
    unfold logarithmicBound
    have hq : ((P * (Δ * ((Δ - 1) * h)) : ℕ) : ℝ) = (Q : ℝ) * h := by
      rw [hQdef]; push_cast; ring
    rw [hq]
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL2
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hPΔ0 : (0 : ℝ) ≤ (P * Δ : ℕ) := Nat.cast_nonneg _
    have e1 : C₀ * L = ((P * Δ : ℕ) + 1) * (L / Real.log 2) + (Q : ℝ) * (K * L + L / Real.log 2) := by
      rw [hC₀]; field_simp
    rw [show Real.log (↑(Nat.card V) + 2) = L from rfl, e1]
    nlinarith [mul_le_mul_of_nonneg_left hhK hQ0, mul_le_mul_of_nonneg_left h1 hQ0,
      mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (P * Δ : ℕ) + 1 by positivity)]
  have hgood : MeasurableSet {ω | Ext M ω h ∧ Null M ω} := (Set.toFinite _).measurableSet
  have hbad : M.μ {ω | Ext M ω h ∧ Null M ω}ᶜ ≤ ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 4) := by
    have hs : {ω | Ext M ω h ∧ Null M ω}ᶜ ⊆ {ω | ¬ Ext M ω h} ∪ {ω | ¬ Null M ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hω
      rcases hω with hω | hω
      · exact Or.inl hω
      · exact Or.inr hω
    have hcls2 : Fintype.card (Φ × Bool) = 2 * g := by
      rw [Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card, hgΦ]; ring
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have hnum := num7 n g p hp0 hp1 h hh1 (by
      have := Nat.le_ceil (K * L)
      calc (8 + 6 * (g : ℝ)) * Real.log (n + 2) / p ^ 2 = K * L := by rw [hKdef]; ring
        _ ≤ h := this)
    calc M.μ {ω | Ext M ω h ∧ Null M ω}ᶜ
        ≤ M.μ ({ω | ¬ Ext M ω h} ∪ {ω | ¬ Null M ω}) := measure_mono hs
      _ ≤ M.μ {ω | ¬ Ext M ω h} + M.μ {ω | ¬ Null M ω} := measure_union_le _ _
      _ = M.μ {ω | ¬ Ext M ω h} := by rw [null_bad, add_zero]
      _ ≤ _ := (ext_bad M p hp0 hp1 hpmin h).trans ?_
      _ ≤ _ := le_rfl
    rw [hcls2, ← hn]
    have : ((((2 * g) ^ 3 * 2 * (n ^ h) ^ 3 : ℕ)) : ENNReal) *
        (1 - ENNReal.ofReal (p ^ 2)) ^ (h * h) =
        ENNReal.ofReal ((((2 * g) ^ 3 * 2 * (n ^ h) ^ 3 : ℕ) : ℝ) * (1 - p ^ 2) ^ (h * h)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (p := 1 - p ^ 2) (by linarith),
        ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    rw [this]
    exact ENNReal.ofReal_le_ofReal hnum
  have htail : fourthPowerTail n = ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 4) := by
    unfold fourthPowerTail
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 2
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [ge_iff_le, htail]
  calc 1 - ENNReal.ofReal (((n + 2 : ℝ)⁻¹) ^ 4)
      ≤ 1 - M.μ {ω | Ext M ω h ∧ Null M ω}ᶜ := tsub_le_tsub_left hbad _
    _ = M.μ {ω | Ext M ω h ∧ Null M ω} := by
        rw [prob_compl_eq_one_sub hgood, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    _ ≤ _ := measure_mono hsub

end KT7

end

theorem solution :
    ∀ (g : ℕ) (p : ℝ) (Δ : ℕ), 0 < g → 0 < p → p ≤ 1 → 2 ≤ Δ →
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : KidneyCore.RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p Δ →
          M.μ {ω | ∀ y : KidneyCore.FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : KidneyCore.Exchange (M.economyAt ω).graph,
              (KidneyCore.aggregateDeficit (M.economyAt ω)
                (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  KidneyCore.logarithmicBound C₀ (Nat.card V)} ≥
            1 - KidneyCore.fourthPowerTail (Nat.card V) :=
  KT7.main
