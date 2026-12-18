-- Prove2me | solution 1 for EFXMultigraph.corollary_A_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:52.118741+00:00
-- url     : https://prove2.me/submissions/5255ae09-2db1-4bcb-adfe-714db1489450

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false


namespace EFXMultigraph
namespace PkgA

section Cancel
variable {G : Type*} [DecidableEq G]

theorem canc_union {v : Finset G → ℝ} (hc : IsCancelable v) {S T : Finset G} (hST : v S ≤ v T) :
    ∀ U : Finset G, Disjoint U (S ∪ T) → v (S ∪ U) ≤ v (T ∪ U) := by
  intro U
  refine Finset.induction_on U ?_ ?_
  · intro _; simpa using hST
  · intro a U ha ih hU
    have hU' : Disjoint U (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hU
    have h1 := ih hU'
    have haST : a ∉ S ∪ T := fun h => Finset.disjoint_left.mp hU (Finset.mem_insert_self _ _) h
    have hnot : a ∉ (S ∪ U) ∪ (T ∪ U) := by
      simp only [Finset.mem_union, not_or] at haST ⊢
      exact ⟨⟨haST.1, ha⟩, haST.2, ha⟩
    rw [Finset.union_insert, Finset.union_insert]
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    exact absurd (hc (S ∪ U) (T ∪ U) a hnot hlt) (not_lt.mpr h1)

theorem canc_strict {v : Finset G → ℝ} (hc : IsCancelable v) {S T U : Finset G}
    (hU : Disjoint U (S ∪ T)) (h : v (S ∪ U) < v (T ∪ U)) : v S < v T := by
  by_contra h'
  have h' := le_of_not_gt h'
  have := canc_union hc h' U (by rw [Finset.union_comm]; exact hU)
  linarith

theorem exch {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {U : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∉ U) (hb : b ∉ U) : v (insert a U) ≤ v (insert b U) := by
  have hd : Disjoint U ({a} ∪ {b}) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ha hx
    · exact hb hx
  have := canc_union hc hab U hd
  rw [Finset.insert_eq a U, Finset.insert_eq b U]
  exact this

/-- removing the larger of two goods gives no more value -/
theorem exch_erase {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {A : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∈ A) (hb : b ∈ A) : v (A.erase b) ≤ v (A.erase a) := by
  by_cases h : a = b
  · subst h; exact le_rfl
  have e1 : A.erase b = insert a ((A.erase a).erase b) := by
    rw [Finset.erase_right_comm, Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨h, ha⟩
  have e2 : A.erase a = insert b ((A.erase a).erase b) := by
    rw [Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
  calc v (A.erase b) = v (insert a ((A.erase a).erase b)) := congrArg v e1
    _ ≤ v (insert b ((A.erase a).erase b)) := exch hc hab (by simp) (by simp)
    _ = v (A.erase a) := congrArg v e2.symm

/-- no two partitions of the same set with both parts strictly better -/
theorem no_strict_dom {v : Finset G → ℝ} (hc : IsCancelable v) {A₁ A₂ B₁ B₂ : Finset G}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    ¬ (v B₁ < v A₁ ∧ v B₂ < v A₂) := by
  rintro ⟨h1, h2⟩
  have memA : ∀ x, x ∈ B₁ ∪ B₂ → x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx; rw [← hsame] at hx; exact Finset.mem_union.mp hx
  have memB : ∀ x, x ∈ A₁ ∪ A₂ → x ∈ B₁ ∨ x ∈ B₂ := by
    intro x hx; rw [hsame] at hx; exact Finset.mem_union.mp hx
  set a := A₁ ∩ B₁
  set b := A₁ ∩ B₂
  set c := A₂ ∩ B₁
  set d := A₂ ∩ B₂
  have eB1 : B₁ = c ∪ a := by
    ext x; simp only [c, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eA1 : A₁ = b ∪ a := by
    ext x; simp only [b, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eB2 : B₂ = b ∪ d := by
    ext x; simp only [b, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have eA2 : A₂ = c ∪ d := by
    ext x; simp only [c, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have dA := Finset.disjoint_left.mp hA
  have dB := Finset.disjoint_left.mp hB
  have hcb : v c < v b := by
    rw [eB1, eA1] at h1
    refine canc_strict hc ?_ h1
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [a, b, c, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA hx.1 h.1
    · exact dB hx.2 h.2
  have hbc : v b < v c := by
    rw [eB2, eA2] at h2
    have h2' : v (b ∪ d) < v (c ∪ d) := h2
    refine canc_strict hc ?_ h2'
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [b, c, d, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA h.1 hx.1
    · exact dB h.2 hx.2
  linarith

theorem real_one (a1 a2 b1 b2 : ℝ) (h1 : ¬ (b1 < a1 ∧ b2 < a2)) (h2 : ¬ (b1 < a2 ∧ b2 < a1)) :
    min b1 b2 < min a1 a2 → max a1 a2 ≤ max b1 b2 := by
  intro h
  by_contra hc
  have hc := lt_of_not_ge hc
  rcases min_lt_iff.mp h with hb | hb <;> rw [lt_min_iff] at hb <;>
    rcases max_choice a1 a2 with hm | hm <;> rw [hm] at hc <;> rw [max_lt_iff] at hc
  · exact h2 ⟨hb.2, hc.2⟩
  · exact h1 ⟨hb.1, hc.2⟩
  · exact h1 ⟨hc.1, hb.2⟩
  · exact h2 ⟨hc.1, hb.1⟩

theorem lemmaA4_core {v : Finset G → ℝ} (hc : IsCancelable v) (A₁ A₂ B₁ B₂ : Finset G)
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    (min (v B₁) (v B₂) < min (v A₁) (v A₂) → max (v A₁) (v A₂) ≤ max (v B₁) (v B₂)) ∧
    (|v B₁ - v B₂| ≤ |v A₁ - v A₂| →
      min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) ∧ max (v B₁) (v B₂) ≤ max (v A₁) (v A₂)) := by
  have n1 := no_strict_dom hc hA hB hsame
  have n2 := no_strict_dom hc hA.symm hB (by rw [Finset.union_comm]; exact hsame)
  have n3 := no_strict_dom hc hB hA hsame.symm
  have n4 := no_strict_dom hc hB.symm hA (by rw [Finset.union_comm]; exact hsame.symm)
  have r1 := real_one (v A₁) (v A₂) (v B₁) (v B₂) n1 n2
  have r2 := real_one (v B₁) (v B₂) (v A₁) (v A₂) n3 n4
  refine ⟨r1, fun h => ?_⟩
  have h : max (v B₁) (v B₂) - min (v B₁) (v B₂) ≤ max (v A₁) (v A₂) - min (v A₁) (v A₂) := by
    rw [max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm (v B₂), abs_sub_comm (v A₂)]; exact h
  have m1 : min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) := by
    by_contra hc'
    have hc' := lt_of_not_ge hc'
    have := r1 hc'
    linarith
  refine ⟨m1, ?_⟩
  rcases lt_or_eq_of_le m1 with hl | he
  · exact r2 hl
  · linarith

end Cancel

section ModPRBasics
variable {G : Type*} [DecidableEq G]

theorem step_data {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P') :
    (∃ g ∈ P.2, v P.1 < v (P.2.erase g) ∧ P' = (insert g P.1, P.2.erase g)) ∨
    (∃ g ∈ P.1, v P.2 < v (P.1.erase g) ∧ P' = (P.1.erase g, insert g P.2)) := by
  rcases h with ⟨_, g, hg, _, hlt, he⟩ | ⟨_, g, hg, _, hlt, he⟩
  · exact Or.inl ⟨g, hg, hlt, he⟩
  · exact Or.inr ⟨g, hg, hlt, he⟩

theorem step_swap {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P') :
    ModPRStep v P.swap P'.swap := by
  rcases h with ⟨h1, g, hg, hmax, hlt, he⟩ | ⟨h1, g, hg, hmax, hlt, he⟩
  · right; exact ⟨h1, g, hg, hmax, hlt, by subst he; rfl⟩
  · left; exact ⟨h1, g, hg, hmax, hlt, by subst he; rfl⟩

theorem exec_swap {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) : ModPRExec v (fun s => (σ s).swap) len :=
  fun s hs => step_swap (h s hs)

theorem move_part {L H : Finset G} {g : G} (hg : g ∈ H) (hd : Disjoint L H) :
    Disjoint (insert g L) (H.erase g) ∧ insert g L ∪ H.erase g = L ∪ H := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨by simp, hd.mono_right (Finset.erase_subset _ _)⟩
  · ext x
    by_cases hx : x = g
    · subst hx; simp [hg]
    · simp [hx]

theorem step_part {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P')
    (hd : Disjoint P.1 P.2) : Disjoint P'.1 P'.2 ∧ P'.1 ∪ P'.2 = P.1 ∪ P.2 := by
  rcases step_data h with ⟨g, hg, _, rfl⟩ | ⟨g, hg, _, rfl⟩
  · exact move_part hg hd
  · obtain ⟨h1, h2⟩ := move_part hg hd.symm
    exact ⟨h1.symm, by rw [Finset.union_comm, h2, Finset.union_comm]⟩

theorem exec_part {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) (hd : Disjoint (σ 0).1 (σ 0).2) :
    ∀ s, s ≤ len → Disjoint (σ s).1 (σ s).2 ∧ (σ s).1 ∪ (σ s).2 = (σ 0).1 ∪ (σ 0).2 := by
  intro s
  induction s with
  | zero => intro _; exact ⟨hd, rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := step_part (h s (by omega)) h1
    exact ⟨h3, h4.trans h2⟩

theorem run_part {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    {P Q : Finset G × Finset G} (h : ModPRRun v σ len P Q) (hd : Disjoint P.1 P.2) :
    Disjoint Q.1 Q.2 ∧ Q.1 ∪ Q.2 = P.1 ∪ P.2 := by
  obtain ⟨h0, hl, hex, _⟩ := h
  subst h0; subst hl
  exact exec_part hex hd len le_rfl

theorem step_strict2 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) {L H : Finset G} {g : G}
    (hlt : v L < v (H.erase g)) : v L < v H :=
  lt_of_lt_of_le hlt (hmono _ _ (Finset.erase_subset _ _))

theorem move_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {L H : Finset G} {g : G} (hg : g ∈ H) (hd : Disjoint L H) (hlt : v L < v (H.erase g)) :
    v (insert g L) ≤ v H ∧ v (H.erase g) ≤ v H ∧ v L ≤ v (insert g L) := by
  refine ⟨?_, hmono _ _ (Finset.erase_subset _ _), hmono _ _ (Finset.subset_insert _ _)⟩
  by_contra hc'
  have hc' := lt_of_not_ge hc'
  have hgn : g ∉ L ∪ H.erase g := by
    simp only [Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hd h hg, by simp⟩
  have e : insert g (H.erase g) = H := Finset.insert_erase hg
  have := hc L (H.erase g) g hgn (by rw [e]; exact hc')
  linarith

theorem step_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {P P' : Finset G × Finset G} (h : ModPRStep v P P') (hd : Disjoint P.1 P.2) :
    max (v P'.1) (v P'.2) ≤ max (v P.1) (v P.2) ∧ min (v P.1) (v P.2) ≤ min (v P'.1) (v P'.2) := by
  rcases step_data h with ⟨g, hg, hlt, rfl⟩ | ⟨g, hg, hlt, rfl⟩
  · obtain ⟨a1, a2, a3⟩ := move_A5 hmono hc hg hd hlt
    refine ⟨max_le (a1.trans (le_max_right _ _)) (a2.trans (le_max_right _ _)), ?_⟩
    exact le_min ((min_le_left _ _).trans a3) ((min_le_left _ _).trans hlt.le)
  · obtain ⟨a1, a2, a3⟩ := move_A5 hmono hc hg hd.symm hlt
    refine ⟨max_le (a2.trans (le_max_left _ _)) (a1.trans (le_max_left _ _)), ?_⟩
    exact le_min ((min_le_right _ _).trans hlt.le) ((min_le_right _ _).trans a3)

theorem exec_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) (hd : Disjoint (σ 0).1 (σ 0).2) :
    ∀ s, s ≤ len → max (v (σ s).1) (v (σ s).2) ≤ max (v (σ 0).1) (v (σ 0).2) ∧
      min (v (σ 0).1) (v (σ 0).2) ≤ min (v (σ s).1) (v (σ s).2) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨le_rfl, le_rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hd' := (exec_part h hd s (by omega)).1
    obtain ⟨h3, h4⟩ := step_A5 hmono hc (h s (by omega)) hd'
    exact ⟨h3.trans h1, h2.trans h4⟩

theorem imb_eq (v : Finset G → ℝ) (P : Finset G × Finset G) :
    imbalance v P = max (v P.1) (v P.2) - min (v P.1) (v P.2) := by
  unfold imbalance
  rw [max_sub_min_eq_abs, abs_sub_comm]

theorem run_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} {P Q : Finset G × Finset G}
    (h : ModPRRun v σ len P Q) (hd : Disjoint P.1 P.2) :
    max (v Q.1) (v Q.2) ≤ max (v P.1) (v P.2) ∧ min (v P.1) (v P.2) ≤ min (v Q.1) (v Q.2) ∧
      imbalance v Q ≤ imbalance v P := by
  obtain ⟨h0, hl, hex, _⟩ := h
  subst h0; subst hl
  obtain ⟨a, b⟩ := exec_A5 hmono hc hex hd len le_rfl
  refine ⟨a, b, ?_⟩
  rw [imb_eq, imb_eq]; linarith

theorem A4_pair {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G × Finset G}
    (hA : Disjoint A.1 A.2) (hB : Disjoint B.1 B.2) (hsame : A.1 ∪ A.2 = B.1 ∪ B.2)
    (h : imbalance v B ≤ imbalance v A) :
    min (v A.1) (v A.2) ≤ min (v B.1) (v B.2) ∧ max (v B.1) (v B.2) ≤ max (v A.1) (v A.2) :=
  (lemmaA4_core hc A.1 A.2 B.1 B.2 hA hB hsame).2 h

theorem pair_minmax (v : Finset G → ℝ) {a b : Finset G} {P : Finset G × Finset G}
    (h : (a, b) = P ∨ (b, a) = P) :
    min (v a) (v b) = min (v P.1) (v P.2) ∧ max (v a) (v b) = max (v P.1) (v P.2) := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨min_comm _ _, max_comm _ _⟩

theorem pair_efx (v : Finset G → ℝ) {a b : Finset G} {P : Finset G × Finset G}
    (h : (a, b) = P ∨ (b, a) = P) (he : EFXFeasiblePair v P.1 P.2) : EFXFeasiblePair v a b := by
  rcases h with rfl | rfl
  · exact he
  · exact ⟨he.2, he.1⟩

end ModPRBasics

section A6
variable {G : Type*} [DecidableEq G]

def A6Inv (vi vj : Finset G → ℝ) (E : Finset G) (Z Y : Finset G × Finset G) : Prop :=
  (Disjoint Y.1 Y.2 ∧ Y.1 ∪ Y.2 = E) ∧ (Disjoint Z.1 Z.2 ∧ Z.1 ∪ Z.2 = E) ∧
    EFXFeasiblePair vj Y.1 Y.2 ∧ EFXFeasiblePair vi Z.1 Z.2 ∧ imbalance vj Y ≤ imbalance vj Z

theorem A6_of_runs {vi vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {E : Finset G} {Z Y : Finset G × Finset G} (hZ : Disjoint Z.1 Z.2 ∧ Z.1 ∪ Z.2 = E)
    (hZe : EFXFeasiblePair vi Z.1 Z.2) {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hrun : ModPRRun vj σ len Z Y) : A6Inv vi vj E Z Y := by
  obtain ⟨d, u⟩ := run_part hrun hZ.1
  refine ⟨⟨d, u.trans hZ.2⟩, hZ, hrun.2.2.2, hZe, (run_A5 hmj hcj hrun hZ.1).2.2⟩

theorem A6_core {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) : ∀ t, 1 ≤ t → t ≤ T.k + 1 → A6Inv vi vj E (T.Z t) (T.Y t) := by
  obtain ⟨hz1, hy1, hz, hy, h0, hfin⟩ := hT
  have hE : Disjoint (E, (∅ : Finset G)).1 (E, (∅ : Finset G)).2 := by simp
  have base : A6Inv vi vj E (T.Z 1) (T.Y 1) := by
    obtain ⟨d, u⟩ := run_part hz1 hE
    exact A6_of_runs hmj hcj ⟨d, by simpa using u⟩ hz1.2.2.2 hy1
  -- Z (t+1) from Y t
  have zstep : ∀ t, 1 ≤ t → t ≤ T.k → A6Inv vi vj E (T.Z t) (T.Y t) →
      Disjoint (T.Z (t+1)).1 (T.Z (t+1)).2 ∧ (T.Z (t+1)).1 ∪ (T.Z (t+1)).2 = E := by
    intro t h1 h2 hinv
    obtain ⟨_, hr⟩ := hz t h1 h2
    obtain ⟨d, u⟩ := run_part hr hinv.1.1
    exact ⟨d, u.trans hinv.1.2⟩
  have upto : ∀ r, r + 1 ≤ max T.k 1 → A6Inv vi vj E (T.Z (r+1)) (T.Y (r+1)) := by
    intro r
    induction r with
    | zero => intro _; exact base
    | succ r ih =>
      intro hr
      have hk : r + 2 ≤ T.k := by
        rcases le_total T.k 1 with h | h
        · rw [max_eq_right h] at hr; omega
        · rw [max_eq_left h] at hr; omega
      have hinv := ih (by omega)
      have hZ := zstep (r+1) (by omega) (by omega) hinv
      obtain ⟨_, hr2⟩ := hy (r+1) (by omega) (by omega)
      exact A6_of_runs hmj hcj hZ (hz (r+1) (by omega) (by omega)).2.2.2.2 hr2
  intro t h1 h2
  by_cases ht : t ≤ max T.k 1
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    exact upto r ht
  · have hk1 : 1 ≤ T.k := by
      by_contra hk; have hk := lt_of_not_ge hk
      have : max T.k 1 = 1 := max_eq_right (by omega)
      omega
    have htk : t = T.k + 1 := by
      have : max T.k 1 = T.k := max_eq_left hk1
      omega
    subst htk
    have hinvk := upto (T.k - 1) (by rw [max_eq_left hk1]; omega)
    rw [show T.k - 1 + 1 = T.k by omega] at hinvk
    have hZ := zstep T.k hk1 le_rfl hinvk
    have hZe : EFXFeasiblePair vi (T.Z (T.k+1)).1 (T.Z (T.k+1)).2 := (hz T.k hk1 le_rfl).2.2.2.2
    rcases hfin hk1 with ⟨himb, hYe⟩ | ⟨_, hr, _⟩
    · rw [hYe]
      exact ⟨hinvk.1, hZ, hinvk.2.2.1, hZe, himb⟩
    · exact A6_of_runs hmj hcj hZ hZe hr

/-- the termination inequality for agent `i` -/
theorem A7_term {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) : imbalance vi (T.Z (T.k+1)) ≤ imbalance vi (T.Y (T.k+1)) := by
  have hA6 := A6_core hmi hci hmj hcj hT
  obtain ⟨_, _, hz, _, h0, hfin⟩ := hT
  rcases Nat.eq_zero_or_pos T.k with hk | hk
  · rw [hk]; exact le_of_not_gt (h0 hk)
  · rcases hfin hk with ⟨_, hYe⟩ | ⟨_, _, hn⟩
    · rw [hYe]
      have hinv := hA6 T.k hk (by omega)
      exact (run_A5 hmi hci (hz T.k hk le_rfl).2 hinv.1.1).2.2
    · exact le_of_not_gt hn

theorem A7_core {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) (aij bij aji bji : Finset G) (hout : Alg5Output vi vj T aij bij aji bji) :
    EFXFeasiblePair vi aji bji ∧ EFXFeasiblePair vj aij bij ∧
    (max (vi aji) (vi bji) ≤ vi aij ∧ min (vi aji) (vi bji) ≤ max (vi aji) (vi bji) ∧
      vi bij ≤ min (vi aji) (vi bji)) ∧
    (max (vj aij) (vj bij) ≤ vj aji ∧ min (vj aij) (vj bij) ≤ max (vj aij) (vj bij) ∧
      vj bji ≤ min (vj aij) (vj bij)) := by
  have hinv := A6_core hmi hci hmj hcj hT (T.k+1) (by omega) le_rfl
  have hterm := A7_term hmi hci hmj hcj hT
  obtain ⟨hY, hbi, hZ, hbj⟩ := hout
  obtain ⟨⟨dY, uY⟩, ⟨dZ, uZ⟩, eY, eZ, imbj⟩ := hinv
  have hsame : (T.Y (T.k+1)).1 ∪ (T.Y (T.k+1)).2 = (T.Z (T.k+1)).1 ∪ (T.Z (T.k+1)).2 :=
    uY.trans uZ.symm
  -- agent i : Y spread more
  obtain ⟨mi, Mi⟩ := A4_pair (v := vi) hci dY dZ hsame hterm
  -- agent j : Z spread more
  obtain ⟨mj, Mj⟩ := A4_pair (v := vj) hcj dZ dY hsame.symm imbj
  obtain ⟨yi1, yi2⟩ := pair_minmax vi hY
  obtain ⟨zi1, zi2⟩ := pair_minmax vi hZ
  obtain ⟨yj1, yj2⟩ := pair_minmax vj hY
  obtain ⟨zj1, zj2⟩ := pair_minmax vj hZ
  rw [max_eq_left hbi] at yi2
  rw [min_eq_right hbi] at yi1
  rw [max_eq_left hbj] at zj2
  rw [min_eq_right hbj] at zj1
  refine ⟨pair_efx vi hZ eZ, pair_efx vj hY eY, ⟨?_, min_le_max, ?_⟩, ⟨?_, min_le_max, ?_⟩⟩
  · rw [zi2, yi2]; exact Mi
  · rw [zi1, yi1]; exact mi
  · rw [yj2, zj2]; exact Mj
  · rw [yj1, zj1]; exact mj

end A6

section A8
variable {G : Type*} [DecidableEq G]

theorem imb_swap (v : Finset G → ℝ) (P : Finset G × Finset G) :
    imbalance v P.swap = imbalance v P := by
  unfold imbalance; exact abs_sub_comm _ _

/-- if no step of an execution moves a good into the first bundle, the execution only moves
goods out of the first bundle -/
theorem onedir_shape {vi : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hex : ModPRExec vi σ len)
    (hno : ∀ s, s < len → ∀ g ∈ (σ s).2, σ (s+1) ≠ (insert g (σ s).1, (σ s).2.erase g)) :
    ∀ s, s ≤ len → ∃ S ⊆ (σ 0).1, σ s = ((σ 0).1 \ S, (σ 0).2 ∪ S) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ s ih =>
    intro hs
    obtain ⟨S, hS, he⟩ := ih (by omega)
    rcases step_data (hex s (by omega)) with ⟨g, hg, _, hq⟩ | ⟨g, hg, _, hq⟩
    · exact absurd hq (hno s (by omega) g hg)
    · rw [he] at hg hq
      have hg' := Finset.mem_sdiff.mp hg
      refine ⟨insert g S, Finset.insert_subset hg'.1 hS, ?_⟩
      rw [hq, Finset.sdiff_insert, Finset.union_insert]

theorem onedir_imb {vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {Y : Finset G × Finset G} (hd : Disjoint Y.1 Y.2) (hefx : EFXFeasiblePair vj Y.1 Y.2)
    {S : Finset G} (hS : S ⊆ Y.1) :
    imbalance vj Y ≤ imbalance vj (Y.1 \ S, Y.2 ∪ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  have h1 : vj (Y.1 \ S) ≤ vj Y.2 := by
    have hne := hefx.2
    simp only [StronglyEnviesBundle, not_exists, not_and, not_lt] at hne
    refine le_trans (hmj _ _ ?_) (hne g (hS hg))
    intro z hz
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hg), hz.1⟩
  have h2 : vj Y.1 ≤ vj (Y.2 ∪ S) := by
    have := canc_union hcj h1 S (by
      rw [Finset.disjoint_left]; intro z hz hz'
      rcases Finset.mem_union.mp hz' with h | h
      · exact (Finset.mem_sdiff.mp h).2 hz
      · exact Finset.disjoint_left.mp hd (hS hz) h)
    rwa [Finset.sdiff_union_of_subset hS] at this
  have h3 : vj Y.2 ≤ vj (Y.2 ∪ S) := hmj _ _ Finset.subset_union_left
  have h4 : vj (Y.1 \ S) ≤ vj Y.1 := hmj _ _ Finset.sdiff_subset
  rw [imb_eq, imb_eq]
  simp only
  have a : max (vj (Y.1 \ S)) (vj (Y.2 ∪ S)) = vj (Y.2 ∪ S) := max_eq_right (h1.trans h3)
  have b : min (vj (Y.1 \ S)) (vj (Y.2 ∪ S)) = vj (Y.1 \ S) := min_eq_left (h1.trans h3)
  rw [a, b]
  have c : max (vj Y.1) (vj Y.2) ≤ vj (Y.2 ∪ S) := max_le h2 h3
  have d : vj (Y.1 \ S) ≤ min (vj Y.1) (vj Y.2) := le_min h4 h1
  linarith

/-- Lemma A.8 core: if `PR(Y, v_i)` strictly lowers the `j`-imbalance of an EFX-feasible pair
for `v_j`, it transfers goods in both directions. -/
theorem A8_core {vi vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} {Y Z : Finset G × Finset G}
    (hrun : ModPRRun vi σ len Y Z) (hd : Disjoint Y.1 Y.2) (hefx : EFXFeasiblePair vj Y.1 Y.2)
    (hlt : imbalance vj Z < imbalance vj Y) :
    (∃ s, s < len ∧ ∃ g ∈ (σ s).2, σ (s + 1) = (insert g (σ s).1, (σ s).2.erase g)) ∧
    (∃ s, s < len ∧ ∃ g ∈ (σ s).1, σ (s + 1) = ((σ s).1.erase g, insert g (σ s).2)) := by
  obtain ⟨h0, hl, hex, _⟩ := hrun
  constructor
  · by_contra hc
    have hno : ∀ s, s < len → ∀ g ∈ (σ s).2, σ (s+1) ≠ (insert g (σ s).1, (σ s).2.erase g) :=
      fun s hs g hg he => hc ⟨s, hs, g, hg, he⟩
    obtain ⟨S, hS, he⟩ := onedir_shape hex hno len le_rfl
    rw [hl, h0] at he
    rw [h0] at hS
    have := onedir_imb hmj hcj hd hefx hS
    rw [← he] at this
    linarith
  · by_contra hc
    let τ : ℕ → Finset G × Finset G := fun s => (σ s).swap
    have hexτ : ModPRExec vi τ len := exec_swap hex
    have hno : ∀ s, s < len → ∀ g ∈ (τ s).2, τ (s+1) ≠ (insert g (τ s).1, (τ s).2.erase g) := by
      intro s hs g hg he
      apply hc
      refine ⟨s, hs, g, hg, ?_⟩
      have : (τ (s+1)).swap = (insert g (τ s).1, (τ s).2.erase g).swap := by rw [he]
      simpa [τ] using this
    obtain ⟨S, hS, he⟩ := onedir_shape hexτ hno len le_rfl
    have hτ0 : τ 0 = Y.swap := by simp [τ, h0]
    have hτl : τ len = Z.swap := by simp [τ, hl]
    rw [hτl, hτ0] at he
    rw [hτ0] at hS
    have := onedir_imb hmj hcj hd.symm ⟨hefx.2, hefx.1⟩ hS
    rw [← he, imb_swap, imb_swap] at this
    linarith

end A8

section A9
variable {G : Type*} [DecidableEq G]

theorem canc_diff {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G} (h : v A < v B) :
    v (A \ B) < v (B \ A) := by
  refine canc_strict hc (U := A ∩ B) ?_ ?_
  · rw [Finset.disjoint_left]; intro z hz hz'
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hz hz'
    tauto
  · rwa [Finset.sdiff_union_inter, Finset.inter_comm, Finset.sdiff_union_inter]

theorem uncanc_diff {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G}
    (h : v (A \ B) ≤ v (B \ A)) : v A ≤ v B := by
  have := canc_union hc h (A ∩ B) (by
    rw [Finset.disjoint_left]; intro z hz hz'
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hz hz'
    tauto)
  rwa [Finset.sdiff_union_inter, Finset.inter_comm, Finset.sdiff_union_inter] at this

theorem A9_CD {v : Finset G → ℝ} (hc : IsCancelable v) {S₁ T₁ : Finset G} {x y : G}
    (hx : x ∈ S₁) (hy : y ∈ T₁) (hxy : v (T₁.erase y) < v (S₁.erase x)) (hyx : v {y} ≤ v {x}) :
    v (T₁ \ S₁) ≤ v (S₁ \ T₁) := by
  have hd := canc_diff hc hxy
  by_cases hxT : x ∈ T₁ <;> by_cases hyS : y ∈ S₁
  · -- x, y ∈ I
    by_cases hxy' : x = y
    · subst hxy'
      have e1 : T₁.erase x \ S₁.erase x = T₁ \ S₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hz : z = x
        · subst hz; simp_all
        · simp [hz]
      have e2 : S₁.erase x \ T₁.erase x = S₁ \ T₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hz : z = x
        · subst hz; simp_all
        · simp [hz]
      rw [e1, e2] at hd; exact hd.le
    · have e1 : T₁.erase y \ S₁.erase x = insert x (T₁ \ S₁) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hz : z = x
        · subst hz; simp_all
        · by_cases hz' : z = y
          · subst hz'; simp_all
          · simp [hz, hz']
      have hne : y ≠ x := fun h => hxy' h.symm
      have e2 : S₁.erase x \ T₁.erase y = insert y (S₁ \ T₁) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hz : z = y
        · subst hz; simp_all
        · by_cases hz' : z = x
          · subst hz'; simp_all
          · simp [hz, hz']
      rw [e1, e2] at hd
      have h2 : v (insert y (S₁ \ T₁)) ≤ v (insert x (S₁ \ T₁)) :=
        exch hc hyx (by simp [hy]) (by simp [hxT])
      have h3 := lt_of_lt_of_le hd h2
      have hxn : x ∉ (S₁ \ T₁) ∪ (T₁ \ S₁) := by simp [hx, hxT]
      exact (hc (S₁ \ T₁) (T₁ \ S₁) x hxn h3).le
  · -- x ∈ I, y ∈ C
    have e1 : T₁.erase y \ S₁.erase x = insert x ((T₁ \ S₁).erase y) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hz : z = x
      · subst hz; simp_all; rintro rfl; exact hyS hx
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = S₁ \ T₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hyC : y ∈ T₁ \ S₁ := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
    have h2 : v (insert y ((T₁ \ S₁).erase y)) ≤ v (insert x ((T₁ \ S₁).erase y)) :=
      exch hc hyx (by simp) (by simp [hx])
    rw [Finset.insert_erase hyC] at h2
    exact (lt_of_le_of_lt h2 hd).le
  · -- x ∈ D, y ∈ I
    have e1 : T₁.erase y \ S₁.erase x = T₁ \ S₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = insert y ((S₁ \ T₁).erase x) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hz : z = y
      · subst hz; simp_all; rintro rfl; exact hxT hy
      · by_cases hz' : z = x
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hxD : x ∈ S₁ \ T₁ := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    have h2 : v (insert y ((S₁ \ T₁).erase x)) ≤ v (insert x ((S₁ \ T₁).erase x)) :=
      exch hc hyx (by simp [hy]) (by simp)
    rw [Finset.insert_erase hxD] at h2
    exact (lt_of_lt_of_le hd h2).le
  · -- x ∈ D, y ∈ C
    have e1 : T₁.erase y \ S₁.erase x = (T₁ \ S₁).erase y := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = (S₁ \ T₁).erase x := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = y
      · subst hz; simp_all
      · by_cases hz' : z = x
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hxD : x ∈ S₁ \ T₁ := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    have hyC : y ∈ T₁ \ S₁ := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
    have o1 := canc_union hc hd.le {y} (by rw [Finset.disjoint_singleton_left]; simp [hy])
    have o2 := canc_union hc hyx ((S₁ \ T₁).erase x) (by
      rw [Finset.disjoint_left]; intro z hz hz'
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_sdiff] at hz hz'
      rcases hz' with rfl | rfl <;> tauto)
    rw [Finset.union_comm {y}, Finset.union_comm {x}] at o2
    have e5 : (T₁ \ S₁).erase y ∪ {y} = T₁ \ S₁ := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hyC]
    have e6 : (S₁ \ T₁).erase x ∪ {x} = S₁ \ T₁ := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hxD]
    rw [e5] at o1
    rw [e6] at o2
    exact o1.trans o2

theorem A9_core {v : Finset G → ℝ} (hc : IsCancelable v) (S₁ S₂ T₁ T₂ : Finset G)
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (hsame : S₁ ∪ S₂ = T₁ ∪ T₂)
    (h1 : v S₁ ≤ v T₁) (h2 : v S₂ ≤ v S₁) (h3 : v T₂ ≤ v S₂)
    (hbal : |v S₁ - v S₂| < |v T₁ - v T₂|) (x y : G) (hx : x ∈ S₁) (hy : y ∈ T₁)
    (hxy : v (T₁.erase y) < v (S₁.erase x)) : v {x} < v {y} := by
  by_contra hcon
  have hyx := le_of_not_gt hcon
  have hCD := A9_CD hc hx hy hxy hyx
  have hmem : ∀ z, z ∈ S₁ ∨ z ∈ S₂ ↔ z ∈ T₁ ∨ z ∈ T₂ := by
    intro z; rw [← Finset.mem_union, ← Finset.mem_union, hsame]
  have dS := Finset.disjoint_left.mp hS
  have dT := Finset.disjoint_left.mp hT
  have e1 : S₂ \ T₂ = T₁ \ S₁ := by
    ext z; simp only [Finset.mem_sdiff]
    have := hmem z; have := @dS z; have := @dT z; tauto
  have e2 : T₂ \ S₂ = S₁ \ T₁ := by
    ext z; simp only [Finset.mem_sdiff]
    have := hmem z; have := @dS z; have := @dT z; tauto
  have k1 : v T₁ ≤ v S₁ := uncanc_diff hc hCD
  have k2 : v S₂ ≤ v T₂ := uncanc_diff hc (by rw [e1, e2]; exact hCD)
  have q1 : v S₁ = v T₁ := le_antisymm h1 k1
  have q2 : v S₂ = v T₂ := le_antisymm k2 h3
  rw [q1, q2] at hbal
  exact lt_irrefl _ hbal

end A9

section Pivot
variable {G : Type*} [DecidableEq G]

def Into1 (σ : ℕ → Finset G × Finset G) (s : ℕ) : Prop :=
  ∃ g ∈ (σ s).2, σ (s+1) = (insert g (σ s).1, (σ s).2.erase g)

def Into2 (σ : ℕ → Finset G × Finset G) (s : ℕ) : Prop :=
  ∃ g ∈ (σ s).1, σ (s+1) = ((σ s).1.erase g, insert g (σ s).2)

def Moved (σ : ℕ → Finset G × Finset G) (s : ℕ) (g : G) : Prop :=
  (g ∈ (σ s).2 ∧ σ (s+1) = (insert g (σ s).1, (σ s).2.erase g)) ∨
  (g ∈ (σ s).1 ∧ σ (s+1) = ((σ s).1.erase g, insert g (σ s).2))

def FlipAt (σ : ℕ → Finset G × Finset G) (s : ℕ) (x : G) : Prop :=
  ((x ∈ (σ s).2 ∧ σ (s+1) = (insert x (σ s).1, (σ s).2.erase x)) ∧ Into2 σ (s+1)) ∨
  ((x ∈ (σ s).1 ∧ σ (s+1) = ((σ s).1.erase x, insert x (σ s).2)) ∧ Into1 σ (s+1))

def PivInv (v : Finset G → ℝ) (x : G) (P : Finset G × Finset G) : Prop :=
  x ∈ P.1 ∧ v (P.1.erase x) < v P.2 ∧ ∀ y ∈ P.2, v {x} ≤ v {y} → v (P.2.erase y) < v P.1

def swapσ (σ : ℕ → Finset G × Finset G) : ℕ → Finset G × Finset G := fun s => (σ s).swap

theorem moved_swap {σ : ℕ → Finset G × Finset G} {s : ℕ} {g : G} :
    Moved (swapσ σ) s g ↔ Moved σ s g := by
  simp only [Moved, swapσ, Prod.fst_swap, Prod.snd_swap, Prod.swap_eq_iff_eq_swap,
    Prod.swap_prod_mk]
  tauto

theorem into1_swap {σ : ℕ → Finset G × Finset G} {s : ℕ} : Into1 (swapσ σ) s ↔ Into2 σ s := by
  simp only [Into1, Into2, swapσ, Prod.fst_swap, Prod.snd_swap, Prod.swap_eq_iff_eq_swap,
    Prod.swap_prod_mk]

theorem into2_swap {σ : ℕ → Finset G × Finset G} {s : ℕ} : Into2 (swapσ σ) s ↔ Into1 σ s := by
  simp only [Into1, Into2, swapσ, Prod.fst_swap, Prod.snd_swap, Prod.swap_eq_iff_eq_swap,
    Prod.swap_prod_mk]

theorem flip_swap {σ : ℕ → Finset G × Finset G} {s : ℕ} {x : G} :
    FlipAt (swapσ σ) s x ↔ FlipAt σ s x := by
  unfold FlipAt
  rw [into1_swap, into2_swap]
  simp only [swapσ, Prod.fst_swap, Prod.snd_swap, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]
  tauto

theorem step_into {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {s : ℕ}
    (h : ModPRStep v (σ s) (σ (s+1))) : Into1 σ s ∨ Into2 σ s := by
  rcases step_data h with ⟨g, hg, _, he⟩ | ⟨g, hg, _, he⟩
  · exact Or.inl ⟨g, hg, he⟩
  · exact Or.inr ⟨g, hg, he⟩

theorem cond1 {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P')
    (hd : Disjoint P.1 P.2) {g : G} (hg : g ∈ P.2) (he : P' = (insert g P.1, P.2.erase g)) :
    v P.1 < v (P.2.erase g) := by
  rcases step_data h with ⟨g', hg', hlt, he'⟩ | ⟨g', hg', hlt, he'⟩
  · rw [he] at he'
    have h1 : insert g P.1 = insert g' P.1 := congrArg Prod.fst he'
    have hm : g ∈ insert g' P.1 := by rw [← h1]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h2 | h2
    · subst h2; exact hlt
    · exact absurd hg (Finset.disjoint_left.mp hd h2)
  · rw [he] at he'
    have h1 : insert g P.1 = P.1.erase g' := congrArg Prod.fst he'
    have hm : g ∈ P.1.erase g' := by rw [← h1]; exact Finset.mem_insert_self _ _
    exact absurd hg (Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hm))

theorem cond2 {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P')
    (hd : Disjoint P.1 P.2) {g : G} (hg : g ∈ P.1) (he : P' = (P.1.erase g, insert g P.2)) :
    v P.2 < v (P.1.erase g) := by
  rcases step_data h with ⟨g', hg', hlt, he'⟩ | ⟨g', hg', hlt, he'⟩
  · rw [he] at he'
    have h1 : insert g P.2 = P.2.erase g' := congrArg Prod.snd he'
    have hm : g ∈ P.2.erase g' := by rw [← h1]; exact Finset.mem_insert_self _ _
    exact absurd (Finset.mem_of_mem_erase hm) (Finset.disjoint_left.mp hd hg)
  · rw [he] at he'
    have h1 : insert g P.2 = insert g' P.2 := congrArg Prod.snd he'
    have hm : g ∈ insert g' P.2 := by rw [← h1]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h2 | h2
    · subst h2; exact hlt
    · exact absurd h2 (Finset.disjoint_left.mp hd hg)

theorem pivinv_step {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {x : G} {P P' : Finset G × Finset G} (hd : Disjoint P.1 P.2) (hI : PivInv v x P)
    (hs : ModPRStep v P P') :
    PivInv v x P' ∧ ∀ g, ((g ∈ P.2 ∧ P' = (insert g P.1, P.2.erase g)) ∨
      (g ∈ P.1 ∧ P' = (P.1.erase g, insert g P.2))) → v {g} < v {x} := by
  obtain ⟨hxA, hJ, hK⟩ := hI
  have key1 : ∀ g, g ∈ P.2 → P' = (insert g P.1, P.2.erase g) → v {g} < v {x} := by
    intro g hg he
    have hlt := cond1 hs hd hg he
    by_contra hcon
    have := hK g hg (le_of_not_gt hcon)
    linarith
  have key2 : ∀ g, g ∈ P.1 → P' = (P.1.erase g, insert g P.2) → v {g} < v {x} := by
    intro g hg he
    have hlt := cond2 hs hd hg he
    by_contra hcon
    have := exch_erase hc (le_of_not_gt hcon) hxA hg
    linarith
  refine ⟨?_, fun g hg => hg.elim (fun h => key1 g h.1 h.2) (fun h => key2 g h.1 h.2)⟩
  rcases step_data hs with ⟨g, hg, hlt, he⟩ | ⟨g, hg, hlt, he⟩
  · have hgx := key1 g hg he
    have hgnx : g ≠ x := fun h => by rw [h] at hgx; exact lt_irrefl _ hgx
    subst he
    refine ⟨Finset.mem_insert_of_mem hxA, ?_, ?_⟩
    · show v ((insert g P.1).erase x) < v (P.2.erase g)
      rw [Finset.erase_insert_of_ne hgnx]
      have hxnot : x ∉ P.1.erase x := by simp
      have hgnot : g ∉ P.1.erase x := fun h =>
        Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase h) hg
      have h1 : v (insert g (P.1.erase x)) ≤ v (insert x (P.1.erase x)) :=
        exch hc hgx.le hgnot hxnot
      rw [Finset.insert_erase hxA] at h1
      exact lt_of_le_of_lt h1 hlt
    · intro y hy hxy
      have hy' : y ∈ P.2 := Finset.mem_of_mem_erase hy
      show v ((P.2.erase g).erase y) < v (insert g P.1)
      calc v ((P.2.erase g).erase y) ≤ v (P.2.erase y) :=
            hmono _ _ (by rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _)
        _ < v P.1 := hK y hy' hxy
        _ ≤ v (insert g P.1) := hmono _ _ (Finset.subset_insert _ _)
  · have hgx := key2 g hg he
    have hgnx : g ≠ x := fun h => by rw [h] at hgx; exact lt_irrefl _ hgx
    subst he
    refine ⟨Finset.mem_erase.mpr ⟨hgnx.symm, hxA⟩, ?_, ?_⟩
    · show v ((P.1.erase g).erase x) < v (insert g P.2)
      calc v ((P.1.erase g).erase x) ≤ v (P.1.erase x) :=
            hmono _ _ (by rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _)
        _ < v P.2 := hJ
        _ ≤ v (insert g P.2) := hmono _ _ (Finset.subset_insert _ _)
    · intro y hy hxy
      show v ((insert g P.2).erase y) < v (P.1.erase g)
      have hyg : y ≠ g := fun h => by rw [h] at hxy; linarith
      have hy' : y ∈ P.2 := (Finset.mem_insert.mp hy).resolve_left hyg
      rw [Finset.erase_insert_of_ne hyg.symm]
      have hgnot : g ∉ P.2.erase y := fun h =>
        Finset.disjoint_left.mp hd hg (Finset.mem_of_mem_erase h)
      have h1 : v (insert g (P.2.erase y)) ≤ v (insert y (P.2.erase y)) :=
        exch hc (hgx.le.trans hxy) hgnot (by simp)
      rw [Finset.insert_erase hy'] at h1
      exact lt_of_le_of_lt h1 hlt

theorem pivinv_init {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    {P : Finset G × Finset G} (hd : Disjoint P.1 P.2) {x : G} (hx : x ∈ P.2)
    (hlt : v P.1 < v (P.2.erase x)) (hstrict : v (P.2.erase x) < v (insert x P.1)) :
    PivInv v x (insert x P.1, P.2.erase x) := by
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · show v ((insert x P.1).erase x) < v (P.2.erase x)
    rw [Finset.erase_insert (fun h => Finset.disjoint_left.mp hd h hx)]
    exact hlt
  · intro y _ _
    exact lt_of_le_of_lt (hmono _ _ (Finset.erase_subset _ _)) hstrict

theorem pivot_exec {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) {s : ℕ} {x : G} (hs : s < len)
    (hI : PivInv v x (σ (s+1))) :
    (∀ u, s < u → u ≤ len → x ∈ (σ u).1) ∧
    (∀ u, s < u → u < len → ∀ g, Moved σ u g → v {g} < v {x}) := by
  have inv : ∀ u, s < u → u ≤ len → PivInv v x (σ u) := by
    intro u
    induction u with
    | zero => intro h; omega
    | succ u ih =>
      intro h1 h2
      by_cases hus : u = s
      · subst hus; exact hI
      · have hI' := ih (by omega) (by omega)
        exact (pivinv_step hmono hc (exec_part hex hd0 u (by omega)).1 hI' (hex u (by omega))).1
  refine ⟨fun u h1 h2 => (inv u h1 h2).1, ?_⟩
  intro u h1 h2 g hg
  exact (pivinv_step hmono hc (exec_part hex hd0 u (by omega)).1 (inv u h1 (by omega))
    (hex u h2)).2 g hg

theorem exec_swap' {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) : ModPRExec v (swapσ σ) len := exec_swap h

/-- a flip in orientation 1 yields the pivot invariant -/
theorem flip1_inv {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) {s : ℕ} {x : G} (hs : s + 1 < len)
    (hx : x ∈ (σ s).2) (he : σ (s+1) = (insert x (σ s).1, (σ s).2.erase x))
    (hn : Into2 σ (s+1)) : PivInv v x (σ (s+1)) := by
  have hd := (exec_part hex hd0 s (by omega)).1
  have hd1 := (exec_part hex hd0 (s+1) (by omega)).1
  have hlt := cond1 (hex s (by omega)) hd hx he
  obtain ⟨g', hg', he'⟩ := hn
  have hlt' := cond2 (hex (s+1) (by omega)) hd1 hg' he'
  have hstr : v (σ (s+1)).2 < v (σ (s+1)).1 :=
    lt_of_lt_of_le hlt' (hmono _ _ (Finset.erase_subset _ _))
  rw [he] at hstr ⊢
  exact pivinv_init hmono hd hx hlt hstr

theorem pivot_flip {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) {s : ℕ} {x : G} (hs : s + 1 < len)
    (hf : FlipAt σ s x) : ∀ u, s < u → u < len → ∀ g, Moved σ u g → v {g} < v {x} := by
  rcases hf with ⟨⟨hx, he⟩, hn⟩ | ⟨⟨hx, he⟩, hn⟩
  · exact (pivot_exec hmono hc hex hd0 (by omega) (flip1_inv hmono hex hd0 hs hx he hn)).2
  · have hexτ := exec_swap' hex
    have hd0τ : Disjoint (swapσ σ 0).1 (swapσ σ 0).2 := hd0.symm
    have hxτ : x ∈ (swapσ σ s).2 := hx
    have heτ : swapσ σ (s+1) = (insert x (swapσ σ s).1, (swapσ σ s).2.erase x) := by
      simp only [swapσ, he, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
    have hnτ : Into2 (swapσ σ) (s+1) := into2_swap.mpr hn
    have := (pivot_exec hmono hc hexτ hd0τ (by omega)
      (flip1_inv hmono hexτ hd0τ hs hxτ heτ hnτ)).2
    intro u h1 h2 g hg
    exact this u h1 h2 g (moved_swap.mpr hg)

theorem flip_moved {σ : ℕ → Finset G × Finset G} {s : ℕ} {x : G} (hf : FlipAt σ s x) :
    Moved σ s x := by
  rcases hf with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem window1 {v : Finset G → ℝ} [Fintype G] {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hex : ModPRExec v σ len) (u : ℕ) (hu : u + Fintype.card G < len)
    (hno : ∀ s x, u ≤ s → s < u + Fintype.card G → ¬ FlipAt σ s x) (h1 : Into1 σ u) : False := by
  have claim : ∀ r, r ≤ Fintype.card G →
      Into1 σ (u + r) ∧ (σ (u + r + 1)).2.card + (r + 1) ≤ (σ u).2.card := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨h1, ?_⟩
      obtain ⟨g, hg, he⟩ := h1
      simp only [Nat.add_zero, he]
      rw [Finset.card_erase_add_one hg]
    | succ r ih =>
      intro hr
      obtain ⟨hi, hc⟩ := ih (by omega)
      have hst := hex (u + r + 1) (by omega)
      rcases step_into hst with h | h
      · refine ⟨h, ?_⟩
        obtain ⟨g, hg, he⟩ := h
        rw [show u + (r + 1) + 1 = u + r + 1 + 1 by omega, he]
        simp only
        have := Finset.card_erase_add_one hg
        omega
      · exfalso
        obtain ⟨g, hg, he⟩ := hi
        exact hno (u + r) g (by omega) (by omega) (Or.inl ⟨⟨hg, he⟩, h⟩)
  have := (claim (Fintype.card G) le_rfl).2
  have := Finset.card_le_univ (σ u).2
  omega

theorem window {v : Finset G → ℝ} [Fintype G] {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hex : ModPRExec v σ len) (u : ℕ) (hu : u + Fintype.card G < len) :
    ∃ s x, u ≤ s ∧ s < u + Fintype.card G ∧ FlipAt σ s x := by
  by_contra hno
  have hno' : ∀ s x, u ≤ s → s < u + Fintype.card G → ¬ FlipAt σ s x :=
    fun s x h1 h2 hf => hno ⟨s, x, h1, h2, hf⟩
  rcases step_into (hex u (by omega)) with h | h
  · exact window1 hex u hu hno' h
  · refine window1 (exec_swap' hex) u hu ?_ (into1_swap.mpr h)
    intro s x h1 h2 hf
    exact hno' s x h1 h2 (flip_swap.mp hf)

theorem exec_bound {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    [Fintype G] {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) :
    len < (Fintype.card G + 1) * (Fintype.card G + 1) := by
  set N := Fintype.card G with hN
  by_contra hlen
  have hlen' : (N + 1) * (N + 1) ≤ len := le_of_not_gt hlen
  have hw : ∀ k : Fin (N + 1), ∃ s x, k.val * (N + 1) ≤ s ∧ s < k.val * (N + 1) + N ∧
      FlipAt σ s x := by
    intro k
    have hk : k.val * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp k.2)
    have e : (N + 1) * (N + 1) = N * (N + 1) + N + 1 := by ring
    exact window hex (k.val * (N + 1)) (by omega)
  choose s x hs using hw
  have hinj : Function.Injective x := by
    intro k k' heq
    by_contra hne
    have key : ∀ a b : Fin (N + 1), a.val < b.val → v {x b} < v {x a} := by
      intro a b hab
      have h1 : (a.val + 1) * (N + 1) ≤ b.val * (N + 1) := Nat.mul_le_mul_right _ hab
      have e2 : (a.val + 1) * (N + 1) = a.val * (N + 1) + N + 1 := by ring
      have hb : b.val * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp b.2)
      have e : (N + 1) * (N + 1) = N * (N + 1) + N + 1 := by ring
      obtain ⟨ha1, ha2, haf⟩ := hs a
      obtain ⟨hb1, hb2, hbf⟩ := hs b
      exact pivot_flip hmono hc hex hd0 (by omega) haf (s b) (by omega) (by omega) (x b)
        (flip_moved hbf)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := key k k' h; rw [heq] at this; exact lt_irrefl _ this
    · have := key k' k h; rw [heq] at this; exact lt_irrefl _ this
  have := Fintype.card_le_of_injective x hinj
  simp at this
  omega

end Pivot

section A10
variable {G : Type*} [DecidableEq G]

theorem into_excl {σ : ℕ → Finset G × Finset G} {s : ℕ} (hd : Disjoint (σ s).1 (σ s).2)
    (h1 : Into1 σ s) (h2 : Into2 σ s) : False := by
  obtain ⟨g, hg, he⟩ := h1
  obtain ⟨g', _, he'⟩ := h2
  rw [he] at he'
  have h : insert g (σ s).1 = (σ s).1.erase g' := congrArg Prod.fst he'
  have hm : g ∈ (σ s).1.erase g' := by rw [← h]; exact Finset.mem_insert_self _ _
  exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hm) hg

theorem into2_iff {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hex : ModPRExec v σ len) (hd0 : Disjoint (σ 0).1 (σ 0).2) {q : ℕ} (hq : q < len) :
    Into2 σ q ↔ ¬ Into1 σ q := by
  constructor
  · intro h2 h1; exact into_excl (exec_part hex hd0 q hq.le).1 h1 h2
  · intro h; exact (step_into (hex q hq)).resolve_left h

theorem side_good {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) {s0 : ℕ} {x : G} (hs0 : s0 + 1 < len) (hf : FlipAt σ s0 x)
    (hbefore : ∀ q, q < s0 → (Into1 σ q ↔ Into1 σ s0)) (hp : ∃ p, p < len ∧ Into1 σ p) :
    ∃ x' ∈ (σ len).1, v {x'} ≤ v {x} := by
  classical
  let S := (Finset.range len).filter (fun p => Into1 σ p)
  have hSne : S.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := hp
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1, hp2⟩⟩
  set p := S.max' hSne with hpdef
  have hpS : p ∈ S := S.max'_mem hSne
  have hplen : p < len := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
  have hp1 : Into1 σ p := (Finset.mem_filter.mp hpS).2
  have hlast : ∀ q, p < q → q < len → ¬ Into1 σ q := by
    intro q hq1 hq2 hq
    have : q ≤ p := S.le_max' q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, hq⟩)
    omega
  obtain ⟨xp, hxp, hep⟩ := hp1
  -- p ≥ s0
  have hps0 : s0 ≤ p := by
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    have : Into1 σ s0 := (hbefore p hlt).mp ⟨xp, hxp, hep⟩
    exact hlast s0 hlt (by omega) this
  -- xp ends in the first bundle
  have hmem : xp ∈ (σ len).1 := by
    by_cases hpl : p + 1 = len
    · rw [← hpl, hep]; exact Finset.mem_insert_self _ _
    · have hn : Into2 σ (p+1) :=
        (into2_iff hex hd0 (by omega)).mpr (hlast (p+1) (by omega) (by omega))
      have hI := flip1_inv hmono hex hd0 (by omega) hxp hep hn
      exact (pivot_exec hmono hc hex hd0 hplen hI).1 len (by omega) le_rfl
  refine ⟨xp, hmem, ?_⟩
  rcases lt_or_eq_of_le hps0 with hlt | heq
  · exact (pivot_flip hmono hc hex hd0 hs0 hf p hlt hplen xp (Or.inl ⟨hxp, hep⟩)).le
  · have hep' := hep
    have hxp' := hxp
    rw [← heq] at hep' hxp'
    rcases hf with ⟨⟨hx, he⟩, _⟩ | ⟨⟨hx, he⟩, _⟩
    · rw [hep'] at he
      have h : insert xp (σ s0).1 = insert x (σ s0).1 := congrArg Prod.fst he
      have hm : xp ∈ insert x (σ s0).1 := by rw [← h]; exact Finset.mem_insert_self _ _
      have hd := (exec_part hex hd0 s0 (by omega)).1
      rcases Finset.mem_insert.mp hm with h2 | h2
      · rw [h2]
      · exact absurd hxp' (Finset.disjoint_left.mp hd h2)
    · exfalso
      exact into_excl (exec_part hex hd0 s0 (by omega)).1 ⟨xp, hxp', hep'⟩ ⟨x, hx, he⟩

theorem first_side {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hex : ModPRExec v σ len)
    (hd0 : Disjoint (σ 0).1 (σ 0).2) {s0 : ℕ} {x : G} (hs0 : s0 < len)
    (hall : ∀ q, q < s0 → Into2 σ q) (hx : x ∈ (σ s0).1)
    (he : σ (s0+1) = ((σ s0).1.erase x, insert x (σ s0).2)) :
    x ∈ (σ 0).1 ∧ v (σ 0).2 < v ((σ 0).1.erase x) := by
  have sub : ∀ q, q ≤ s0 → (σ q).1 ⊆ (σ 0).1 ∧ (σ 0).2 ⊆ (σ q).2 := by
    intro q
    induction q with
    | zero => intro _; exact ⟨subset_rfl, subset_rfl⟩
    | succ q ih =>
      intro hq
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨g, _, heq⟩ := hall q (by omega)
      rw [heq]
      exact ⟨(Finset.erase_subset _ _).trans h1, h2.trans (Finset.subset_insert _ _)⟩
  obtain ⟨h1, h2⟩ := sub s0 le_rfl
  have hd := (exec_part hex hd0 s0 hs0.le).1
  have hlt := cond2 (hex s0 hs0) hd hx he
  refine ⟨h1 hx, ?_⟩
  calc v (σ 0).2 ≤ v (σ s0).2 := hmono _ _ h2
    _ < v ((σ s0).1.erase x) := hlt
    _ ≤ v ((σ 0).1.erase x) := hmono _ _ (Finset.erase_subset_erase _ h1)

theorem eq2 {v : Finset G → ℝ} (hc : IsCancelable v) {S₁ S₂ : Finset G}
    {Z : Finset G × Finset G} (hS : Disjoint S₁ S₂) (hZ : Disjoint Z.1 Z.2)
    (hsame : Z.1 ∪ Z.2 = S₁ ∪ S₂) (hZe : EFXFeasiblePair v Z.1 Z.2)
    (hbal : |v S₁ - v S₂| < imbalance v Z) {x : G} (hx : x ∈ S₁)
    (hgap : v S₂ < v (S₁.erase x)) (hgt : v S₂ ≤ v S₁) :
    ∀ y ∈ heavier v Z, v {x} < v {y} := by
  obtain ⟨mn, mx⟩ := A4_pair (v := v) (A := Z) (B := (S₁, S₂)) hc hZ hS hsame
    (by unfold imbalance; exact hbal.le)
  simp only at mn mx
  rw [min_eq_right hgt] at mn
  rw [max_eq_left hgt] at mx
  have hne1 := hZe.1
  have hne2 := hZe.2
  simp only [StronglyEnviesBundle, not_exists, not_and, not_lt] at hne1 hne2
  intro y hy
  unfold heavier at hy
  unfold imbalance at hbal
  split_ifs at hy with h
  · rw [min_eq_right h] at mn
    rw [max_eq_left h] at mx
    refine A9_core hc S₁ S₂ Z.1 Z.2 hS hZ hsame.symm mx hgt mn ?_ x y hx hy ?_
    · rwa [abs_sub_comm (v Z.1)] at hbal ⊢
    · exact lt_of_le_of_lt ((hne2 y hy).trans mn) hgap
  · have h' : v Z.1 ≤ v Z.2 := (lt_of_not_ge h).le
    rw [min_eq_left h'] at mn
    rw [max_eq_right h'] at mx
    refine A9_core hc S₁ S₂ Z.2 Z.1 hS hZ.symm (by rw [Finset.union_comm Z.2 Z.1]; exact hsame.symm)
      mx hgt mn ?_ x y hx hy ?_
    · rwa [abs_sub_comm (v Z.2)]
    · exact lt_of_le_of_lt ((hne1 y hy).trans mn) hgap

theorem A10_core {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {Z Y Z' : Finset G × Finset G} (hZ : Disjoint Z.1 Z.2) (hY : Disjoint Y.1 Y.2)
    (hsame : Z.1 ∪ Z.2 = Y.1 ∪ Y.2) (hZe : EFXFeasiblePair vi Z.1 Z.2)
    (hYe : EFXFeasiblePair vj Y.1 Y.2) (hloop : imbalance vi Y < imbalance vi Z)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} (hrun : ModPRRun vi σ len Y Z')
    (hj : imbalance vj Z' < imbalance vj Y) :
    ∃ x ∈ heavier vi Z', ∀ y ∈ heavier vi Z, vi {x} < vi {y} := by
  classical
  obtain ⟨⟨a, ha, ga, hga, hea⟩, ⟨b, hb, gb, hgb, heb⟩⟩ := A8_core hmj hcj hrun hY hYe hj
  obtain ⟨h0, hl, hex, _⟩ := hrun
  have hd0 : Disjoint (σ 0).1 (σ 0).2 := by rw [h0]; exact hY
  have hI1a : Into1 σ a := ⟨ga, hga, hea⟩
  have hI2b : Into2 σ b := ⟨gb, hgb, heb⟩
  -- first flip
  have hFex : ∃ s, s + 1 < len ∧ ¬ (Into1 σ (s+1) ↔ Into1 σ 0) := by
    by_cases h0i : Into1 σ 0
    · have hb0 : b ≠ 0 := by
        rintro rfl; exact into_excl hd0 h0i hI2b
      refine ⟨b - 1, by omega, ?_⟩
      rw [show b - 1 + 1 = b by omega]
      have := (into2_iff hex hd0 hb).mp hI2b
      tauto
    · have ha0 : a ≠ 0 := by rintro rfl; exact h0i hI1a
      refine ⟨a - 1, by omega, ?_⟩
      rw [show a - 1 + 1 = a by omega]
      tauto
  let s0 := Nat.find hFex
  have hs0 : s0 + 1 < len ∧ ¬ (Into1 σ (s0+1) ↔ Into1 σ 0) := Nat.find_spec hFex
  have hmin : ∀ q, q ≤ s0 → (Into1 σ q ↔ Into1 σ 0) := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · exact Iff.rfl
    · have hnot := Nat.find_min hFex (show q - 1 < s0 by omega)
      rw [show q - 1 + 1 = q by omega] at hnot
      by_contra hc
      exact hnot ⟨by omega, hc⟩
  have hbefore : ∀ q, q < s0 → (Into1 σ q ↔ Into1 σ s0) := by
    intro q hq
    rw [hmin q hq.le, hmin s0 le_rfl]
  -- obtain the pivot x and the flip
  have hstep_s0 := step_into (hex s0 (by omega))
  obtain ⟨x, hflip, hxS, hgapS⟩ : ∃ x, FlipAt σ s0 x ∧
      ((x ∈ Y.1 ∧ vi Y.2 < vi (Y.1.erase x)) ∨ (x ∈ Y.2 ∧ vi Y.1 < vi (Y.2.erase x))) ∧ True := by
    by_cases h0i : Into1 σ 0
    · have hs0i : Into1 σ s0 := (hmin s0 le_rfl).mpr h0i
      have hn1 : ¬ Into1 σ (s0+1) := by
        intro h; exact hs0.2 ⟨fun _ => h0i, fun _ => h⟩
      have hn2 : Into2 σ (s0+1) := (into2_iff hex hd0 hs0.1).mpr hn1
      obtain ⟨x, hx, he⟩ := hs0i
      refine ⟨x, Or.inl ⟨⟨hx, he⟩, hn2⟩, ?_, trivial⟩
      -- all steps before are Into1 : use the swapped execution
      have hall : ∀ q, q < s0 → Into2 (swapσ σ) q := by
        intro q hq
        exact into2_swap.mpr ((hmin q hq.le).mpr h0i)
      have hd0τ : Disjoint (swapσ σ 0).1 (swapσ σ 0).2 := hd0.symm
      have heτ : swapσ σ (s0+1) = ((swapσ σ s0).1.erase x, insert x (swapσ σ s0).2) := by
        simp only [swapσ, he, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
      obtain ⟨k1, k2⟩ := first_side hmi (exec_swap' hex) hd0τ (s0 := s0) (by omega) hall hx heτ
      simp only [swapσ, Prod.fst_swap, Prod.snd_swap, h0] at k1 k2
      exact Or.inr ⟨k1, k2⟩
    · have hs0i : ¬ Into1 σ s0 := fun h => h0i ((hmin s0 le_rfl).mp h)
      have hs02 : Into2 σ s0 := (into2_iff hex hd0 (by omega)).mpr hs0i
      have hn1 : Into1 σ (s0+1) := by
        by_contra h; exact hs0.2 ⟨fun h' => absurd h' h, fun h' => absurd h' h0i⟩
      obtain ⟨x, hx, he⟩ := hs02
      refine ⟨x, Or.inr ⟨⟨hx, he⟩, hn1⟩, ?_, trivial⟩
      have hall : ∀ q, q < s0 → Into2 σ q := by
        intro q hq
        exact (into2_iff hex hd0 (by omega)).mpr (fun h => h0i ((hmin q hq.le).mp h))
      obtain ⟨k1, k2⟩ := first_side hmi hex hd0 (by omega) hall hx he
      rw [h0] at k1 k2
      exact Or.inl ⟨k1, k2⟩
  -- Eq. (2): x is below every good of the heavier bundle of Z
  have hbig : ∀ y ∈ heavier vi Z, vi {x} < vi {y} := by
    rcases hxS with ⟨hx, hgap⟩ | ⟨hx, hgap⟩
    · refine eq2 hci hY hZ hsame hZe (by unfold imbalance at hloop; exact hloop) hx hgap ?_
      exact (lt_of_lt_of_le hgap (hmi _ _ (Finset.erase_subset _ _))).le
    · refine eq2 hci hY.symm hZ (by rw [hsame, Finset.union_comm]) hZe
        (by unfold imbalance at hloop; rwa [abs_sub_comm] at hloop) hx hgap ?_
      exact (lt_of_lt_of_le hgap (hmi _ _ (Finset.erase_subset _ _))).le
  -- both final bundles contain a good at most x
  have hside1 : ∃ x' ∈ (σ len).1, vi {x'} ≤ vi {x} :=
    side_good hmi hci hex hd0 hs0.1 hflip hbefore ⟨a, ha, hI1a⟩
  have hside2 : ∃ x' ∈ (σ len).2, vi {x'} ≤ vi {x} := by
    have hd0τ : Disjoint (swapσ σ 0).1 (swapσ σ 0).2 := hd0.symm
    have hbeforeτ : ∀ q, q < s0 → (Into1 (swapσ σ) q ↔ Into1 (swapσ σ) s0) := by
      intro q hq
      rw [into1_swap, into1_swap, into2_iff hex hd0 (by omega), into2_iff hex hd0 (by omega),
        hbefore q hq]
    have := side_good hmi hci (exec_swap' hex) hd0τ hs0.1 (flip_swap.mpr hflip) hbeforeτ
      ⟨b, hb, into1_swap.mpr hI2b⟩
    simpa [swapσ] using this
  rw [hl] at hside1 hside2
  have hheav : heavier vi Z' = Z'.1 ∨ heavier vi Z' = Z'.2 := by
    unfold heavier; split_ifs <;> simp
  rcases hheav with hh | hh <;> rw [hh]
  · obtain ⟨x', hx', hle⟩ := hside1
    exact ⟨x', hx', fun y hy => lt_of_le_of_lt hle (hbig y hy)⟩
  · obtain ⟨x', hx', hle⟩ := hside2
    exact ⟨x', hx', fun y hy => lt_of_le_of_lt hle (hbig y hy)⟩

end A10

section A11
variable {G : Type*} [DecidableEq G]

theorem prefix_inv {vi vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {E : Finset G} {T : Alg5Trace G} {k₀ : ℕ} (hT : Alg5Prefix vi vj E T k₀) :
    ∀ t, 1 ≤ t → t ≤ k₀ + 1 → A6Inv vi vj E (T.Z t) (T.Y t) := by
  obtain ⟨hz1, hy1, hit⟩ := hT
  have hE : Disjoint (E, (∅ : Finset G)).1 (E, (∅ : Finset G)).2 := by simp
  have base : A6Inv vi vj E (T.Z 1) (T.Y 1) := by
    obtain ⟨d, u⟩ := run_part hz1 hE
    exact A6_of_runs hmj hcj ⟨d, by simpa using u⟩ hz1.2.2.2 hy1
  have up : ∀ r, r ≤ k₀ → A6Inv vi vj E (T.Z (r+1)) (T.Y (r+1)) := by
    intro r
    induction r with
    | zero => intro _; exact base
    | succ r ih =>
      intro hr
      have hinv := ih (by omega)
      obtain ⟨_, hzr, _, hyr⟩ := hit (r+1) (by omega) (by omega)
      obtain ⟨d, u⟩ := run_part hzr hinv.1.1
      exact A6_of_runs hmj hcj ⟨d, u.trans hinv.1.2⟩ hzr.2.2.2 hyr
  intro t h1 h2
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  exact up r (by omega)

theorem iter_bound [Fintype G] {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi)
    (hci : IsCancelable vi) (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {E : Finset G} {T : Alg5Trace G} {k₀ : ℕ} (hT : Alg5Prefix vi vj E T k₀) :
    k₀ ≤ Fintype.card G := by
  have hinv := prefix_inv hmj hcj hT
  have hit := hT.2.2
  have hstep : ∀ r : Fin k₀, ∃ x ∈ heavier vi (T.Z (r.val + 2)),
      ∀ y ∈ heavier vi (T.Z (r.val + 1)), vi {x} < vi {y} := by
    intro r
    obtain ⟨hloop, hrun, hj, _⟩ := hit (r.val + 1) (by omega) (by omega)
    obtain ⟨⟨dY, uY⟩, ⟨dZ, uZ⟩, eY, eZ, _⟩ := hinv (r.val + 1) (by omega) (by omega)
    exact A10_core hmi hci hmj hcj dZ dY (uZ.trans uY.symm) eZ eY hloop hrun hj
  choose f hf1 hf2 using hstep
  have adj : ∀ r r' : Fin k₀, r'.val = r.val + 1 → vi {f r'} < vi {f r} := by
    intro r r' h
    apply hf2 r' (f r)
    have := hf1 r
    rw [h]
    exact this
  have chain : ∀ d, ∀ r r' : Fin k₀, r'.val = r.val + d + 1 → vi {f r'} < vi {f r} := by
    intro d
    induction d with
    | zero => intro r r' h; exact adj r r' (by omega)
    | succ d ih =>
      intro r r' h
      let r'' : Fin k₀ := ⟨r.val + d + 1, by omega⟩
      exact lt_trans (adj r'' r' (by simp [r'']; omega)) (ih r r'' rfl)
  have hinj : Function.Injective f := by
    intro r r' heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := chain (r'.val - r.val - 1) r r' (by omega)
      rw [heq] at this; exact lt_irrefl _ this
    · have := chain (r.val - r'.val - 1) r' r (by omega)
      rw [heq] at this; exact lt_irrefl _ this
  have := Fintype.card_le_of_injective f hinj
  simpa using this

theorem run_len [Fintype G] {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    (hc : IsCancelable v) {σ : ℕ → Finset G × Finset G} {len : ℕ} {P Q : Finset G × Finset G}
    (h : ModPRRun v σ len P Q) (hd : Disjoint P.1 P.2) :
    len < (Fintype.card G + 1) * (Fintype.card G + 1) := by
  obtain ⟨h0, _, hex, _⟩ := h
  exact exec_bound hmono hc hex (by rw [h0]; exact hd)

theorem cost_bound [Fintype G] {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi)
    (hci : IsCancelable vi) (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {E : Finset G} {T : Alg5Trace G} {k₀ : ℕ} (hT : Alg5Prefix vi vj E T k₀) :
    Alg5PrefixCost T k₀ ≤ Fintype.card G + 2 * (Fintype.card G + 1) ^ 3 := by
  set N := Fintype.card G
  have hk := iter_bound hmi hci hmj hcj hT
  have hinv := prefix_inv hmj hcj hT
  obtain ⟨hz1, hy1, hit⟩ := hT
  have hE : Disjoint (E, (∅ : Finset G)).1 (E, (∅ : Finset G)).2 := by simp
  have hb : ∀ t ∈ Finset.Icc 1 (k₀ + 1), T.zLen t + T.yLen t ≤ 2 * ((N + 1) * (N + 1)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hyl : T.yLen t < (N + 1) * (N + 1) := by
      rcases Nat.eq_or_lt_of_le ht.1 with h | h
      · subst h; exact run_len hmj hcj hy1 (hinv 1 le_rfl (by omega)).2.1.1
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 + 1 := ⟨t - 2, by omega⟩
        exact run_len hmj hcj (hit (r+1) (by omega) (by omega)).2.2.2
          (hinv (r+2) (by omega) (by omega)).2.1.1
    have hzl : T.zLen t < (N + 1) * (N + 1) := by
      rcases Nat.eq_or_lt_of_le ht.1 with h | h
      · subst h; exact run_len hmi hci hz1 hE
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 + 1 := ⟨t - 2, by omega⟩
        exact run_len hmi hci (hit (r+1) (by omega) (by omega)).2.1
          (hinv (r+1) (by omega) (by omega)).1.1
    omega
  have hs := Finset.sum_le_card_nsmul _ _ _ hb
  rw [Nat.card_Icc, smul_eq_mul] at hs
  unfold Alg5PrefixCost
  have h1 : (k₀ + 1 + 1 - 1) * (2 * ((N + 1) * (N + 1))) ≤ (N + 1) * (2 * ((N + 1) * (N + 1))) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (N + 1) * (2 * ((N + 1) * (N + 1))) = 2 * (N + 1) ^ 3 := by ring
  omega

theorem step_exists {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    {Q : Finset G × Finset G} (hnt : ¬ ModPRTerminal v Q) : ∃ Q', ModPRStep v Q Q' := by
  classical
  unfold ModPRTerminal EFXFeasiblePair at hnt
  rw [not_and_or, not_not, not_not] at hnt
  rcases hnt with ⟨g, hg, hlt⟩ | ⟨g, hg, hlt⟩
  · obtain ⟨g', hg', hmax⟩ := Finset.exists_max_image Q.2 (fun x => v (Q.2.erase x)) ⟨g, hg⟩
    refine ⟨(insert g' Q.1, Q.2.erase g'), Or.inl ⟨?_, g', hg', hmax, ?_, rfl⟩⟩
    · exact (lt_of_lt_of_le hlt (hmono _ _ (Finset.erase_subset _ _))).le
    · exact lt_of_lt_of_le hlt (hmax g hg)
  · obtain ⟨g', hg', hmax⟩ := Finset.exists_max_image Q.1 (fun x => v (Q.1.erase x)) ⟨g, hg⟩
    refine ⟨(Q.1.erase g', insert g' Q.2), Or.inr ⟨?_, g', hg', hmax, ?_, rfl⟩⟩
    · exact (lt_of_lt_of_le hlt (hmono _ _ (Finset.erase_subset _ _))).le
    · exact lt_of_lt_of_le hlt (hmax g hg)

theorem pr_exists [Fintype G] {v : Finset G → ℝ} (hmono : IsMonotoneValuation v)
    (hc : IsCancelable v) (P : Finset G × Finset G) (hd : Disjoint P.1 P.2) :
    ∃ σ len Q, ModPRRun v σ len P Q := by
  classical
  let B := (Fintype.card G + 1) * (Fintype.card G + 1)
  let Pr : ℕ → Prop := fun l => ∃ σ : ℕ → Finset G × Finset G, σ 0 = P ∧ ModPRExec v σ l
  have h0 : Pr 0 := ⟨fun _ => P, rfl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  have hL : Pr (Nat.findGreatest Pr B) := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨σ, hσ0, hσ⟩ := hL
  set L := Nat.findGreatest Pr B with hLdef
  refine ⟨σ, L, σ L, hσ0, rfl, hσ, ?_⟩
  by_contra hnt
  obtain ⟨Q', hstep⟩ := step_exists hmono hnt
  let σ' : ℕ → Finset G × Finset G := fun s => if s ≤ L then σ s else Q'
  have hex' : ModPRExec v σ' (L + 1) := by
    intro s hs
    by_cases hsL : s < L
    · simp only [σ', if_pos hsL.le, if_pos (show s + 1 ≤ L by omega)]
      exact hσ s hsL
    · have hs' : s = L := by omega
      subst hs'
      simp only [σ', if_pos (le_refl L), if_neg (show ¬ (L + 1 ≤ L) by omega)]
      exact hstep
  have hσ'0 : σ' 0 = P := by simp [σ', hσ0]
  have hlt := exec_bound hmono hc hex' (by rw [hσ'0]; exact hd)
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self L) (by omega) ⟨σ', hσ'0, hex'⟩

end A11

section Exists
variable {G : Type*} [DecidableEq G]

theorem alg5_exists [Fintype G] {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi)
    (hci : IsCancelable vi) (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    (E : Finset G) :
    ∃ (T : Alg5Trace G) (aij bij aji bji : Finset G),
      Alg5Run vi vj E T ∧ Alg5Output vi vj T aij bij aji bji := by
  classical
  have hi : ∀ P : Finset G × Finset G, ∃ σ len Q, Disjoint P.1 P.2 → ModPRRun vi σ len P Q := by
    intro P
    by_cases hd : Disjoint P.1 P.2
    · obtain ⟨σ, len, Q, h⟩ := pr_exists hmi hci P hd
      exact ⟨σ, len, Q, fun _ => h⟩
    · exact ⟨fun _ => P, 0, P, fun h => absurd h hd⟩
  have hj : ∀ P : Finset G × Finset G, ∃ σ len Q, Disjoint P.1 P.2 → ModPRRun vj σ len P Q := by
    intro P
    by_cases hd : Disjoint P.1 P.2
    · obtain ⟨σ, len, Q, h⟩ := pr_exists hmj hcj P hd
      exact ⟨σ, len, Q, fun _ => h⟩
    · exact ⟨fun _ => P, 0, P, fun h => absurd h hd⟩
  choose σi leni Qi hQi using hi
  choose σj lenj Qj hQj using hj
  let Yseq : ℕ → Finset G × Finset G := fun n => Nat.rec (E, ∅) (fun _ Y => Qj (Qi Y)) n
  have hY0 : Yseq 0 = (E, ∅) := rfl
  have hYs : ∀ n, Yseq (n+1) = Qj (Qi (Yseq n)) := fun n => rfl
  have hpart : ∀ n, Disjoint (Yseq n).1 (Yseq n).2 ∧ Disjoint (Qi (Yseq n)).1 (Qi (Yseq n)).2 := by
    intro n
    induction n with
    | zero =>
      have hd : Disjoint (Yseq 0).1 (Yseq 0).2 := by rw [hY0]; simp
      exact ⟨hd, (run_part (hQi _ hd) hd).1⟩
    | succ n ih =>
      have hd : Disjoint (Yseq (n+1)).1 (Yseq (n+1)).2 := by
        rw [hYs]; exact (run_part (hQj _ ih.2) ih.2).1
      exact ⟨hd, (run_part (hQi _ hd) hd).1⟩
  have runI : ∀ n, ModPRRun vi (σi (Yseq n)) (leni (Yseq n)) (Yseq n) (Qi (Yseq n)) :=
    fun n => hQi _ (hpart n).1
  have runJ : ∀ n, ModPRRun vj (σj (Qi (Yseq n))) (lenj (Qi (Yseq n))) (Qi (Yseq n))
      (Yseq (n+1)) := fun n => by rw [hYs]; exact hQj _ (hpart n).2
  let mkT : ℕ → (ℕ → Finset G × Finset G) → Alg5Trace G := fun k Yf =>
    { k := k, Z := fun t => Qi (Yseq (t - 1)), Y := Yf,
      zExec := fun t => σi (Yseq (t - 1)), zLen := fun t => leni (Yseq (t - 1)),
      yExec := fun t => σj (Qi (Yseq (t - 1))), yLen := fun t => lenj (Qi (Yseq (t - 1))) }
  let good : ℕ → Prop := fun t =>
    imbalance vi (Yseq t) < imbalance vi (Qi (Yseq (t - 1))) ∧
      imbalance vj (Qi (Yseq t)) < imbalance vj (Yseq t)
  -- the loop must stop
  have hstop : ∃ t, 1 ≤ t ∧ ¬ good t := by
    by_contra hno
    push_neg at hno
    have hpre : Alg5Prefix vi vj E (mkT 0 Yseq) (Fintype.card G + 1) := by
      refine ⟨runI 0, runJ 0, ?_⟩
      intro t h1 _
      obtain ⟨g1, g2⟩ := hno t h1
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      simp only [mkT, Nat.add_sub_cancel]
      exact ⟨g1, runI (r+1), g2, runJ (r+1)⟩
    have := iter_bound hmi hci hmj hcj hpre
    omega
  let ts := Nat.find hstop
  have hts : 1 ≤ ts ∧ ¬ good ts := Nat.find_spec hstop
  have hbef : ∀ t, 1 ≤ t → t < ts → good t := by
    intro t h1 h2
    by_contra hc
    exact Nat.find_min hstop h2 ⟨h1, hc⟩
  obtain ⟨r0, hr0⟩ : ∃ r, ts = r + 1 := ⟨ts - 1, by omega⟩
  -- output helper
  have out : ∀ T : Alg5Trace G, ∃ aij bij aji bji : Finset G, Alg5Output vi vj T aij bij aji bji := by
    intro T
    have hy : ∃ a b : Finset G, ((a, b) = T.Y (T.k + 1) ∨ (b, a) = T.Y (T.k + 1)) ∧ vi b ≤ vi a := by
      by_cases h : vi (T.Y (T.k+1)).2 ≤ vi (T.Y (T.k+1)).1
      · exact ⟨_, _, Or.inl rfl, h⟩
      · exact ⟨(T.Y (T.k+1)).2, (T.Y (T.k+1)).1, Or.inr rfl, (lt_of_not_ge h).le⟩
    have hz : ∃ a b : Finset G, ((a, b) = T.Z (T.k + 1) ∨ (b, a) = T.Z (T.k + 1)) ∧ vj b ≤ vj a := by
      by_cases h : vj (T.Z (T.k+1)).2 ≤ vj (T.Z (T.k+1)).1
      · exact ⟨_, _, Or.inl rfl, h⟩
      · exact ⟨(T.Z (T.k+1)).2, (T.Z (T.k+1)).1, Or.inr rfl, (lt_of_not_ge h).le⟩
    obtain ⟨a, b, h1, h2⟩ := hy
    obtain ⟨c, d, h3, h4⟩ := hz
    exact ⟨a, b, c, d, h1, h2, h3, h4⟩
  by_cases hA : imbalance vi (Yseq ts) < imbalance vi (Qi (Yseq (ts - 1)))
  · -- case B: the loop guard held at `ts`, the break test fired
    have hB2 : ¬ imbalance vj (Qi (Yseq ts)) < imbalance vj (Yseq ts) := fun h => hts.2 ⟨hA, h⟩
    let Yf : ℕ → Finset G × Finset G := fun t => if t = ts + 1 then Yseq ts else Yseq t
    have hYf : ∀ t, t ≤ ts → Yf t = Yseq t := by
      intro t ht; simp only [Yf]; rw [if_neg (by omega)]
    let T := mkT ts Yf
    obtain ⟨aij, bij, aji, bji, hout⟩ := out T
    refine ⟨T, aij, bij, aji, bji, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hout⟩
    · exact runI 0
    · show ModPRRun vj (σj (Qi (Yseq 0))) (lenj (Qi (Yseq 0))) (Qi (Yseq 0)) (Yf 1)
      rw [hYf 1 hts.1]; exact runJ 0
    · intro t h1 h2
      show imbalance vi (Yf t) < imbalance vi (Qi (Yseq (t - 1))) ∧
        ModPRRun vi (σi (Yseq (t + 1 - 1))) (leni (Yseq (t + 1 - 1))) (Yf t) (Qi (Yseq (t + 1 - 1)))
      rw [hYf t h2, Nat.add_sub_cancel]
      refine ⟨?_, runI t⟩
      rcases lt_or_eq_of_le h2 with h | h
      · exact (hbef t h1 h).1
      · rw [h]; exact hA
    · intro t h1 h2
      show imbalance vj (Qi (Yseq (t + 1 - 1))) < imbalance vj (Yf t) ∧
        ModPRRun vj (σj (Qi (Yseq (t + 1 - 1)))) (lenj (Qi (Yseq (t + 1 - 1)))) (Qi (Yseq (t + 1 - 1)))
          (Yf (t + 1))
      rw [hYf t h2.le, hYf (t+1) h2, Nat.add_sub_cancel]
      exact ⟨(hbef t h1 h2).2, runJ t⟩
    · intro h; exfalso; have : ts = 0 := h; omega
    · intro _
      left
      show imbalance vj (Yf ts) ≤ imbalance vj (Qi (Yseq (ts + 1 - 1))) ∧ Yf (ts + 1) = Yf ts
      rw [hYf ts le_rfl, Nat.add_sub_cancel]
      refine ⟨le_of_not_gt hB2, ?_⟩
      simp [Yf]
  · -- case A: the loop guard failed at `ts`; `k = ts - 1`
    let T := mkT r0 Yseq
    obtain ⟨aij, bij, aji, bji, hout⟩ := out T
    refine ⟨T, aij, bij, aji, bji, ⟨runI 0, runJ 0, ?_, ?_, ?_, ?_⟩, hout⟩
    · intro t h1 h2
      change t ≤ r0 at h2
      show imbalance vi (Yseq t) < imbalance vi (Qi (Yseq (t - 1))) ∧
        ModPRRun vi (σi (Yseq (t + 1 - 1))) (leni (Yseq (t + 1 - 1))) (Yseq t) (Qi (Yseq (t + 1 - 1)))
      rw [Nat.add_sub_cancel]
      exact ⟨(hbef t h1 (by omega)).1, runI t⟩
    · intro t h1 h2
      change t < r0 at h2
      show imbalance vj (Qi (Yseq (t + 1 - 1))) < imbalance vj (Yseq t) ∧
        ModPRRun vj (σj (Qi (Yseq (t + 1 - 1)))) (lenj (Qi (Yseq (t + 1 - 1)))) (Qi (Yseq (t + 1 - 1)))
          (Yseq (t + 1))
      rw [Nat.add_sub_cancel]
      exact ⟨(hbef t h1 (by omega)).2, runJ t⟩
    · intro h
      show ¬ imbalance vi (Yseq 1) < imbalance vi (Qi (Yseq (1 - 1)))
      have h' : r0 = 0 := h
      have : ts = 1 := by omega
      rw [this] at hA
      exact hA
    · intro hk
      have hk' : 1 ≤ r0 := hk
      right
      show imbalance vj (Qi (Yseq (r0 + 1 - 1))) < imbalance vj (Yseq r0) ∧
        ModPRRun vj (σj (Qi (Yseq (r0 + 1 - 1)))) (lenj (Qi (Yseq (r0 + 1 - 1))))
          (Qi (Yseq (r0 + 1 - 1))) (Yseq (r0 + 1)) ∧
        ¬ imbalance vi (Yseq (r0 + 1)) < imbalance vi (Qi (Yseq (r0 + 1 - 1)))
      rw [Nat.add_sub_cancel]
      refine ⟨(hbef r0 hk' (by omega)).2, runJ r0, ?_⟩
      rw [hr0] at hA
      simpa using hA

end Exists

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution :
    ∃ p : Polynomial ℕ, ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
      ∀ i j : Fin n, i ≠ j →
        (∃ (T : Alg5Trace (Fin m)) (aij bij aji bji : Finset (Fin m)),
          Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T ∧
            Alg5Output (I.v i) (I.v j) T aij bij aji bji) ∧
        (∀ (A B : Finset (Fin m)) (σ : ℕ → Finset (Fin m) × Finset (Fin m)) (len : ℕ),
          Disjoint A B → A ∪ B = I.graph.Eij i j → σ 0 = (A, B) →
            (ModPRExec (I.v i) σ len ∨ ModPRExec (I.v j) σ len) → len ≤ p.eval m) ∧
        (∀ (T : Alg5Trace (Fin m)) (k₀ : ℕ),
          Alg5Prefix (I.v i) (I.v j) (I.graph.Eij i j) T k₀ → Alg5PrefixCost T k₀ ≤ p.eval m) := by
  refine ⟨Polynomial.X + 2 * (Polynomial.X + 1) ^ 3, ?_⟩
  intro n m I hI i j _
  have hev : (Polynomial.X + 2 * (Polynomial.X + 1) ^ 3 : Polynomial ℕ).eval m =
      m + 2 * (m + 1) ^ 3 := by simp
  rw [hev]
  have hsq : (m + 1) * (m + 1) ≤ m + 2 * (m + 1) ^ 3 := by
    have : (m + 1) * (m + 1) ≤ (m + 1) ^ 3 := by
      rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨PkgA.alg5_exists (I.mono i) (hI i) (I.mono j) (hI j) _, ?_, ?_⟩
  · intro A B σ len hAB _ h0 hex
    have hd : Disjoint (σ 0).1 (σ 0).2 := by rw [h0]; exact hAB
    rcases hex with hex | hex
    · have := PkgA.exec_bound (I.mono i) (hI i) hex hd
      simp only [Fintype.card_fin] at this
      omega
    · have := PkgA.exec_bound (I.mono j) (hI j) hex hd
      simp only [Fintype.card_fin] at this
      omega
  · intro T k₀ hT
    have := PkgA.cost_bound (I.mono i) (hI i) (I.mono j) (hI j) hT
    simpa only [Fintype.card_fin] using this
