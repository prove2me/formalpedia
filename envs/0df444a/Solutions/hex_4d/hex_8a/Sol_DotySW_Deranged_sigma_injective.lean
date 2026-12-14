-- Prove2me | solution 1 for DotySW.Deranged.sigma_injective
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:38:14.269483+00:00
-- url     : https://prove2.me/submissions/22c4aa9e-d70a-44b5-8dde-77426aeb2ebf

import Mathlib
import Definitions.hex_45.hex_d9.Def_DotySW_Deranged_sigma

open WalledBrauer.Blocks DotySW.Deranged
open scoped Matrix

namespace P2M_4d8afaa6

section Dihedral

variable {V : Type*}

def Step (a b : V → V) (w v : V) : Prop := v = a w ∨ v = b w

abbrev Reach (a b : V → V) := Relation.ReflTransGen (Step a b)

lemma reach_swap (a b : V → V) (u v : V) : Reach a b u v ↔ Reach b a u v := by
  have : Step a b = Step b a := by
    funext w v; exact propext or_comm
  rw [Reach, Reach, this]

lemma perm_inv_self (c : Equiv.Perm V) (hc : ∀ x, c (c x) = x) : c⁻¹ = c := by
  ext x; rw [Equiv.Perm.inv_eq_iff_eq, hc]

lemma conj_apply_zpow (ρ c : Equiv.Perm V) (hcρ : c * ρ * c⁻¹ = ρ⁻¹) (k : ℤ) (x : V) :
    c ((ρ ^ k) x) = (ρ ^ (-k)) (c x) := by
  have h1 : c * ρ ^ k * c⁻¹ = ρ ^ (-k) := by
    rw [← conj_zpow, hcρ, inv_zpow']
  have h2 : c * ρ ^ k = ρ ^ (-k) * c := by
    rw [← h1, inv_mul_cancel_right]
  have := congrArg (fun σ : Equiv.Perm V => σ x) h2
  simpa [Equiv.Perm.mul_apply] using this

lemma zpow_apply_eq_iff (ρ : Equiv.Perm V) (u : V) (i j : ℤ) :
    (ρ ^ i) u = (ρ ^ j) u ↔ (MulAction.period ρ u : ℤ) ∣ i - j := by
  rw [← MulAction.zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def]
  constructor
  · intro h
    have : (ρ ^ (i - j)) u = (ρ ^ (-j)) ((ρ ^ i) u) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, show -j + i = i - j by ring]
    rw [this, h, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  · intro h
    have : (ρ ^ i) u = (ρ ^ j) ((ρ ^ (i - j)) u) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, show j + (i - j) = i by ring]
    rw [this, h]

lemma int_aux (P k l : ℤ) (hP : 0 < P)
    (hk : (P ∣ 2 * k ∧ ¬ P ∣ k) ∨ P ∣ 2 * k - 1)
    (hl : (P ∣ 2 * l ∧ ¬ P ∣ l) ∨ P ∣ 2 * l - 1) : P ∣ k - l := by
  rcases hk with ⟨⟨a, ha⟩, hk'⟩ | ⟨a, ha⟩ <;> rcases hl with ⟨⟨b, hb⟩, hl'⟩ | ⟨b, hb⟩
  · rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact absurd ⟨c, by subst hc; linarith⟩ hk'
    rcases Int.even_or_odd b with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact absurd ⟨d, by subst hd; linarith⟩ hl'
    exact ⟨c - d, by subst hc hd; linarith⟩
  · exfalso
    rcases Int.even_or_odd P with ⟨e, he⟩ | ⟨e, he⟩
    · have : (2:ℤ) ∣ 2 * l - 1 := ⟨e * b, by rw [hb, he]; ring⟩
      omega
    · subst he
      have h2 : a = 2 * (k - e * a) := by linarith
      exact hk' ⟨k - e * a, by
        have : 2 * k = (2 * e + 1) * (2 * (k - e * a)) := by rw [← h2]; exact ha
        linarith⟩
  · exfalso
    rcases Int.even_or_odd P with ⟨e, he⟩ | ⟨e, he⟩
    · have : (2:ℤ) ∣ 2 * k - 1 := ⟨e * a, by rw [ha, he]; ring⟩
      omega
    · subst he
      have h2 : b = 2 * (l - e * b) := by linarith
      exact hl' ⟨l - e * b, by
        have : 2 * l = (2 * e + 1) * (2 * (l - e * b)) := by rw [← h2]; exact hb
        linarith⟩
  · rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
    · exfalso
      have : (2:ℤ) ∣ 2 * k - 1 := ⟨P * c, by rw [ha, hc]; ring⟩
      omega
    rcases Int.even_or_odd b with ⟨d, hd⟩ | ⟨d, hd⟩
    · exfalso
      have : (2:ℤ) ∣ 2 * l - 1 := ⟨P * d, by rw [hb, hd]; ring⟩
      omega
    exact ⟨c - d, by subst hc hd; linarith⟩


section Orbit
variable (a b : Equiv.Perm V) (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
  (u : V) (hu : b u = u)
include ha hb

lemma conjA : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  have hai : a⁻¹ = a := perm_inv_self a ha
  have hbi : b⁻¹ = b := perm_inv_self b hb
  ext x; simp [hai, hbi, ha, Equiv.Perm.mul_apply]

lemma conjB : b * (a * b) * b⁻¹ = (a * b)⁻¹ := by
  have hai : a⁻¹ = a := perm_inv_self a ha
  have hbi : b⁻¹ = b := perm_inv_self b hb
  ext x; simp [hai, hbi, hb, Equiv.Perm.mul_apply]

include hu

lemma orbit_b (k : ℤ) : b (((a * b) ^ k) u) = ((a * b) ^ (-k)) u := by
  rw [conj_apply_zpow (a * b) b (conjB a b ha hb), hu]

lemma orbit_a (k : ℤ) : a (((a * b) ^ k) u) = ((a * b) ^ (1 - k)) u := by
  rw [conj_apply_zpow (a * b) a (conjA a b ha hb)]
  have : a u = ((a * b) ^ (1:ℤ)) u := by simp [Equiv.Perm.mul_apply, hu]
  rw [this, ← Equiv.Perm.mul_apply, ← zpow_add, show -k + 1 = 1 - k by ring]

lemma reach_orbit (v : V) (h : Reach a b u v) : ∃ k : ℤ, v = ((a * b) ^ k) u := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hst ih =>
    obtain ⟨k, rfl⟩ := ih
    rcases hst with rfl | rfl
    · exact ⟨1 - k, orbit_a a b ha hb u hu k⟩
    · exact ⟨-k, orbit_b a b ha hb u hu k⟩

omit ha hb hu in
lemma reach_pow (n : ℕ) : Reach a b u (((a * b) ^ n) u) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)

variable [Finite V]

/-- Abstract dihedral lemma, part 1. -/
lemma partner_exists (hau : a u ≠ u) :
    ∃ v, Reach a b u v ∧ v ≠ u ∧ (a v = v ∨ b v = v) := by
  classical
  have hppos : 0 < MulAction.period (a * b) u :=
    MulAction.period_pos_of_orderOf_pos (orderOf_pos (a * b)) u
  have hp1 : MulAction.period (a * b) u ≠ 1 := by
    intro h1
    rw [MulAction.period_eq_one_iff, Equiv.Perm.smul_def] at h1
    apply hau
    simpa [Equiv.Perm.mul_apply, hu] using h1
  rcases Nat.even_or_odd (MulAction.period (a * b) u) with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine ⟨((a * b) ^ (t:ℤ)) u, by rw [zpow_natCast]; exact reach_pow a b u t, ?_, Or.inr ?_⟩
    · intro h
      have h' : ((a * b) ^ (t:ℤ)) u = ((a * b) ^ (0:ℤ)) u := by simpa using h
      rw [zpow_apply_eq_iff] at h'
      have : (MulAction.period (a * b) u : ℤ) ≤ t := Int.le_of_dvd (by omega) (by simpa using h')
      omega
    · rw [orbit_b a b ha hb u hu, zpow_apply_eq_iff]
      exact ⟨-1, by push_cast [ht]; ring⟩
  · have hav : a (((a * b) ^ ((t + 1 : ℕ) : ℤ)) u) = ((a * b) ^ ((t + 1 : ℕ) : ℤ)) u := by
      rw [orbit_a a b ha hb u hu, zpow_apply_eq_iff]
      exact ⟨-1, by push_cast [ht]; ring⟩
    refine ⟨((a * b) ^ ((t + 1 : ℕ) : ℤ)) u, by rw [zpow_natCast]; exact reach_pow a b u (t + 1),
      ?_, Or.inl hav⟩
    intro h
    rw [h] at hav
    exact hau hav

lemma partner_unique (v w : V) (huv : Reach a b u v) (huw : Reach a b u w)
    (hvu : v ≠ u) (hwu : w ≠ u) (hv : a v = v ∨ b v = v) (hw : a w = w ∨ b w = w) :
    v = w := by
  classical
  have hppos : 0 < MulAction.period (a * b) u :=
    MulAction.period_pos_of_orderOf_pos (orderOf_pos (a * b)) u
  obtain ⟨k, rfl⟩ := reach_orbit a b ha hb u hu v huv
  obtain ⟨l, rfl⟩ := reach_orbit a b ha hb u hu w huw
  have hcond : ∀ m : ℤ, ((a * b) ^ m) u ≠ u →
      (a (((a * b) ^ m) u) = ((a * b) ^ m) u ∨ b (((a * b) ^ m) u) = ((a * b) ^ m) u) →
      ((MulAction.period (a * b) u : ℤ) ∣ 2 * m ∧ ¬ (MulAction.period (a * b) u : ℤ) ∣ m) ∨
        (MulAction.period (a * b) u : ℤ) ∣ 2 * m - 1 := by
    intro m hne hfix
    have hne' : ¬ (MulAction.period (a * b) u : ℤ) ∣ m := by
      intro hd; apply hne
      have := (zpow_apply_eq_iff (a * b) u m 0).2 (by simpa using hd)
      simpa using this
    rcases hfix with hfa | hfb
    · right
      rw [orbit_a a b ha hb u hu, zpow_apply_eq_iff] at hfa
      have : (MulAction.period (a * b) u : ℤ) ∣ -(2 * m - 1) := by convert hfa using 1; ring
      exact (dvd_neg).1 this
    · left
      refine ⟨?_, hne'⟩
      rw [orbit_b a b ha hb u hu, zpow_apply_eq_iff] at hfb
      have : (MulAction.period (a * b) u : ℤ) ∣ -(2 * m) := by convert hfb using 1; ring
      exact (dvd_neg).1 this
  have := int_aux _ k l (by exact_mod_cast hppos) (hcond k hvu hv) (hcond l hwu hw)
  exact (zpow_apply_eq_iff (a * b) u k l).2 this

end Orbit

end Dihedral


section Graph
variable {N : ℕ}

def topNode (v : Fin 3 × Fin N) : Node N := if v.1 = 0 then Sum.inl v.2 else Sum.inr v.2
def botNode (v : Fin 3 × Fin N) : Node N := if v.1 = 1 then Sum.inl v.2 else Sum.inr v.2

def αf (A : Node N → Node N) (v : Fin 3 × Fin N) : Fin 3 × Fin N :=
  if v.1 = 2 then v else embTop (A (topNode v))
def βf (B : Node N → Node N) (v : Fin 3 × Fin N) : Fin 3 × Fin N :=
  if v.1 = 0 then v else embBot (B (botNode v))

lemma embTop_fst_ne (x : Node N) : (embTop x).1 ≠ 2 := by
  cases x <;> simp [embTop]
lemma embBot_fst_ne (x : Node N) : (embBot x).1 ≠ 0 := by
  cases x <;> simp [embBot]
lemma embOuter_fst_ne (x : Node N) : (embOuter x).1 ≠ 1 := by
  cases x <;> simp [embOuter]

lemma topNode_embTop (x : Node N) : topNode (embTop x) = x := by
  cases x <;> simp [embTop, topNode]
lemma botNode_embBot (x : Node N) : botNode (embBot x) = x := by
  cases x <;> simp [embBot, botNode]

lemma embTop_topNode (v : Fin 3 × Fin N) (hv : v.1 ≠ 2) : embTop (topNode v) = v := by
  obtain ⟨c, p⟩ := v
  fin_cases c <;> simp_all [embTop, topNode]
lemma embBot_botNode (v : Fin 3 × Fin N) (hv : v.1 ≠ 0) : embBot (botNode v) = v := by
  obtain ⟨c, p⟩ := v
  fin_cases c <;> simp_all [embBot, botNode]

lemma exists_embOuter (v : Fin 3 × Fin N) (hv : v.1 ≠ 1) : ∃ x, embOuter x = v := by
  obtain ⟨c, p⟩ := v
  fin_cases c
  · exact ⟨Sum.inl p, rfl⟩
  · simp at hv
  · exact ⟨Sum.inr p, rfl⟩

lemma embOuter_injective : Function.Injective (embOuter : Node N → Fin 3 × Fin N) := by
  intro x y h
  cases x <;> cases y <;> simp_all [embOuter]

variable (A B : Node N → Node N)

lemma αf_embTop (x : Node N) : αf A (embTop x) = embTop (A x) := by
  simp [αf, embTop_fst_ne, topNode_embTop]
lemma βf_embBot (x : Node N) : βf B (embBot x) = embBot (B x) := by
  simp [βf, embBot_fst_ne, botNode_embBot]
lemma αf_of_ne (v : Fin 3 × Fin N) (hv : v.1 ≠ 2) : αf A v = embTop (A (topNode v)) := by
  simp [αf, hv]
lemma βf_of_ne (v : Fin 3 × Fin N) (hv : v.1 ≠ 0) : βf B v = embBot (B (botNode v)) := by
  simp [βf, hv]
lemma αf_fst_ne (v : Fin 3 × Fin N) (hv : v.1 ≠ 2) : (αf A v).1 ≠ 2 := by
  rw [αf_of_ne A v hv]; exact embTop_fst_ne _
lemma βf_fst_ne (v : Fin 3 × Fin N) (hv : v.1 ≠ 0) : (βf B v).1 ≠ 0 := by
  rw [βf_of_ne B v hv]; exact embBot_fst_ne _

variable {A B}

lemma αf_invol (hA : ∀ x, A (A x) = x) (v : Fin 3 × Fin N) : αf A (αf A v) = v := by
  by_cases hv : v.1 = 2
  · simp [αf, hv]
  · rw [αf_of_ne A v hv, αf_embTop, hA, embTop_topNode v hv]
lemma βf_invol (hB : ∀ x, B (B x) = x) (v : Fin 3 × Fin N) : βf B (βf B v) = v := by
  by_cases hv : v.1 = 0
  · simp [βf, hv]
  · rw [βf_of_ne B v hv, βf_embBot, hB, embBot_botNode v hv]

lemma αf_eq_self_iff (hA : ∀ x, A x ≠ x) (v : Fin 3 × Fin N) : αf A v = v ↔ v.1 = 2 := by
  constructor
  · intro h; by_contra hv
    rw [αf_of_ne A v hv] at h
    have := congrArg topNode h
    rw [topNode_embTop] at this
    exact hA _ this
  · intro hv; simp [αf, hv]
lemma βf_eq_self_iff (hB : ∀ x, B x ≠ x) (v : Fin 3 × Fin N) : βf B v = v ↔ v.1 = 0 := by
  constructor
  · intro h; by_contra hv
    rw [βf_of_ne B v hv] at h
    have := congrArg botNode h
    rw [botNode_embBot] at this
    exact hB _ this
  · intro hv; simp [βf, hv]

lemma adj_iff (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x) (u v : Fin 3 × Fin N) :
    (stackGraph A B).Adj u v ↔ u ≠ v ∧ (v = αf A u ∨ v = βf B u) := by
  rw [stackGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right (fun huv => ?_)
  constructor
  · rintro ((⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) | (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩))
    · left; rw [αf_embTop]
    · right; rw [βf_embBot]
    · left; rw [αf_embTop, hA]
    · right; rw [βf_embBot, hB]
  · rintro (rfl | rfl)
    · have hu : u.1 ≠ 2 := by
        intro h2; apply huv; simp [αf, h2]
      left; left
      exact ⟨topNode u, (embTop_topNode u hu).symm, by rw [αf_of_ne A u hu]⟩
    · have hu : u.1 ≠ 0 := by
        intro h0; apply huv; simp [βf, h0]
      left; right
      exact ⟨botNode u, (embBot_botNode u hu).symm, by rw [βf_of_ne B u hu]⟩

lemma reach_iff (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x) (u v : Fin 3 × Fin N) :
    (stackGraph A B).Reachable u v ↔ Reach (αf A) (βf B) u v := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    exact Relation.ReflTransGen.mono (fun w v hwv => ((adj_iff hA hB w v).1 hwv).2) u v h
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail w v' _ hst ih =>
      refine ih.trans ?_
      by_cases hwv : w = v'
      · subst hwv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((adj_iff hA hB _ _).2 ⟨hwv, hst⟩)

lemma outer_iff (hA : ∀ x, A x ≠ x) (hB : ∀ x, B x ≠ x) (v : Fin 3 × Fin N) :
    v.1 ≠ 1 ↔ (αf A v = v ∨ βf B v = v) := by
  rw [αf_eq_self_iff hA, βf_eq_self_iff hB]
  obtain ⟨c, p⟩ := v
  fin_cases c <;> simp

lemma partner_exists_V (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B)
    (u : Fin 3 × Fin N) (hu : u.1 ≠ 1) :
    ∃ v, Reach (αf A) (βf B) u v ∧ v ≠ u ∧ v.1 ≠ 1 := by
  have hAi : Function.Involutive (αf A) := αf_invol (fun x => (hA x).1)
  have hBi : Function.Involutive (βf B) := βf_invol (fun x => (hB x).1)
  have hfix := outer_iff (fun x => (hA x).2) (fun x => (hB x).2)
  have hu' : u.1 = 0 ∨ u.1 = 2 := by
    obtain ⟨c, p⟩ := u
    fin_cases c <;> simp_all
  rcases hu' with h0 | h2
  · obtain ⟨v, hr, hne, hv⟩ := partner_exists (hAi.toPerm _) (hBi.toPerm _) (fun x => hAi x)
      (fun x => hBi x) u (by simp [βf, h0])
      (by simpa [αf_eq_self_iff (fun x => (hA x).2)] using (show u.1 ≠ 2 by rw [h0]; decide))
    exact ⟨v, hr, hne, (hfix v).2 (by simpa using hv)⟩
  · obtain ⟨v, hr, hne, hv⟩ := partner_exists (hBi.toPerm _) (hAi.toPerm _) (fun x => hBi x)
      (fun x => hAi x) u (by simp [αf, h2])
      (by simpa [βf_eq_self_iff (fun x => (hB x).2)] using (show u.1 ≠ 0 by rw [h2]; decide))
    refine ⟨v, ?_, hne, (hfix v).2 ?_⟩
    · rw [reach_swap]; exact hr
    · simpa [or_comm] using hv

lemma partner_unique_V (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B)
    (u v w : Fin 3 × Fin N) (hu : u.1 ≠ 1) (hv : v.1 ≠ 1) (hw : w.1 ≠ 1)
    (huv : Reach (αf A) (βf B) u v) (huw : Reach (αf A) (βf B) u w) (hvu : v ≠ u) (hwu : w ≠ u) :
    v = w := by
  have hAi : Function.Involutive (αf A) := αf_invol (fun x => (hA x).1)
  have hBi : Function.Involutive (βf B) := βf_invol (fun x => (hB x).1)
  have hfix := outer_iff (fun x => (hA x).2) (fun x => (hB x).2)
  have hu' : u.1 = 0 ∨ u.1 = 2 := by
    obtain ⟨c, p⟩ := u
    fin_cases c <;> simp_all
  rcases hu' with h0 | h2
  · exact partner_unique (hAi.toPerm _) (hBi.toPerm _) (fun x => hAi x) (fun x => hBi x) u
      (by simp [βf, h0]) v w huv huw hvu hwu (by simpa using (hfix v).1 hv)
      (by simpa using (hfix w).1 hw)
  · exact partner_unique (hBi.toPerm _) (hAi.toPerm _) (fun x => hBi x) (fun x => hAi x) u
      (by simp [αf, h2]) v w ((reach_swap _ _ _ _).1 huv) ((reach_swap _ _ _ _).1 huw) hvu hwu
      (by simpa [or_comm] using (hfix v).1 hv) (by simpa [or_comm] using (hfix w).1 hw)

lemma rawComp_spec (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B) (x : Node N) :
    rawComp A B x ≠ x ∧
      (stackGraph A B).Reachable (embOuter x) (embOuter (rawComp A B x)) := by
  have hex : ∃ y, y ≠ x ∧ (stackGraph A B).Reachable (embOuter x) (embOuter y) := by
    obtain ⟨v, hr, hne, hv⟩ := partner_exists_V hA hB (embOuter x) (embOuter_fst_ne x)
    obtain ⟨y, rfl⟩ := exists_embOuter v hv
    exact ⟨y, fun h => hne (congrArg embOuter h),
      (reach_iff (fun x => (hA x).1) (fun x => (hB x).1) _ _).2 hr⟩
  unfold rawComp
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma rawComp_unique (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B) (x y : Node N)
    (hyx : y ≠ x) (hr : (stackGraph A B).Reachable (embOuter x) (embOuter y)) :
    y = rawComp A B x := by
  obtain ⟨h1, h2⟩ := rawComp_spec hA hB x
  apply embOuter_injective
  exact partner_unique_V hA hB (embOuter x) (embOuter y) (embOuter (rawComp A B x))
    (embOuter_fst_ne x) (embOuter_fst_ne y) (embOuter_fst_ne _)
    ((reach_iff (fun x => (hA x).1) (fun x => (hB x).1) _ _).1 hr)
    ((reach_iff (fun x => (hA x).1) (fun x => (hB x).1) _ _).1 h2)
    (fun h => hyx (embOuter_injective h)) (fun h => h1 (embOuter_injective h))

lemma rawComp_brauer (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B) :
    IsBrauerDiagram (rawComp A B) := by
  intro x
  obtain ⟨h1, h2⟩ := rawComp_spec hA hB x
  exact ⟨(rawComp_unique hA hB (rawComp A B x) x (Ne.symm h1) h2.symm).symm, h1⟩

end Graph


section Walled

def chi (r : ℕ) {N : ℕ} (x : Node N) : ℤ :=
  if x.isNorth then (if x.pos.val < r then 1 else -1) else (if x.pos.val < r then -1 else 1)

lemma walled_iff {r s : ℕ} (f : Node (r + s) → Node (r + s)) :
    IsWalled r s f ↔ ∀ x, chi r (f x) = - chi r x := by
  unfold IsWalled chi
  refine forall_congr' (fun x => ?_)
  generalize x.isNorth = a
  generalize (f x).isNorth = b
  generalize x.pos.val = p
  generalize (f x).pos.val = q
  cases a <;> cases b <;> by_cases hp : p < r <;> by_cases hq : q < r <;> simp [hp, hq]

variable {N : ℕ}

def phi (r : ℕ) (v : Fin 3 × Fin N) : ℤ :=
  if v.1 = 1 then (if v.2.val < r then -1 else 1) else (if v.2.val < r then 1 else -1)

def psi (r : ℕ) (v : Fin 3 × Fin N) : ℤ :=
  if v.1 = 0 then phi r v else if v.1 = 2 then - phi r v else 0

lemma phi_embTop (r : ℕ) (x : Node N) : phi r (embTop x) = chi r x := by
  rcases x with p | p <;> by_cases hp : p.val < r <;> simp [phi, chi, embTop, Node.isNorth, Node.pos, hp]
lemma phi_embBot (r : ℕ) (x : Node N) : phi r (embBot x) = - chi r x := by
  rcases x with p | p <;> by_cases hp : p.val < r <;> simp [phi, chi, embBot, Node.isNorth, Node.pos, hp]
lemma psi_embOuter (r : ℕ) (x : Node N) : psi r (embOuter x) = chi r x := by
  rcases x with p | p <;> by_cases hp : p.val < r <;>
    simp [psi, phi, chi, embOuter, Node.isNorth, Node.pos, hp]

lemma psi_eq (r : ℕ) (v : Fin 3 × Fin N) :
    psi r v = (if v.1 ≠ 2 then phi r v else 0) - (if v.1 ≠ 0 then phi r v else 0) := by
  obtain ⟨c, p⟩ := v
  fin_cases c <;> simp [psi]

variable {A B : Node N → Node N}

lemma phi_αf {r : ℕ} (hAw : ∀ x, chi r (A x) = - chi r x) (v : Fin 3 × Fin N) (hv : v.1 ≠ 2) :
    phi r (αf A v) = - phi r v := by
  have h1 : phi r v = chi r (topNode v) := by
    conv_lhs => rw [← embTop_topNode v hv]
    exact phi_embTop r _
  rw [αf_of_ne A v hv, phi_embTop, hAw, h1]

lemma phi_βf {r : ℕ} (hBw : ∀ x, chi r (B x) = - chi r x) (v : Fin 3 × Fin N) (hv : v.1 ≠ 0) :
    phi r (βf B v) = - phi r v := by
  have h1 : phi r v = - chi r (botNode v) := by
    conv_lhs => rw [← embBot_botNode v hv]
    exact phi_embBot r _
  rw [βf_of_ne B v hv, phi_embBot, hBw, h1]

lemma sum_psi (r : ℕ) (hAw : ∀ x, chi r (A x) = - chi r x) (hBw : ∀ x, chi r (B x) = - chi r x)
    (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B) (O : Finset (Fin 3 × Fin N))
    (hOα : ∀ w ∈ O, αf A w ∈ O) (hOβ : ∀ w ∈ O, βf B w ∈ O) : ∑ w ∈ O, psi r w = 0 := by
  have h1 : ∑ w ∈ O, (if w.1 ≠ 2 then phi r w else 0) = 0 := by
    refine Finset.sum_involution (fun w _ => αf A w) ?_ ?_ (fun w hw => hOα w hw)
      (fun w _ => αf_invol (fun x => (hA x).1) w)
    · intro w _
      by_cases hw : w.1 = 2
      · simp [hw, αf]
      · simp [hw, αf_fst_ne A w hw, phi_αf hAw w hw]
    · intro w _ hne
      have hw : w.1 ≠ 2 := by intro h; simp [h] at hne
      exact fun h => hw ((αf_eq_self_iff (fun x => (hA x).2) w).1 h)
  have h2 : ∑ w ∈ O, (if w.1 ≠ 0 then phi r w else 0) = 0 := by
    refine Finset.sum_involution (fun w _ => βf B w) ?_ ?_ (fun w hw => hOβ w hw)
      (fun w _ => βf_invol (fun x => (hB x).1) w)
    · intro w _
      by_cases hw : w.1 = 0
      · simp [hw, βf]
      · simp [hw, βf_fst_ne B w hw, phi_βf hBw w hw]
    · intro w _ hne
      have hw : w.1 ≠ 0 := by intro h; simp [h] at hne
      exact fun h => hw ((βf_eq_self_iff (fun x => (hB x).2) w).1 h)
  rw [Finset.sum_congr rfl (fun w _ => psi_eq r w), Finset.sum_sub_distrib, h1, h2, sub_zero]

end Walled

lemma rawComp_walled {r s : ℕ} (A B : WalledDiagram r s) : IsWalled r s (rawComp A.1 B.1) := by
  classical
  have hA := A.2.1
  have hB := B.2.1
  have hAw := (walled_iff A.1).1 A.2.2
  have hBw := (walled_iff B.1).1 B.2.2
  have hA' : ∀ x, A.1 (A.1 x) = x := fun x => (hA x).1
  have hB' : ∀ x, B.1 (B.1 x) = x := fun x => (hB x).1
  rw [walled_iff]
  intro x
  let O : Finset (Fin 3 × Fin (r + s)) :=
    Finset.univ.filter (fun w => (stackGraph A.1 B.1).Reachable (embOuter x) w)
  have hOα : ∀ w ∈ O, αf A.1 w ∈ O := by
    intro w hw
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans ((reach_iff hA' hB' _ _).2 (Relation.ReflTransGen.single (Or.inl rfl)))
  have hOβ : ∀ w ∈ O, βf B.1 w ∈ O := by
    intro w hw
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans ((reach_iff hA' hB' _ _).2 (Relation.ReflTransGen.single (Or.inr rfl)))
  have hsum := sum_psi r hAw hBw hA hB O hOα hOβ
  obtain ⟨h1, h2⟩ := rawComp_spec hA hB x
  rw [Finset.sum_eq_add_of_mem (embOuter x) (embOuter (rawComp A.1 B.1 x))
    (by simp [O]) (by simp [O, h2]) (fun h => h1 (embOuter_injective h).symm) ?_] at hsum
  · rw [psi_embOuter, psi_embOuter] at hsum
    linarith
  · rintro c hc ⟨hc1, hc2⟩
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hc' : c.1 = 1
    · simp [psi, hc']
    · exfalso
      obtain ⟨y, rfl⟩ := exists_embOuter c hc'
      have hyx : y ≠ x := fun h => hc1 (by rw [h])
      exact hc2 (by rw [← rawComp_unique hA hB x y hyx hc])

lemma comp_val {r s : ℕ} (A B : WalledDiagram r s) :
    (WalledDiagram.comp A B).1 = rawComp A.1 B.1 := by
  have hb : IsBrauerDiagram (rawComp A.1 B.1) := rawComp_brauer A.2.1 B.2.1
  have hw : IsWalled r s (rawComp A.1 B.1) := rawComp_walled A B
  have e1 : A.toBrauer.comp B.toBrauer = ⟨rawComp A.1 B.1, hb⟩ := by
    unfold BrauerDiagram.comp
    exact dif_pos hb
  have e2 : (WalledDiagram.ofPairing (rawComp A.1 B.1) : WalledDiagram r s) =
      ⟨rawComp A.1 B.1, hb, hw⟩ := by
    unfold WalledDiagram.ofPairing
    exact dif_pos ⟨hb, hw⟩
  have e : WalledDiagram.comp A B = (⟨rawComp A.1 B.1, hb, hw⟩ : WalledDiagram r s) := by
    unfold WalledDiagram.comp
    rw [e1]
    exact e2
  exact congrArg (fun D : WalledDiagram r s => D.1) e


section Count
variable {N n : ℕ}

def Lab (i k j : Fin N → Fin n) (v : Fin 3 × Fin N) : Fin n :=
  if v.1 = 0 then i v.2 else if v.1 = 1 then k v.2 else j v.2

def outerLab (i j : Fin N → Fin n) (v : Fin 3 × Fin N) : Fin n :=
  if v.1 = 0 then i v.2 else j v.2

lemma Lab_of_ne (i k j : Fin N → Fin n) (v : Fin 3 × Fin N) (hv : v.1 ≠ 1) :
    Lab i k j v = outerLab i j v := by
  simp [Lab, outerLab, hv]

lemma elim_top (i k j : Fin N → Fin n) (x : Node N) : Sum.elim i k x = Lab i k j (embTop x) := by
  cases x <;> simp [Lab, embTop]
lemma elim_bot (i k j : Fin N → Fin n) (x : Node N) : Sum.elim k j x = Lab i k j (embBot x) := by
  cases x <;> simp [Lab, embBot]
lemma elim_outer (i j : Fin N → Fin n) (x : Node N) :
    Sum.elim i j x = outerLab i j (embOuter x) := by
  cases x <;> simp [outerLab, embOuter]

variable {A B : Node N → Node N}

lemma good_iff (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x) (i k j : Fin N → Fin n) :
    ((∀ x, Sum.elim i k x = Sum.elim i k (A x)) ∧ (∀ x, Sum.elim k j x = Sum.elim k j (B x))) ↔
    ∀ u v, (stackGraph A B).Reachable u v → Lab i k j u = Lab i k j v := by
  constructor
  · rintro ⟨hP, hQ⟩ u v huv
    rw [reach_iff hA hB] at huv
    induction huv with
    | refl => rfl
    | @tail w v' _ hst ih =>
      rw [ih]
      rcases hst with rfl | rfl
      · by_cases hw : w.1 = 2
        · simp [αf, hw]
        · rw [αf_of_ne A w hw, ← elim_top i k j, ← hP, elim_top i k j, embTop_topNode w hw]
      · by_cases hw : w.1 = 0
        · simp [βf, hw]
        · rw [βf_of_ne B w hw, ← elim_bot i k j, ← hQ, elim_bot i k j, embBot_botNode w hw]
  · intro hG
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [elim_top i k j, elim_top i k j]
      apply hG
      rw [reach_iff hA hB, ← αf_embTop]
      exact Relation.ReflTransGen.single (Or.inl rfl)
    · rw [elim_bot i k j, elim_bot i k j]
      apply hG
      rw [reach_iff hA hB, ← βf_embBot]
      exact Relation.ReflTransGen.single (Or.inr rfl)

lemma consistent_iff (hA : IsBrauerDiagram A) (hB : IsBrauerDiagram B) (i j : Fin N → Fin n) :
    (∀ x, Sum.elim i j x = Sum.elim i j (rawComp A B x)) ↔
    ∀ w v : Fin 3 × Fin N, w.1 ≠ 1 → v.1 ≠ 1 → (stackGraph A B).Reachable w v →
      outerLab i j w = outerLab i j v := by
  constructor
  · intro h w v hw hv hwv
    obtain ⟨x, rfl⟩ := exists_embOuter w hw
    obtain ⟨y, rfl⟩ := exists_embOuter v hv
    rw [← elim_outer, ← elim_outer]
    by_cases hyx : y = x
    · rw [hyx]
    · rw [rawComp_unique hA hB x y hyx hwv]
      exact h x
  · intro h x
    rw [elim_outer, elim_outer]
    exact h _ _ (embOuter_fst_ne _) (embOuter_fst_ne _) (rawComp_spec hA hB x).2

lemma card_good (i j : Fin N → Fin n)
    (hcons : ∀ w v : Fin 3 × Fin N, w.1 ≠ 1 → v.1 ≠ 1 → (stackGraph A B).Reachable w v →
      outerLab i j w = outerLab i j v) :
    Nat.card {k : Fin N → Fin n //
      ∀ u v, (stackGraph A B).Reachable u v → Lab i k j u = Lab i k j v} = n ^ loops A B := by
  classical
  set G := stackGraph A B with hG
  let C0 := {c : G.ConnectedComponent // ∀ v, G.connectedComponentMk v = c → v.1 = 1}
  have hloops : loops A B = Nat.card C0 := rfl
  rw [hloops, show n ^ Nat.card C0 = Nat.card (C0 → Fin n) by
    rw [Nat.card_fun]; simp]
  apply Nat.card_congr
  have hw : ∀ c : G.ConnectedComponent, ¬ (∀ v, G.connectedComponentMk v = c → v.1 = 1) →
      ∃ v, G.connectedComponentMk v = c ∧ v.1 ≠ 1 := by
    intro c hc
    obtain ⟨v, hv⟩ := not_forall.1 hc
    exact ⟨v, (Classical.not_imp.1 hv).1, (Classical.not_imp.1 hv).2⟩
  let Fc : (C0 → Fin n) → G.ConnectedComponent → Fin n := fun h c =>
    if hc : (∀ v, G.connectedComponentMk v = c → v.1 = 1) then h ⟨c, hc⟩
    else outerLab i j (Classical.choose (hw c hc))
  have hFc_outer : ∀ h v, v.1 ≠ 1 → Fc h (G.connectedComponentMk v) = outerLab i j v := by
    intro h v hv
    have hc : ¬ (∀ w, G.connectedComponentMk w = G.connectedComponentMk v → w.1 = 1) :=
      fun H => hv (H v rfl)
    simp only [Fc, dif_neg hc]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (hw _ hc)
    exact hcons _ _ h2 hv (SimpleGraph.ConnectedComponent.exact h1)
  refine
    { toFun := fun k => fun c => k.1 (Quot.out c.1).2
      invFun := fun h => ⟨fun p => Fc h (G.connectedComponentMk (1, p)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have key : ∀ v, Lab i (fun p => Fc h (G.connectedComponentMk (1, p))) j v =
        Fc h (G.connectedComponentMk v) := by
      intro v
      by_cases hv : v.1 = 1
      · have : v = (1, v.2) := Prod.ext hv rfl
        conv_rhs => rw [this]
        simp [Lab, hv]
      · rw [Lab_of_ne _ _ _ _ hv, hFc_outer h v hv]
    intro u v huv
    rw [key, key, SimpleGraph.ConnectedComponent.sound huv]
  · rintro ⟨k, hk⟩
    apply Subtype.ext
    funext p
    simp only
    by_cases hc : ∀ v, G.connectedComponentMk v = G.connectedComponentMk (1, p) → v.1 = 1
    · simp only [Fc, dif_pos hc]
      have hmk : G.connectedComponentMk (Quot.out (G.connectedComponentMk (1, p))) =
          G.connectedComponentMk (1, p) := Quot.out_eq _
      have hw1 := hc _ hmk
      have := hk _ (1, p) (SimpleGraph.ConnectedComponent.exact hmk)
      simpa [Lab, hw1] using this
    · simp only [Fc, dif_neg hc]
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hw _ hc)
      have := hk _ (1, p) (SimpleGraph.ConnectedComponent.exact h1)
      rw [Lab_of_ne _ _ _ _ h2] at this
      simpa [Lab] using this
  · intro h
    funext c
    obtain ⟨c, hc⟩ := c
    simp only
    have hmk : G.connectedComponentMk (Quot.out c) = c := Quot.out_eq c
    have h1 : (Quot.out c).1 = 1 := hc _ hmk
    have : ((1 : Fin 3), (Quot.out c).2) = Quot.out c := Prod.ext h1.symm rfl
    rw [this, hmk]
    simp only [Fc, dif_pos hc]

end Count

theorem diagOp_mul (n : ℕ) {r s : ℕ} (A B : WalledDiagram r s) :
    diagOp n A * diagOp n B = ((n : ℂ) ^ loops A.1 B.1) • diagOp n (WalledDiagram.comp A B) := by
  classical
  have hA := A.2.1
  have hB := B.2.1
  have hA' : ∀ x, A.1 (A.1 x) = x := fun x => (hA x).1
  have hB' : ∀ x, B.1 (B.1 x) = x := fun x => (hB x).1
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hL : ∀ k, diagOp n A i k * diagOp n B k j =
      if (∀ u v, (stackGraph A.1 B.1).Reachable u v → Lab i k j u = Lab i k j v) then 1 else 0 := by
    intro k
    by_cases hg : (∀ u v, (stackGraph A.1 B.1).Reachable u v → Lab i k j u = Lab i k j v)
    · rw [if_pos hg]
      obtain ⟨hP, hQ⟩ := (good_iff hA' hB' i k j).2 hg
      simp only [diagOp, Matrix.of_apply, if_pos hP, if_pos hQ, mul_one]
    · rw [if_neg hg]
      have : ¬ ((∀ x, Sum.elim i k x = Sum.elim i k (A.1 x)) ∧
          (∀ x, Sum.elim k j x = Sum.elim k j (B.1 x))) :=
        fun h => hg ((good_iff hA' hB' i k j).1 h)
      by_cases h1 : ∀ x, Sum.elim i k x = Sum.elim i k (A.1 x)
      · by_cases h2 : ∀ x, Sum.elim k j x = Sum.elim k j (B.1 x)
        · exact absurd ⟨h1, h2⟩ this
        · simp only [diagOp, Matrix.of_apply, if_neg h2, mul_zero]
      · simp only [diagOp, Matrix.of_apply, if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hL k), Finset.sum_boole]
  have hR : diagOp n (WalledDiagram.comp A B) i j =
      if (∀ x, Sum.elim i j x = Sum.elim i j (rawComp A.1 B.1 x)) then 1 else 0 := by
    simp only [diagOp, Matrix.of_apply, comp_val]
  rw [hR]
  by_cases hcons : ∀ w v : Fin 3 × Fin (r + s), w.1 ≠ 1 → v.1 ≠ 1 →
      (stackGraph A.1 B.1).Reachable w v → outerLab i j w = outerLab i j v
  · rw [if_pos ((consistent_iff hA hB i j).2 hcons), mul_one]
    have := card_good i j hcons
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [this]
    push_cast
    rfl
  · rw [if_neg (fun h => hcons ((consistent_iff hA hB i j).1 h)), mul_zero]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    apply hcons
    intro w v hw hv hwv
    rw [← Lab_of_ne i k j w hw, ← Lab_of_ne i k j v hv]
    exact hk w v hwv


section Indep

def enc {N : ℕ} : Node N → ℕ
  | Sum.inl p => p.val
  | Sum.inr p => N + p.val

lemma enc_injective {N : ℕ} : Function.Injective (enc : Node N → ℕ) := by
  rintro (p | p) (q | q) h <;> simp only [enc] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exfalso; have := p.isLt; omega
  · exfalso; have := q.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma exists_label {N n : ℕ} (hN : N ≤ n) (f : Node N → Node N) (hf : IsBrauerDiagram f) :
    ∃ ℓ : Node N → Fin n, (∀ x, ℓ (f x) = ℓ x) ∧ (∀ x y, ℓ x = ℓ y → y = x ∨ y = f x) := by
  classical
  let R : Finset (Node N) := Finset.univ.filter (fun x => enc x < enc (f x))
  have hne : ∀ x, enc x ≠ enc (f x) := fun x h => (hf x).2 (enc_injective h).symm
  have hR : R.card ≤ N := by
    have h1 : R.card ≤ (Finset.univ.filter (fun x => ¬ enc x < enc (f x))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [(hf x).1]; omega
      · intro x _ y _ h
        have := congrArg f h
        rwa [(hf x).1, (hf y).1] at this
    have h2 : (Finset.univ.filter (fun x : Node N => enc x < enc (f x))).card +
        (Finset.univ.filter (fun x : Node N => ¬ enc x < enc (f x))).card = N + N := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]
    have h3 : R.card = (Finset.univ.filter (fun x : Node N => enc x < enc (f x))).card := rfl
    omega
  let rep : Node N → Node N := fun x => if enc x < enc (f x) then x else f x
  have hrep : ∀ x, rep x ∈ R := by
    intro x
    simp only [R, rep, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · rw [(hf x).1]; have := hne x; omega
  refine ⟨fun x => Fin.castLE (hR.trans hN) (R.equivFin ⟨rep x, hrep x⟩), ?_, ?_⟩
  · intro x
    have : rep (f x) = rep x := by
      simp only [rep, (hf x).1]
      by_cases h : enc x < enc (f x)
      · rw [if_neg (by omega), if_pos h]
      · rw [if_pos (by have := hne x; omega), if_neg h]
    simp only [this]
  · intro x y h
    have h' := Fin.castLE_injective _ h
    have h'' := R.equivFin.injective h'
    have hxy : rep x = rep y := congrArg Subtype.val h''
    simp only [rep] at hxy
    split_ifs at hxy with h1 h2 h2
    · left; exact hxy.symm
    · right; rw [hxy, (hf y).1]
    · right; exact hxy.symm
    · left
      have := congrArg f hxy
      rwa [(hf x).1, (hf y).1, eq_comm] at this

lemma diagOp_label {n r s : ℕ} (D D' : WalledDiagram r s) (ℓ : Node (r + s) → Fin n)
    (h1 : ∀ x, ℓ (D.1 x) = ℓ x) (h2 : ∀ x y, ℓ x = ℓ y → y = x ∨ y = D.1 x) :
    diagOp n D' (fun p => ℓ (Sum.inl p)) (fun p => ℓ (Sum.inr p)) = if D' = D then 1 else 0 := by
  have hel : Sum.elim (fun p => ℓ (Sum.inl p)) (fun p => ℓ (Sum.inr p)) = ℓ := by
    funext x; cases x <;> rfl
  simp only [diagOp, Matrix.of_apply, hel]
  by_cases hD : D' = D
  · subst hD; simp [h1]
  · rw [if_neg hD, if_neg]
    intro hall
    apply hD
    apply Subtype.ext
    funext x
    rcases h2 x (D'.1 x) (hall x) with h | h
    · exact absurd h (D'.2.1 x).2
    · exact h

noncomputable def Φ (n : ℕ) {r s : ℕ} (v : WalledDiagram r s → ℂ) : Op n (r + s) :=
  ∑ D, v D • diagOp n D

lemma Φ_eq_zero {n r s : ℕ} (h : r + s ≤ n) (v : WalledDiagram r s → ℂ) (hv : Φ n v = 0) :
    v = 0 := by
  classical
  funext D
  obtain ⟨ℓ, h1, h2⟩ := exists_label h D.1 D.2.1
  have := congrFun (congrFun hv (fun p => ℓ (Sum.inl p))) (fun p => ℓ (Sum.inr p))
  simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, diagOp_label D _ ℓ h1 h2, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.zero_apply] at this
  exact this

lemma Φ_add {n r s : ℕ} (v w : WalledDiagram r s → ℂ) : Φ n (v + w) = Φ n v + Φ n w := by
  simp [Φ, add_smul, Finset.sum_add_distrib]

lemma Φ_smul {n r s : ℕ} (c : ℂ) (v : WalledDiagram r s → ℂ) : Φ n (c • v) = c • Φ n v := by
  simp [Φ, mul_smul, Finset.smul_sum]

lemma Φ_zero {n r s : ℕ} : Φ n (0 : WalledDiagram r s → ℂ) = 0 := by
  simp [Φ]

lemma diagOp_one (n r s : ℕ) : diagOp n (WalledDiagram.one r s) = 1 := by
  ext i j
  simp only [diagOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos]
    intro x; cases x <;> rfl
  · rw [if_neg hij, if_neg]
    intro h
    apply hij
    funext p
    exact h (Sum.inl p)

lemma Φ_single {n r s : ℕ} : Φ n (Pi.single (WalledDiagram.one r s) (1 : ℂ)) = 1 := by
  classical
  simp only [Φ]
  rw [Finset.sum_eq_single (WalledDiagram.one r s)]
  · simp [diagOp_one]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

end Indep

section Alg

noncomputable def T (n r s : ℕ) : Subalgebra ℂ (Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) where
  carrier := {x | ∃ y : Op n (r + s), ∀ v, Φ n (x *ᵥ v) = y * Φ n v}
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩
    exact ⟨y₁ * y₂, fun v => by rw [← Matrix.mulVec_mulVec, h₁, h₂, mul_assoc]⟩
  one_mem' := ⟨1, fun v => by rw [Matrix.one_mulVec, one_mul]⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, h₁⟩ ⟨y₂, h₂⟩
    exact ⟨y₁ + y₂, fun v => by rw [Matrix.add_mulVec, Φ_add, h₁, h₂, add_mul]⟩
  zero_mem' := ⟨0, fun v => by rw [Matrix.zero_mulVec, Φ_zero, zero_mul]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨c • 1, fun v => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, Φ_smul,
      smul_mul_assoc, one_mul]

lemma leftMul_mem (n : ℕ) {r s : ℕ} (A : WalledDiagram r s) : leftMul ℂ (n : ℂ) A ∈ T n r s := by
  classical
  refine ⟨diagOp n A, fun v => ?_⟩
  have key : ∀ B, ∑ C, (leftMul ℂ (n:ℂ) A C B * v B) • diagOp n C =
      v B • (diagOp n A * diagOp n B) := by
    intro B
    rw [diagOp_mul]
    simp only [leftMul, ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, smul_smul]
    rw [mul_comm]
  calc Φ n (leftMul ℂ (n:ℂ) A *ᵥ v) = ∑ C, ∑ B, (leftMul ℂ (n:ℂ) A C B * v B) • diagOp n C := by
        simp only [Φ, Matrix.mulVec, dotProduct, Finset.sum_smul]
    _ = ∑ B, ∑ C, (leftMul ℂ (n:ℂ) A C B * v B) • diagOp n C := Finset.sum_comm
    _ = ∑ B, v B • (diagOp n A * diagOp n B) := Finset.sum_congr rfl (fun B _ => key B)
    _ = diagOp n A * Φ n v := by simp only [Φ, Finset.mul_sum, Matrix.mul_smul]

lemma adjoin_le_T (n r s : ℕ) : walledBrauerSubalgebra ℂ r s (n : ℂ) ≤ T n r s :=
  Algebra.adjoin_le (by rintro _ ⟨A, rfl⟩; exact leftMul_mem n A)

end Alg

end P2M_4d8afaa6

open P2M_4d8afaa6 in
theorem solution (n r s : ℕ) (h : r + s ≤ n) : Function.Injective (sigma n r s) := by
  classical
  refine (injective_iff_map_eq_zero (sigma n r s)).2 (fun x hx => ?_)
  let x' : ↥(walledBrauerSubalgebra ℂ r s (n : ℂ)) := x
  obtain ⟨y, hy⟩ := adjoin_le_T n r s x'.2
  have hsig : sigma n r s x = Φ n (x'.1 *ᵥ Pi.single (WalledDiagram.one r s) 1) := by
    simp only [sigma, LinearMap.coe_mk, AddHom.coe_mk, Φ, Matrix.mulVec_single_one]
    rfl
  have hy0 : y = 0 := by
    have := hy (Pi.single (WalledDiagram.one r s) 1)
    rw [← hsig, hx, Φ_single, mul_one] at this
    exact this.symm
  have hcol : ∀ v, x'.1 *ᵥ v = 0 := by
    intro v
    apply Φ_eq_zero h
    rw [hy v, hy0, zero_mul]
  have hx0 : x'.1 = 0 := by
    ext D B
    have := congrFun (hcol (Pi.single B 1)) D
    simpa [Matrix.mulVec_single_one] using this
  exact Subtype.ext hx0
