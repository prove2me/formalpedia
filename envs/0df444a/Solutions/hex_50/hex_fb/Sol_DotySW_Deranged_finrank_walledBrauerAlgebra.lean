-- Prove2me | solution 1 for DotySW.Deranged.finrank_walledBrauerAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:59:07.438141+00:00
-- url     : https://prove2.me/submissions/b2750721-7053-40d5-9209-8e45524b860b

import Mathlib
import Definitions.hex_d9.hex_2e.Def_WalledBrauer_Blocks_Algebra

open WalledBrauer.Blocks
open scoped Matrix

namespace P2M_50fb65bd

abbrev Op (n N : ℕ) : Type := Matrix (Fin N → Fin n) (Fin N → Fin n) ℂ

def diagOp (n : ℕ) {r s : ℕ} (D : WalledDiagram r s) : Op n (r + s) :=
  Matrix.of fun i j => if ∀ x, Sum.elim i j x = Sum.elim i j (D.1 x) then 1 else 0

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

section Assoc

lemma Φ_pi_single {n r s : ℕ} (X : WalledDiagram r s) (c : ℂ) :
    Φ n (Pi.single X c) = c • diagOp n X := by
  classical
  simp only [Φ]
  rw [Finset.sum_eq_single X]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Φ_sub {n r s : ℕ} (v w : WalledDiagram r s → ℂ) : Φ n (v - w) = Φ n v - Φ n w := by
  simp [Φ, sub_smul, Finset.sum_sub_distrib]

theorem comp_assoc_loops {r s : ℕ} (A B D : WalledDiagram r s) :
    WalledDiagram.comp A (WalledDiagram.comp B D) = WalledDiagram.comp (WalledDiagram.comp A B) D ∧
    loops B.1 D.1 + loops A.1 (WalledDiagram.comp B D).1 =
      loops A.1 B.1 + loops (WalledDiagram.comp A B).1 D.1 := by
  classical
  have h1 := Matrix.mul_assoc (diagOp (r + s + 2) A) (diagOp (r + s + 2) B) (diagOp (r + s + 2) D)
  rw [diagOp_mul, diagOp_mul, Matrix.smul_mul, diagOp_mul, smul_smul, Matrix.mul_smul,
    diagOp_mul, smul_smul] at h1
  set X := WalledDiagram.comp (WalledDiagram.comp A B) D with hX
  set Y := WalledDiagram.comp A (WalledDiagram.comp B D) with hY
  set c1 : ℂ := ((r + s + 2 : ℕ) : ℂ) ^ loops A.1 B.1 * ((r + s + 2 : ℕ) : ℂ) ^ loops (WalledDiagram.comp A B).1 D.1
  set c2 : ℂ := ((r + s + 2 : ℕ) : ℂ) ^ loops B.1 D.1 * ((r + s + 2 : ℕ) : ℂ) ^ loops A.1 (WalledDiagram.comp B D).1
  have hv : Φ (r + s + 2) (Pi.single X c1 - Pi.single Y c2) = 0 := by
    rw [Φ_sub, Φ_pi_single, Φ_pi_single, h1, sub_self]
  have h0 := Φ_eq_zero (by omega) _ hv
  have hc1 : c1 ≠ 0 := by
    simp only [c1]
    apply mul_ne_zero <;> apply pow_ne_zero <;> exact_mod_cast (by omega : r + s + 2 ≠ 0)
  have hXY : X = Y := by
    by_contra hne
    have := congrFun h0 X
    simp [Pi.single_apply, hne] at this
    exact hc1 this
  refine ⟨hXY.symm, ?_⟩
  have := congrFun h0 X
  rw [← hXY] at this
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.zero_apply, sub_eq_zero] at this
  simp only [c1, c2, ← pow_add] at this
  have h2 : (r + s + 2) ^ (loops A.1 B.1 + loops (WalledDiagram.comp A B).1 D.1) =
      (r + s + 2) ^ (loops B.1 D.1 + loops A.1 (WalledDiagram.comp B D).1) := by
    exact_mod_cast this
  exact (Nat.pow_right_injective (by omega : 2 ≤ r + s + 2) h2).symm

end Assoc

section Alg

variable {r s : ℕ} {δ : ℂ}

/-- underlying matrix -/
def val (x : WalledBrauerAlgebra ℂ r s δ) : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ :=
  (show ↥(walledBrauerSubalgebra ℂ r s δ) from x).1

lemma val_injective : Function.Injective (val : WalledBrauerAlgebra ℂ r s δ → _) := by
  intro x y h
  exact Subtype.ext h

lemma val_mul (x y : WalledBrauerAlgebra ℂ r s δ) : val (x * y) = val x * val y := rfl
lemma val_smul (c : ℂ) (x : WalledBrauerAlgebra ℂ r s δ) : val (c • x) = c • val x := rfl
lemma val_one : val (1 : WalledBrauerAlgebra ℂ r s δ) = 1 := rfl
lemma val_diag (A : WalledDiagram r s) : val (diag A : WalledBrauerAlgebra ℂ r s δ) = leftMul ℂ δ A := rfl

theorem diag_mul (A B : WalledDiagram r s) :
    (diag A : WalledBrauerAlgebra ℂ r s δ) * diag B =
      δ ^ loops A.1 B.1 • diag (WalledDiagram.comp A B) := by
  classical
  apply val_injective
  rw [val_mul, val_smul, val_diag, val_diag, val_diag]
  ext C D
  simp only [Matrix.mul_apply, Matrix.smul_apply, leftMul, smul_eq_mul]
  rw [Finset.sum_eq_single (WalledDiagram.comp B D)]
  · obtain ⟨h1, h2⟩ := comp_assoc_loops A B D
    simp only [if_true]
    rw [h1]
    by_cases hC : WalledDiagram.comp (WalledDiagram.comp A B) D = C
    · rw [if_pos hC, if_pos hC, ← pow_add, ← pow_add, add_comm, h2]
    · rw [if_neg hC, if_neg hC]; simp
  · intro E _ hE
    rw [if_neg (Ne.symm hE)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

end Alg


section Explicit

variable {N : ℕ}

def permFun (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl i => Sum.inr (σ i)
  | Sum.inr j => Sum.inl (σ.symm j)

def EFun (i j : Fin N) : Node N → Node N
  | Sum.inl u => if u = i then Sum.inl j else if u = j then Sum.inl i else Sum.inr u
  | Sum.inr u => if u = i then Sum.inr j else if u = j then Sum.inr i else Sum.inl u

lemma permFun_inl (σ : Equiv.Perm (Fin N)) (i : Fin N) : permFun σ (Sum.inl i) = Sum.inr (σ i) := rfl
lemma permFun_inr (σ : Equiv.Perm (Fin N)) (i : Fin N) : permFun σ (Sum.inr i) = Sum.inl (σ.symm i) := rfl

lemma EFun_inl (i j u : Fin N) :
    EFun i j (Sum.inl u) = if u = i then Sum.inl j else if u = j then Sum.inl i else Sum.inr u := rfl
lemma EFun_inr (i j u : Fin N) :
    EFun i j (Sum.inr u) = if u = i then Sum.inr j else if u = j then Sum.inr i else Sum.inl u := rfl

end Explicit

variable {r s : ℕ}

def WallPres (σ : Equiv.Perm (Fin (r + s))) : Prop := ∀ i, (σ i).val < r ↔ i.val < r

lemma WallPres.symm' {σ : Equiv.Perm (Fin (r + s))} (hσ : WallPres σ) (j : Fin (r + s)) :
    (σ.symm j).val < r ↔ j.val < r := by
  have := hσ (σ.symm j)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

lemma perm_val (σ : Equiv.Perm (Fin (r + s))) (hσ : WallPres σ) :
    (WalledDiagram.perm σ).1 = permFun σ := by
  have hb : IsBrauerDiagram (permFun σ) := by
    intro x; cases x <;> simp [permFun]
  have hw : IsWalled r s (permFun σ) := by
    intro x
    cases x with
    | inl i => simp [permFun, Node.isNorth, Node.pos, hσ i]
    | inr j => simp [permFun, Node.isNorth, Node.pos, hσ.symm' j]
  have key : ∀ (f : Node (r+s) → Node (r+s)) (inst : Decidable (IsBrauerDiagram f ∧ IsWalled r s f)),
      f = permFun σ →
      (@dite (WalledDiagram r s) (IsBrauerDiagram f ∧ IsWalled r s f) inst (fun h => ⟨f, h⟩)
        (fun _ => WalledDiagram.one r s)).1 = permFun σ := by
    rintro f inst rfl
    cases inst with
    | isTrue h => rfl
    | isFalse h => exact absurd ⟨hb, hw⟩ h
  unfold WalledDiagram.perm WalledDiagram.ofPairing
  apply key
  funext x; cases x <;> rfl

lemma E_val (i j : Fin (r + s)) (hi : i.val < r) (hj : r ≤ j.val) :
    (WalledDiagram.E i j).1 = EFun i j := by
  have hij : i ≠ j := by intro h; rw [h] at hi; omega
  have hb : IsBrauerDiagram (EFun i j) := by
    intro x
    cases x with
    | inl u =>
      by_cases h1 : u = i
      · subst h1; simp [EFun, hij, hij.symm]
      · by_cases h2 : u = j
        · subst h2; simp [EFun, hij, hij.symm]
        · simp [EFun, h1, h2]
    | inr u =>
      by_cases h1 : u = i
      · subst h1; simp [EFun, hij, hij.symm]
      · by_cases h2 : u = j
        · subst h2; simp [EFun, hij, hij.symm]
        · simp [EFun, h1, h2]
  have hw : IsWalled r s (EFun i j) := by
    intro x
    cases x with
    | inl u =>
      by_cases h1 : u = i
      · subst h1; simp [EFun, Node.isNorth, Node.pos]; omega
      · by_cases h2 : u = j
        · subst h2; simp [EFun, h1, Node.isNorth, Node.pos]; omega
        · simp [EFun, h1, h2, Node.isNorth, Node.pos]
    | inr u =>
      by_cases h1 : u = i
      · subst h1; simp [EFun, Node.isNorth, Node.pos]; omega
      · by_cases h2 : u = j
        · subst h2; simp [EFun, h1, Node.isNorth, Node.pos]; omega
        · simp [EFun, h1, h2, Node.isNorth, Node.pos]
  have key : ∀ (f : Node (r+s) → Node (r+s)) (inst : Decidable (IsBrauerDiagram f ∧ IsWalled r s f)),
      f = EFun i j →
      (@dite (WalledDiagram r s) (IsBrauerDiagram f ∧ IsWalled r s f) inst (fun h => ⟨f, h⟩)
        (fun _ => WalledDiagram.one r s)).1 = EFun i j := by
    rintro f inst rfl
    cases inst with
    | isTrue h => rfl
    | isFalse h => exact absurd ⟨hb, hw⟩ h
  unfold WalledDiagram.E WalledDiagram.ofPairing
  apply key
  funext x; cases x <;> simp only [EFun] <;> split_ifs <;> rfl

lemma one_eq_perm : WalledDiagram.one r s = WalledDiagram.perm 1 := by
  apply Subtype.ext
  rw [perm_val 1 (fun i => Iff.rfl)]
  funext x; cases x <;> rfl


section Paths

variable {N : ℕ} {A B : Node N → Node N}

lemma embTop_inj : Function.Injective (embTop : Node N → Fin 3 × Fin N) := by
  intro x y h
  cases x <;> cases y <;> simp_all [embTop]

lemma embBot_inj : Function.Injective (embBot : Node N → Fin 3 × Fin N) := by
  intro x y h
  cases x <;> cases y <;> simp_all [embBot]

lemma reach_top (hA : IsBrauerDiagram A) (x : Node N) :
    (stackGraph A B).Reachable (embTop x) (embTop (A x)) := by
  apply SimpleGraph.Adj.reachable
  rw [stackGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => (hA x).2 (embTop_inj h).symm, Or.inl (Or.inl ⟨x, rfl, rfl⟩)⟩

lemma reach_bot (hB : IsBrauerDiagram B) (x : Node N) :
    (stackGraph A B).Reachable (embBot x) (embBot (B x)) := by
  apply SimpleGraph.Adj.reachable
  rw [stackGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => (hB x).2 (embBot_inj h).symm, Or.inl (Or.inr ⟨x, rfl, rfl⟩)⟩

lemma embOuter_inl (i : Fin N) : embOuter (Sum.inl i) = embTop (Sum.inl i) := rfl
lemma embOuter_inr (i : Fin N) : embOuter (Sum.inr i) = embBot (Sum.inr i) := rfl
lemma embTop_inr (i : Fin N) : embTop (Sum.inr i) = embBot (Sum.inl i) := rfl

lemma inv {f : Node N → Node N} (hf : IsBrauerDiagram f) (x : Node N) : f (f x) = x := (hf x).1
lemma fpf {f : Node N → Node N} (hf : IsBrauerDiagram f) (x : Node N) : f x ≠ x := (hf x).2

lemma loops_eq_zero_of (h : ∀ p : Fin N, ∃ w : Fin 3 × Fin N, w.1 ≠ 1 ∧
    (stackGraph A B).Reachable (1, p) w) : loops A B = 0 := by
  unfold loops
  rw [Nat.card_eq_zero]; left
  constructor
  rintro ⟨c, hc⟩
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    obtain ⟨c0, p⟩ := v
    by_cases h1 : c0 = 1
    · subst h1
      obtain ⟨w, hw1, hw⟩ := h p
      exact hw1 (hc w (SimpleGraph.ConnectedComponent.sound hw).symm)
    · exact h1 (hc (c0, p) rfl)

lemma loops_eq_one_of (p0 : Fin N)
    (hclosed : ∀ v, (stackGraph A B).Reachable (1, p0) v → v.1 = 1)
    (h : ∀ p : Fin N, ¬ (stackGraph A B).Reachable (1, p0) (1, p) →
      ∃ w : Fin 3 × Fin N, w.1 ≠ 1 ∧ (stackGraph A B).Reachable (1, p) w) : loops A B = 1 := by
  unfold loops
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨(stackGraph A B).connectedComponentMk (1, p0), fun v hv =>
    hclosed v (SimpleGraph.ConnectedComponent.exact hv).symm⟩, ?_⟩
  rintro ⟨c, hc⟩
  apply Subtype.ext
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    obtain ⟨c0, p⟩ := v
    have h1 : c0 = 1 := hc (c0, p) rfl
    subst h1
    by_cases hr : (stackGraph A B).Reachable (1, p0) (1, p)
    · exact (SimpleGraph.ConnectedComponent.sound hr).symm
    · exfalso
      obtain ⟨w, hw1, hw⟩ := h p hr
      exact hw1 (hc w (SimpleGraph.ConnectedComponent.sound hw).symm)

end Paths

section CompLemmas

variable {N : ℕ}

def Nf (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl k => Sum.inl (σ.symm k)
  | Sum.inr k => Sum.inr k

def Nf' (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl k => Sum.inl (σ k)
  | Sum.inr k => Sum.inr k

def Sf (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl k => Sum.inl k
  | Sum.inr k => Sum.inr (σ k)

def Sf' (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl k => Sum.inl k
  | Sum.inr k => Sum.inr (σ.symm k)

def exitE (i j : Fin N) (D : Node N → Node N) : Node N → Node N
  | Sum.inr k => Sum.inr k
  | Sum.inl m => if m = i then D (Sum.inl j) else if m = j then D (Sum.inl i) else Sum.inl m

def leftEFun (i j : Fin N) (D : Node N → Node N) : Node N → Node N
  | Sum.inl u => if u = i then Sum.inl j else if u = j then Sum.inl i else exitE i j D (D (Sum.inl u))
  | Sum.inr k => exitE i j D (D (Sum.inr k))

end CompLemmas

section CompProofs

variable {r s : ℕ}

theorem comp_perm_left (σ : Equiv.Perm (Fin (r + s))) (hσ : WallPres σ) (D : WalledDiagram r s) :
    (WalledDiagram.comp (WalledDiagram.perm σ) D).1 = fun x => Nf σ (D.1 (Nf' σ x)) := by
  have hA := (WalledDiagram.perm σ).2.1
  have hD := D.2.1
  have hP := perm_val σ hσ
  rw [comp_val]
  funext x
  symm
  apply rawComp_unique hA hD
  · cases x with
    | inl i =>
      simp only [Nf']
      intro h
      rcases hy : D.1 (Sum.inl (σ i)) with k | k
      · rw [hy] at h
        simp only [Nf, Sum.inl.injEq] at h
        apply fpf hD (Sum.inl (σ i))
        rw [hy, ← h]; simp
      · rw [hy] at h; simp [Nf] at h
    | inr k =>
      simp only [Nf']
      intro h
      rcases hy : D.1 (Sum.inr k) with m | m
      · rw [hy] at h; simp [Nf] at h
      · rw [hy] at h
        simp only [Nf] at h
        exact fpf hD (Sum.inr k) (hy.trans h)
  · have hexit : ∀ y0 : Node (r + s),
        (stackGraph (WalledDiagram.perm σ).1 D.1).Reachable (embBot y0) (embOuter (Nf σ y0)) := by
      intro y0
      cases y0 with
      | inl k =>
        have := reach_top (B := D.1) hA (Sum.inr k)
        rw [hP] at this ⊢
        simpa [embTop_inr, Nf, embOuter_inl, permFun_inr] using this
      | inr k => exact SimpleGraph.Reachable.refl _
    cases x with
    | inl i =>
      have h1 := reach_top (B := D.1) hA (Sum.inl i)
      have h2 := reach_bot (A := (WalledDiagram.perm σ).1) hD (Sum.inl (σ i))
      rw [hP] at h1
      simp only [permFun_inl, embTop_inr] at h1
      rw [hP] at h2 ⊢
      rw [hP] at hexit
      exact (h1.trans h2).trans (hexit _)
    | inr k =>
      have h2 := reach_bot (A := (WalledDiagram.perm σ).1) hD (Sum.inr k)
      exact h2.trans (hexit _)

theorem loops_perm_left (σ : Equiv.Perm (Fin (r + s))) (hσ : WallPres σ) (D : WalledDiagram r s) :
    loops (WalledDiagram.perm σ).1 D.1 = 0 := by
  have hA := (WalledDiagram.perm σ).2.1
  apply loops_eq_zero_of
  intro p
  refine ⟨(0, σ.symm p), by simp, ?_⟩
  have := reach_top (B := D.1) hA (Sum.inr p)
  rw [perm_val σ hσ] at this ⊢
  simpa [embTop, permFun_inr] using this

theorem comp_perm_right (σ : Equiv.Perm (Fin (r + s))) (hσ : WallPres σ) (D : WalledDiagram r s) :
    (WalledDiagram.comp D (WalledDiagram.perm σ)).1 = fun x => Sf σ (D.1 (Sf' σ x)) := by
  have hA := (WalledDiagram.perm σ).2.1
  have hD := D.2.1
  have hP := perm_val σ hσ
  rw [comp_val]
  funext x
  symm
  apply rawComp_unique hD hA
  · cases x with
    | inl i =>
      simp only [Sf']
      intro h
      rcases hy : D.1 (Sum.inl i) with k | k
      · rw [hy] at h
        simp only [Sf] at h
        exact fpf hD (Sum.inl i) (hy.trans h)
      · rw [hy] at h; simp [Sf] at h
    | inr k =>
      simp only [Sf']
      intro h
      rcases hy : D.1 (Sum.inr (σ.symm k)) with m | m
      · rw [hy] at h; simp [Sf] at h
      · rw [hy] at h
        simp only [Sf, Sum.inr.injEq] at h
        apply fpf hD (Sum.inr (σ.symm k))
        rw [hy, ← h]; simp
  · have hexit : ∀ y0 : Node (r + s),
        (stackGraph D.1 (WalledDiagram.perm σ).1).Reachable (embTop y0) (embOuter (Sf σ y0)) := by
      intro y0
      cases y0 with
      | inl k => exact SimpleGraph.Reachable.refl _
      | inr k =>
        have := reach_bot (A := D.1) hA (Sum.inl k)
        rw [hP] at this ⊢
        simpa [embTop_inr, Sf, embOuter_inr, permFun_inl] using this
    cases x with
    | inl i =>
      have h1 := reach_top (B := (WalledDiagram.perm σ).1) hD (Sum.inl i)
      exact h1.trans (hexit _)
    | inr k =>
      have h1 := reach_bot (A := D.1) hA (Sum.inr k)
      have h2 := reach_top (B := (WalledDiagram.perm σ).1) hD (Sum.inr (σ.symm k))
      rw [hP] at h1 h2 hexit ⊢
      simp only [permFun_inr, ← embTop_inr] at h1
      exact (h1.trans h2).trans (hexit _)

theorem loops_perm_right (σ : Equiv.Perm (Fin (r + s))) (hσ : WallPres σ) (D : WalledDiagram r s) :
    loops D.1 (WalledDiagram.perm σ).1 = 0 := by
  have hA := (WalledDiagram.perm σ).2.1
  apply loops_eq_zero_of
  intro p
  refine ⟨(2, σ p), by simp, ?_⟩
  have := reach_bot (A := D.1) hA (Sum.inl p)
  rw [perm_val σ hσ] at this ⊢
  simpa [embBot, permFun_inl] using this

end CompProofs

section AlgAPI

variable {r s : ℕ} {δ : ℂ}

lemma Nf_one {N : ℕ} (y : Node N) : Nf 1 y = y := by cases y <;> rfl
lemma Nf'_one {N : ℕ} (y : Node N) : Nf' 1 y = y := by cases y <;> rfl

lemma comp_one_left (D : WalledDiagram r s) : WalledDiagram.comp (WalledDiagram.one r s) D = D := by
  apply Subtype.ext
  rw [one_eq_perm, comp_perm_left 1 (fun i => Iff.rfl)]
  funext x
  simp only [Nf_one, Nf'_one]

lemma loops_one_left (D : WalledDiagram r s) : loops (WalledDiagram.one r s).1 D.1 = 0 := by
  rw [one_eq_perm]; exact loops_perm_left 1 (fun i => Iff.rfl) D

lemma diag_one : (diag (WalledDiagram.one r s) : WalledBrauerAlgebra ℂ r s δ) = 1 := by
  classical
  apply val_injective
  rw [val_diag, val_one]
  ext C D
  simp only [leftMul, Matrix.one_apply, comp_one_left, loops_one_left, pow_zero]
  by_cases h : D = C
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]


end AlgAPI

section Count2

variable {r s : ℕ}

/-- flip the nodes at positions `≥ r` between the two rows -/
def flipN (r : ℕ) {N : ℕ} : Node N → Node N
  | Sum.inl i => if i.val < r then Sum.inl i else Sum.inr i
  | Sum.inr i => if i.val < r then Sum.inr i else Sum.inl i

lemma flipN_flipN {N : ℕ} (x : Node N) : flipN r (flipN r x) = x := by
  rcases x with i | i <;> by_cases h : i.val < r <;> simp [flipN, h]

def pFun {N : ℕ} (σ : Equiv.Perm (Fin N)) : Node N → Node N
  | Sum.inl i => Sum.inr (σ i)
  | Sum.inr j => Sum.inl (σ.symm j)

/-- the flipped diagram -/
def gOf (A : WalledDiagram r s) : Node (r + s) → Node (r + s) :=
  fun x => flipN r (A.1 (flipN r x))

lemma gOf_gOf (A : WalledDiagram r s) (x : Node (r + s)) : gOf A (gOf A x) = x := by
  simp only [gOf, flipN_flipN, (A.2.1 _).1]

lemma gOf_inl (A : WalledDiagram r s) (i : Fin (r + s)) :
    ∃ j, gOf A (Sum.inl i) = Sum.inr j := by
  have hw := (A.2.2 (flipN r (Sum.inl i)))
  unfold gOf
  by_cases hi : i.val < r
  · have e : flipN r (Sum.inl i : Node (r + s)) = Sum.inl i := by simp [flipN, hi]
    rw [e] at hw ⊢
    rcases hA : A.1 (Sum.inl i) with j | j <;> rw [hA] at hw <;>
      by_cases hj : j.val < r <;> simp [flipN, hi, hj, Node.isNorth, Node.pos] at hw ⊢
  · have e : flipN r (Sum.inl i : Node (r + s)) = Sum.inr i := by simp [flipN, hi]
    rw [e] at hw ⊢
    rcases hA : A.1 (Sum.inr i) with j | j <;> rw [hA] at hw <;>
      by_cases hj : j.val < r <;> simp [flipN, hi, hj, Node.isNorth, Node.pos] at hw ⊢

lemma gOf_inr (A : WalledDiagram r s) (i : Fin (r + s)) :
    ∃ j, gOf A (Sum.inr i) = Sum.inl j := by
  have hw := (A.2.2 (flipN r (Sum.inr i)))
  unfold gOf
  by_cases hi : i.val < r
  · have e : flipN r (Sum.inr i : Node (r + s)) = Sum.inr i := by simp [flipN, hi]
    rw [e] at hw ⊢
    rcases hA : A.1 (Sum.inr i) with j | j <;> rw [hA] at hw <;>
      by_cases hj : j.val < r <;> simp [flipN, hi, hj, Node.isNorth, Node.pos] at hw ⊢
  · have e : flipN r (Sum.inr i : Node (r + s)) = Sum.inl i := by simp [flipN, hi]
    rw [e] at hw ⊢
    rcases hA : A.1 (Sum.inl i) with j | j <;> rw [hA] at hw <;>
      by_cases hj : j.val < r <;> simp [flipN, hi, hj, Node.isNorth, Node.pos] at hw ⊢

lemma gOf_inl_eq (A : WalledDiagram r s) (i : Fin (r + s)) :
    gOf A (Sum.inl i) = Sum.inr (gOf A (Sum.inl i)).pos := by
  obtain ⟨j, hj⟩ := gOf_inl A i
  rw [hj]; rfl

lemma gOf_inr_eq (A : WalledDiagram r s) (i : Fin (r + s)) :
    gOf A (Sum.inr i) = Sum.inl (gOf A (Sum.inr i)).pos := by
  obtain ⟨j, hj⟩ := gOf_inr A i
  rw [hj]; rfl

def toPerm (A : WalledDiagram r s) : Equiv.Perm (Fin (r + s)) where
  toFun i := (gOf A (Sum.inl i)).pos
  invFun j := (gOf A (Sum.inr j)).pos
  left_inv i := by
    simp only
    rw [← gOf_inl_eq, gOf_gOf]; rfl
  right_inv j := by
    simp only
    rw [← gOf_inr_eq, gOf_gOf]; rfl

lemma gOf_eq_pFun (A : WalledDiagram r s) : gOf A = pFun (toPerm A) := by
  funext x
  rcases x with i | j
  · rw [gOf_inl_eq]; rfl
  · rw [gOf_inr_eq]; rfl

def ofPermFun (σ : Equiv.Perm (Fin (r + s))) : Node (r + s) → Node (r + s) :=
  fun x => flipN r (pFun σ (flipN r x))

lemma ofPermFun_brauer (σ : Equiv.Perm (Fin (r + s))) : IsBrauerDiagram (ofPermFun σ) := by
  intro x
  refine ⟨?_, ?_⟩
  · have hp : ∀ y : Node (r + s), pFun σ (pFun σ y) = y := by
      intro y; rcases y with i | i <;> simp [pFun]
    simp only [ofPermFun, flipN_flipN, hp]
  · intro h
    have h2 : pFun σ (flipN r x) = flipN r x := by
      have := congrArg (flipN r) h
      simpa only [ofPermFun, flipN_flipN] using this
    rcases hx : flipN r x with i | i <;> rw [hx] at h2 <;> simp [pFun] at h2

lemma ofPermFun_walled (σ : Equiv.Perm (Fin (r + s))) : IsWalled r s (ofPermFun σ) := by
  intro x
  rcases x with i | i
  · by_cases hi : i.val < r
    · by_cases hj : (σ i).val < r <;> simp [ofPermFun, flipN, pFun, hi, hj, Node.isNorth, Node.pos]
    · by_cases hj : (σ.symm i).val < r <;>
        simp [ofPermFun, flipN, pFun, hi, hj, Node.isNorth, Node.pos]
  · by_cases hi : i.val < r
    · by_cases hj : (σ.symm i).val < r <;>
        simp [ofPermFun, flipN, pFun, hi, hj, Node.isNorth, Node.pos]
    · by_cases hj : (σ i).val < r <;> simp [ofPermFun, flipN, pFun, hi, hj, Node.isNorth, Node.pos]

def ofPerm (σ : Equiv.Perm (Fin (r + s))) : WalledDiagram r s :=
  ⟨ofPermFun σ, ofPermFun_brauer σ, ofPermFun_walled σ⟩

def walledEquivPerm : WalledDiagram r s ≃ Equiv.Perm (Fin (r + s)) where
  toFun := toPerm
  invFun := ofPerm
  left_inv A := by
    apply Subtype.ext
    funext x
    show flipN r (pFun (toPerm A) (flipN r x)) = A.1 x
    rw [← gOf_eq_pFun]
    simp only [gOf, flipN_flipN]
  right_inv σ := by
    have hg : gOf (ofPerm σ) = pFun σ := by
      funext x
      simp only [gOf, ofPerm, ofPermFun, flipN_flipN]
    ext i
    show (gOf (ofPerm σ) (Sum.inl i)).pos.val = (σ i).val
    rw [hg]; rfl

lemma card_walled : Fintype.card (WalledDiagram r s) = (r + s).factorial := by
  rw [Fintype.card_congr walledEquivPerm, Fintype.card_perm, Fintype.card_fin]

end Count2

section Final

variable {r s : ℕ} {δ : ℂ}

lemma Sf_one {N : ℕ} (y : Node N) : Sf 1 y = y := by cases y <;> rfl
lemma Sf'_one {N : ℕ} (y : Node N) : Sf' 1 y = y := by cases y <;> rfl

lemma comp_one_right (D : WalledDiagram r s) :
    WalledDiagram.comp D (WalledDiagram.one r s) = D := by
  apply Subtype.ext
  rw [one_eq_perm, comp_perm_right 1 (fun i => Iff.rfl)]
  funext x
  simp only [Sf_one, Sf'_one]

lemma loops_one_right (D : WalledDiagram r s) : loops D.1 (WalledDiagram.one r s).1 = 0 := by
  rw [one_eq_perm]; exact loops_perm_right 1 (fun i => Iff.rfl) D

lemma leftMul_linInd : LinearIndependent ℂ
    (leftMul ℂ δ : WalledDiagram r s → Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg A
  have h := congrFun (congrFun hg A) (WalledDiagram.one r s)
  simp only [Matrix.sum_apply, Matrix.smul_apply, leftMul, comp_one_right, loops_one_right,
    pow_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.zero_apply] at h
  simpa using h

lemma leftMul_mul (A B : WalledDiagram r s) :
    leftMul ℂ δ A * leftMul ℂ δ B = δ ^ loops A.1 B.1 • leftMul ℂ δ (WalledDiagram.comp A B) := by
  have h := congrArg val (diag_mul (δ := δ) A B)
  rwa [val_mul, val_smul, val_diag, val_diag, val_diag] at h

lemma leftMul_one : leftMul ℂ δ (WalledDiagram.one r s) = 1 := by
  have h := congrArg val (diag_one (δ := δ) (r := r) (s := s))
  rwa [val_diag, val_one] at h

lemma toSubmodule_eq :
    Subalgebra.toSubmodule (walledBrauerSubalgebra ℂ r s δ) =
      Submodule.span ℂ (Set.range (leftMul ℂ δ : WalledDiagram r s →
        Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ)) := by
  set S := Submodule.span ℂ (Set.range (leftMul ℂ δ : WalledDiagram r s →
    Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ)) with hS
  have h1 : (1 : Matrix (WalledDiagram r s) (WalledDiagram r s) ℂ) ∈ S := by
    rw [← leftMul_one (δ := δ)]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hmul : ∀ x y, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    have : x * y ∈ S * S := Submodule.mul_mem_mul hx hy
    rw [hS, Submodule.span_mul_span] at this
    refine (Submodule.span_le.2 ?_) this
    rintro _ ⟨a, ⟨A, rfl⟩, b, ⟨B, rfl⟩, rfl⟩
    show leftMul ℂ δ A * leftMul ℂ δ B ∈ S
    rw [leftMul_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  apply le_antisymm
  · have : walledBrauerSubalgebra ℂ r s δ ≤ Submodule.toSubalgebra S h1 hmul := by
      apply Algebra.adjoin_le
      rintro _ ⟨A, rfl⟩
      exact Submodule.subset_span ⟨A, rfl⟩
    exact fun x hx => this hx
  · rw [Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    exact Algebra.subset_adjoin ⟨A, rfl⟩

theorem finrank_eq (r s : ℕ) (δ : ℂ) :
    Module.finrank ℂ (WalledBrauerAlgebra ℂ r s δ) = (r + s).factorial := by
  have h1 : Module.finrank ℂ (WalledBrauerAlgebra ℂ r s δ) =
      Module.finrank ℂ ↥(walledBrauerSubalgebra ℂ r s δ) := rfl
  rw [h1, ← Subalgebra.finrank_toSubmodule, toSubmodule_eq, finrank_span_eq_card leftMul_linInd,
    card_walled]

end Final

end P2M_50fb65bd

theorem solution (r s : ℕ) (δ : ℂ) :
    Module.finrank ℂ (WalledBrauerAlgebra ℂ r s δ) = (r + s).factorial :=
  P2M_50fb65bd.finrank_eq r s δ
