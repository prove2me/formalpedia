-- Prove2me | solution 1 for KidneyCore.pairwise_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:43:27.094659+00:00
-- url     : https://prove2.me/submissions/6d2a6b29-5efd-4493-a053-4ebf6c3f4aa9

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
import Theorems.hex_61.hex_c2.Thm_CombOpt_Circulation_theorem_3_17

open KidneyCore Classical
noncomputable section
set_option linter.unusedSectionVars false

namespace KCP

variable {V : Type*} [Fintype V] (G : CompatibilityGraph V)

theorem mutual_symm {u v : V} (h : MutuallyCompatible G u v) : MutuallyCompatible G v u :=
  ⟨h.2, h.1⟩

def Valid (N : Finset (V × V)) : Prop :=
  (∀ p ∈ N, p.1 ≠ p.2 ∧ MutuallyCompatible G p.1 p.2) ∧
  (∀ p ∈ N, ∀ q ∈ N, p.1 = q.1 → p = q) ∧
  (∀ p ∈ N, ∀ q ∈ N, p.2 = q.2 → p = q)

def IsMatching (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2 ∧ MutuallyCompatible G p.1 p.2) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

def verts (N : Finset (V × V)) : Finset V := N.image Prod.fst ∪ N.image Prod.snd

def dom (N : Finset (V × V)) : Finset V := N.image Prod.fst

def famVerts (F : IndependentOddCycleFamily G) : Set V := {v | ∃ a j, (F.cycle a).vertex j = v}

def Good (N : Finset (V × V)) : Prop :=
  ∃ M, IsMatching G M ∧ verts M ⊆ verts N ∧ ∃ F : IndependentOddCycleFamily G,
    famVerts G F ⊆ ↑(verts N) ∧ ((dom N).filter (· ∉ verts M)).card ≤ F.count

theorem mem_verts {N : Finset (V × V)} {v : V} :
    v ∈ verts N ↔ ∃ p ∈ N, p.1 = v ∨ p.2 = v := by
  simp only [verts, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, h | h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩

theorem matching_union {M₁ M₂ : Finset (V × V)} (h₁ : IsMatching G M₁) (h₂ : IsMatching G M₂)
    (hd : Disjoint (verts M₁) (verts M₂)) : IsMatching G (M₁ ∪ M₂) := by
  have key : ∀ p ∈ M₁, ∀ q ∈ M₂, p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq
    have hp1 : p.1 ∈ verts M₁ := mem_verts.2 ⟨p, hp, Or.inl rfl⟩
    have hp2 : p.2 ∈ verts M₁ := mem_verts.2 ⟨p, hp, Or.inr rfl⟩
    have hq1 : q.1 ∈ verts M₂ := mem_verts.2 ⟨q, hq, Or.inl rfl⟩
    have hq2 : q.2 ∈ verts M₂ := mem_verts.2 ⟨q, hq, Or.inr rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      [exact Finset.disjoint_left.1 hd hp1 (h ▸ hq1); exact Finset.disjoint_left.1 hd hp1 (h ▸ hq2);
       exact Finset.disjoint_left.1 hd hp2 (h ▸ hq1); exact Finset.disjoint_left.1 hd hp2 (h ▸ hq2)]
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · rcases Finset.mem_union.1 hp with hp | hp
    · exact h₁.1 p hp
    · exact h₂.1 p hp
  · rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact h₁.2 p hp q hq hpq
    · exact key p hp q hq
    · obtain ⟨a, b, c, d⟩ := key q hq p hp
      exact ⟨Ne.symm a, Ne.symm c, Ne.symm b, Ne.symm d⟩
    · exact h₂.2 p hp q hq hpq

theorem verts_union (M₁ M₂ : Finset (V × V)) : verts (M₁ ∪ M₂) = verts M₁ ∪ verts M₂ := by
  ext v; simp only [mem_verts, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Or.inl hp, h⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- Remove all arcs touching `T`. -/
def removeT (N : Finset (V × V)) (T : Finset V) : Finset (V × V) :=
  N.filter fun p => p.1 ∉ T ∧ p.2 ∉ T

theorem valid_removeT {N : Finset (V × V)} (hN : Valid G N) (T : Finset V) :
    Valid G (removeT N T) := by
  refine ⟨fun p hp => hN.1 p (Finset.mem_filter.1 hp).1,
    fun p hp q hq h => hN.2.1 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h,
    fun p hp q hq h => hN.2.2 p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h⟩

theorem verts_removeT_sub (N : Finset (V × V)) (T : Finset V) : verts (removeT N T) ⊆ verts N := by
  intro v hv
  obtain ⟨p, hp, h⟩ := mem_verts.1 hv
  exact mem_verts.2 ⟨p, (Finset.mem_filter.1 hp).1, h⟩

theorem verts_removeT_disj (N : Finset (V × V)) (T : Finset V) :
    Disjoint (verts (removeT N T)) T := by
  rw [Finset.disjoint_left]
  intro v hv hvT
  obtain ⟨p, hp, h | h⟩ := mem_verts.1 hv
  · exact (Finset.mem_filter.1 hp).2.1 (h ▸ hvT)
  · exact (Finset.mem_filter.1 hp).2.2 (h ▸ hvT)

theorem card_removeT_lt {N : Finset (V × V)} {T : Finset V} {p : V × V} (hp : p ∈ N)
    (hpT : p.1 ∈ T) : (removeT N T).card < N.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact (Finset.mem_filter.1 (h hp)).2.1 hpT

/-- Prepend one more odd cycle to an independent family. -/
def snocFamily (F : IndependentOddCycleFamily G) (C : MutualOddCycle G)
    (hC : ∀ v ∈ famVerts G F, ∀ j, C.vertex j ≠ v ∧ ¬ MutuallyCompatible G (C.vertex j) v) :
    IndependentOddCycleFamily G where
  count := F.count + 1
  cycle := Fin.cons C F.cycle
  globally_disjoint := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      intro i j hab
    · exact absurd rfl hab
    · exact (hC _ ⟨b, j, rfl⟩ i).1
    · exact fun h => (hC _ ⟨a, i, rfl⟩ j).1 h.symm
    · exact F.globally_disjoint a b i j (fun h => hab (h ▸ rfl))
  no_cross_edge := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b <;>
      intro i j hab
    · exact absurd rfl hab
    · exact (hC _ ⟨b, j, rfl⟩ i).2
    · exact fun h => (hC _ ⟨a, i, rfl⟩ j).2 (mutual_symm G h)
    · exact F.no_cross_edge a b i j (fun h => hab (h ▸ rfl))

theorem famVerts_snoc (F : IndependentOddCycleFamily G) (C : MutualOddCycle G) hC :
    famVerts G (snocFamily G F C hC) ⊆ famVerts G F ∪ Set.range C.vertex := by
  rintro v ⟨a, j, rfl⟩
  revert j
  refine Fin.cases ?_ (fun a => ?_) a <;> intro j
  · right; exact ⟨j, rfl⟩
  · left; exact ⟨a, j, rfl⟩

def emptyFamily : IndependentOddCycleFamily G :=
  ⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

section Orbit

variable {V : Type*} [Fintype V] (σ : V → V) (hinj : Function.Injective σ)
include hinj

def orbit (z : V) : Finset V :=
  (Finset.range (Function.minimalPeriod σ z)).image fun i => σ^[i] z

theorem period_pos (z : V) : 0 < Function.minimalPeriod σ z :=
  Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts z)

theorem iter_period (z : V) : σ^[Function.minimalPeriod σ z] z = z :=
  Function.isPeriodicPt_minimalPeriod σ z

theorem iter_mod (z : V) (k : ℕ) : σ^[k % Function.minimalPeriod σ z] z = σ^[k] z :=
  (Function.isPeriodicPt_minimalPeriod σ z).iterate_mod_apply k

theorem iter_inj (z : V) {i j : ℕ} (hi : i < Function.minimalPeriod σ z)
    (hj : j < Function.minimalPeriod σ z) (h : σ^[i] z = σ^[j] z) : i = j :=
  Function.iterate_injOn_Iio_minimalPeriod hi hj h

theorem mem_orbit {z v : V} : v ∈ orbit σ z ↔ ∃ k, σ^[k] z = v := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i, rfl⟩
  · rintro ⟨k, rfl⟩
    exact Finset.mem_image.2 ⟨k % Function.minimalPeriod σ z,
      Finset.mem_range.2 (Nat.mod_lt _ (period_pos σ hinj z)), iter_mod σ hinj z k⟩

theorem iter_mem_orbit (z : V) (k : ℕ) : σ^[k] z ∈ orbit σ z := (mem_orbit σ hinj).2 ⟨k, rfl⟩

theorem self_mem_orbit (z : V) : z ∈ orbit σ z := (mem_orbit σ hinj).2 ⟨0, rfl⟩

theorem period_iter (z : V) (k : ℕ) :
    Function.minimalPeriod σ (σ^[k] z) = Function.minimalPeriod σ z :=
  Function.minimalPeriod_apply_iterate (hinj.mem_periodicPts z) k

theorem orbit_iter (z : V) (k : ℕ) : orbit σ (σ^[k] z) = orbit σ z := by
  ext v
  rw [mem_orbit σ hinj, mem_orbit σ hinj]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j + k, by rw [Function.iterate_add_apply]⟩
  · rintro ⟨j, rfl⟩
    set L := Function.minimalPeriod σ z
    refine ⟨j + (L - k % L), ?_⟩
    rw [← iter_mod σ hinj z k, ← Function.iterate_add_apply]
    have hk : k % L < L := Nat.mod_lt _ (period_pos σ hinj z)
    rw [show j + (L - k % L) + k % L = j + L by omega, Function.iterate_add_apply,
      iter_period σ hinj z]

theorem orbit_eq_of_mem {z v : V} (h : v ∈ orbit σ z) : orbit σ v = orbit σ z := by
  obtain ⟨k, rfl⟩ := (mem_orbit σ hinj).1 h
  exact orbit_iter σ hinj z k

theorem orbit_disjoint {y z : V} (h : y ∉ orbit σ z) : Disjoint (orbit σ y) (orbit σ z) := by
  rw [Finset.disjoint_left]
  intro v hy hz
  apply h
  rw [← orbit_eq_of_mem σ hinj hz, orbit_eq_of_mem σ hinj hy]
  exact self_mem_orbit σ hinj y

theorem succ_mem_orbit {z v : V} (h : v ∈ orbit σ z) : σ v ∈ orbit σ z := by
  obtain ⟨k, rfl⟩ := (mem_orbit σ hinj).1 h
  exact (mem_orbit σ hinj).2 ⟨k + 1, by rw [Function.iterate_succ_apply']⟩

theorem pred_mem_orbit {z u : V} (h : σ u ∈ orbit σ z) : u ∈ orbit σ z := by
  obtain ⟨k, hk⟩ := (mem_orbit σ hinj).1 h
  set L := Function.minimalPeriod σ z
  have hL := period_pos σ hinj z
  refine (mem_orbit σ hinj).2 ⟨k + L - 1, hinj ?_⟩
  rw [← Function.iterate_succ_apply' σ, show (k + L - 1).succ = k + L by omega,
    Function.iterate_add_apply, iter_period σ hinj z, hk]

/-- Pairs along the orbit of `z`, starting at offset `s`. -/
def orbMatch (z : V) (s K : ℕ) : Finset (V × V) :=
  (Finset.range K).image fun j => (σ^[s + 2 * j] z, σ^[s + 2 * j + 1] z)

theorem orbMatch_isMatching {G : CompatibilityGraph V} (z : V) (s K : ℕ)
    (hK : s + 2 * K ≤ Function.minimalPeriod σ z)
    (hmut : ∀ i, σ^[i] z ≠ σ^[i + 1] z ∧ MutuallyCompatible G (σ^[i] z) (σ^[i + 1] z)) :
    IsMatching G (orbMatch σ z s K) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact hmut _
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_range] at hj hj'
    have hne : j ≠ j' := fun h => hpq (h ▸ rfl)
    have inj := fun {a b : ℕ} (ha : a < Function.minimalPeriod σ z) (hb : b < _)
      (h : σ^[a] z = σ^[b] z) => iter_inj σ hinj z ha hb h
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      have := inj (by omega) (by omega) h <;> omega

theorem orbMatch_verts (z : V) (s K : ℕ) : verts (orbMatch σ z s K) ⊆ orbit σ z := by
  intro v hv
  obtain ⟨p, hp, h | h⟩ := mem_verts.1 hv <;> obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp <;>
    rw [← h] <;> exact iter_mem_orbit σ hinj z _

theorem orbMatch_covers (z : V) (s K i : ℕ) (hi1 : s ≤ i) (hi2 : i < s + 2 * K) :
    σ^[i] z ∈ verts (orbMatch σ z s K) := by
  rcases Nat.even_or_odd (i - s) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine mem_verts.2 ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩, Or.inl ?_⟩
    simp only; congr 1; omega
  · refine mem_verts.2 ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩, Or.inr ?_⟩
    simp only; congr 1; omega

theorem orbMatch_verts_sub {z v : V} {s K : ℕ} (hv : v ∈ verts (orbMatch σ z s K)) :
    ∃ i, s ≤ i ∧ i < s + 2 * K ∧ σ^[i] z = v := by
  obtain ⟨p, hp, h | h⟩ := mem_verts.1 hv <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp <;>
    rw [Finset.mem_range] at hj
  · exact ⟨s + 2 * j, by omega, by omega, h⟩
  · exact ⟨s + 2 * j + 1, by omega, by omega, h⟩

theorem base_not_mem (z : V) {s K : ℕ} (hs : 1 ≤ s) (hK : s + 2 * K ≤ Function.minimalPeriod σ z) :
    z ∉ verts (orbMatch σ z s K) := by
  intro h
  obtain ⟨i, hi1, hi2, hi⟩ := orbMatch_verts_sub σ hinj h
  have := iter_inj σ hinj z (i := 0) (j := i) (by omega) (by omega) (by simpa using hi.symm)
  omega

end Orbit

section Main

variable {V : Type*} [Fintype V] (G : CompatibilityGraph V)

theorem combine {N : Finset (V × V)} {T X : Finset V} {M' MC : Finset (V × V)}
    (hM' : IsMatching G M') (hM'v : verts M' ⊆ verts (removeT N T))
    (hMC : IsMatching G MC) (hMCv : verts MC ⊆ T) (hTv : T ⊆ verts N)
    (hdom : ∀ u ∈ dom N, u ∉ T → u ∈ dom (removeT N T))
    (hcov : ∀ u ∈ dom N, u ∈ T → u ∉ verts MC → u ∈ X) :
    IsMatching G (M' ∪ MC) ∧ verts (M' ∪ MC) ⊆ verts N ∧
      ((dom N).filter (· ∉ verts (M' ∪ MC))).card ≤
        ((dom (removeT N T)).filter (· ∉ verts M')).card + X.card := by
  have hdisj : Disjoint (verts M') (verts MC) :=
    Finset.disjoint_of_subset_left hM'v
      (Finset.disjoint_of_subset_right hMCv (verts_removeT_disj N T))
  refine ⟨matching_union G hM' hMC hdisj, ?_, ?_⟩
  · rw [verts_union]
    exact Finset.union_subset (hM'v.trans (verts_removeT_sub N T)) (hMCv.trans hTv)
  · calc _ ≤ ((dom (removeT N T)).filter (· ∉ verts M') ∪ X).card := by
          apply Finset.card_le_card
          intro u hu
          rw [Finset.mem_filter, verts_union, Finset.mem_union, not_or] at hu
          rw [Finset.mem_union, Finset.mem_filter]
          by_cases huT : u ∈ T
          · exact Or.inr (hcov u hu.1 huT hu.2.2)
          · exact Or.inl ⟨hdom u hu.1 huT, hu.2.1⟩
      _ ≤ _ := Finset.card_union_le _ _

theorem good_empty : Good G (∅ : Finset (V × V)) :=
  ⟨∅, ⟨by simp, by simp⟩, by simp [verts], emptyFamily G, by
    rintro v ⟨a, -, -⟩; exact Fin.elim0 a, by simp [dom]⟩

theorem good_caseB (N : Finset (V × V)) (hN : Valid G N)
    (hA : ∀ p ∈ N, p.1 ∈ N.image Prod.snd) (hne : N ≠ ∅)
    (IH : ∀ T : Finset V, (removeT N T).card < N.card → Good G (removeT N T)) : Good G N := by
  -- domain equals range
  have hcard1 : (dom N).card = N.card :=
    Finset.card_image_of_injOn fun p hp q hq h => hN.2.1 p hp q hq h
  have hcard2 : (N.image Prod.snd).card = N.card :=
    Finset.card_image_of_injOn fun p hp q hq h => hN.2.2 p hp q hq h
  have hdr : dom N = N.image Prod.snd :=
    Finset.eq_of_subset_of_card_le (fun u hu => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu; exact hA p hp) (by omega)
  have hvd : verts N = dom N := by simp [verts, ← hdr, dom]
  -- the successor map
  let σ : V → V := fun v => if h : ∃ w, (v, w) ∈ N then Classical.choose h else v
  have hσ : ∀ v ∈ dom N, (v, σ v) ∈ N := by
    intro v hv
    have h : ∃ w, (v, w) ∈ N := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv; exact ⟨p.2, hp⟩
    simp only [σ, dif_pos h]; exact Classical.choose_spec h
  have hσnot : ∀ v ∉ dom N, σ v = v := by
    intro v hv
    have h : ¬ ∃ w, (v, w) ∈ N := by
      rintro ⟨w, hw⟩; exact hv (Finset.mem_image.2 ⟨_, hw, rfl⟩)
    simp only [σ, dif_neg h]
  have hσdom : ∀ v ∈ dom N, σ v ∈ dom N := by
    intro v hv; rw [hdr]; exact Finset.mem_image.2 ⟨_, hσ v hv, rfl⟩
  have hinj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a ∈ dom N <;> by_cases hb : b ∈ dom N
    · have := hN.2.2 _ (hσ a ha) _ (hσ b hb) hab
      exact congrArg Prod.fst this
    · rw [hσnot b hb] at hab; exact absurd (hab ▸ hσdom a ha) hb
    · rw [hσnot a ha] at hab; exact absurd (hab.symm ▸ hσdom b hb) ha
    · rwa [hσnot a ha, hσnot b hb] at hab
  have hiter : ∀ z ∈ dom N, ∀ k, σ^[k] z ∈ dom N := by
    intro z hz k
    induction k with
    | zero => exact hz
    | succ k ihk => rw [Function.iterate_succ_apply']; exact hσdom _ ihk
  have hmut : ∀ z ∈ dom N, ∀ i,
      σ^[i] z ≠ σ^[i + 1] z ∧ MutuallyCompatible G (σ^[i] z) (σ^[i + 1] z) := by
    intro z hz i
    rw [Function.iterate_succ_apply']
    exact hN.1 _ (hσ _ (hiter z hz i))
  have horb_dom : ∀ z ∈ dom N, orbit σ z ⊆ dom N := by
    intro z hz v hv
    obtain ⟨k, rfl⟩ := (mem_orbit σ hinj).1 hv
    exact hiter z hz k
  have hsucc_eq : ∀ u w, (u, w) ∈ N → σ u = w := by
    intro u w huw
    have hu : u ∈ dom N := Finset.mem_image.2 ⟨_, huw, rfl⟩
    exact congrArg Prod.snd (hN.2.1 _ (hσ u hu) _ huw rfl)
  -- removing a union of orbits keeps every other domain vertex
  have hdomT : ∀ T : Finset V, (∀ u, σ u ∈ T → u ∈ T) →
      ∀ u ∈ dom N, u ∉ T → u ∈ dom (removeT N T) := by
    intro T hT u hu huT
    exact Finset.mem_image.2 ⟨(u, σ u), Finset.mem_filter.2 ⟨hσ u hu, huT,
      fun h => huT (hT u h)⟩, rfl⟩
  have hpredT : ∀ z, ∀ u, σ u ∈ orbit σ z → u ∈ orbit σ z := fun z u h =>
    pred_mem_orbit σ hinj h
  have hTv : ∀ z ∈ dom N, orbit σ z ⊆ verts N := fun z hz => hvd ▸ horb_dom z hz
  have hlt : ∀ z ∈ dom N, ∀ T : Finset V, z ∈ T → (removeT N T).card < N.card :=
    fun z hz T hzT => card_removeT_lt (hσ z hz) hzT
  have hL2 : ∀ z ∈ dom N, 2 ≤ Function.minimalPeriod σ z := by
    intro z hz
    have hpos := period_pos σ hinj z
    by_contra h
    have h1 : Function.minimalPeriod σ z = 1 := by omega
    have := iter_period σ hinj z
    rw [h1] at this
    exact (hmut z hz 0).1 (by simpa using this.symm)
  have horbit_full : ∀ z v, v ∈ orbit σ z → ∃ i < Function.minimalPeriod σ z, σ^[i] z = v := by
    intro z v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨i, Finset.mem_range.1 hi, rfl⟩

  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hz₀ : p₀.1 ∈ dom N := Finset.mem_image.2 ⟨p₀, hp₀, rfl⟩
  have hfam_sub : ∀ T : Finset V, ∀ F' : IndependentOddCycleFamily G,
      famVerts G F' ⊆ ↑(verts (removeT N T)) → famVerts G F' ⊆ ↑(verts N) :=
    fun T F' h => h.trans (by exact_mod_cast verts_removeT_sub N T)
  by_cases hB1 : ∃ z ∈ dom N, Even (Function.minimalPeriod σ z)
  · obtain ⟨z, hz, K, hK⟩ := hB1
    obtain ⟨M', hM', hM'v, F', hF'v, hcnt⟩ := IH (orbit σ z) (hlt z hz _ (self_mem_orbit σ hinj z))
    obtain ⟨h1, h2, h3⟩ := combine G (X := ∅) hM' hM'v
      (orbMatch_isMatching σ hinj z 0 K (by omega) (hmut z hz)) (orbMatch_verts σ hinj z 0 K)
      (hTv z hz) (hdomT _ (hpredT z))
      (by
        intro u _ huT hu
        obtain ⟨i, hi, rfl⟩ := horbit_full z u huT
        exact absurd (orbMatch_covers σ hinj z 0 K i (by omega) (by omega)) hu)
    exact ⟨_, h1, h2, F', hfam_sub _ F' hF'v, by simpa using h3.trans (by simpa using hcnt)⟩
  push_neg at hB1
  set z₀ := p₀.1
  set L := Function.minimalPeriod σ z₀ with hLdef
  obtain ⟨K, hK⟩ := Nat.not_even_iff_odd.1 (hB1 z₀ hz₀)
  have hL2' := hL2 z₀ hz₀
  by_cases hB2 : ∃ k, ∃ y ∈ dom N, y ∉ orbit σ z₀ ∧ MutuallyCompatible G (σ^[k] z₀) y
  · obtain ⟨k, y, hy, hyo, hxy⟩ := hB2
    set x' := σ^[k] z₀
    have hLx : Function.minimalPeriod σ x' = L := period_iter σ hinj z₀ k
    have hox : orbit σ x' = orbit σ z₀ := orbit_iter σ hinj z₀ k
    have hx'dom : x' ∈ dom N := hiter z₀ hz₀ k
    obtain ⟨K₂, hK₂⟩ := Nat.not_even_iff_odd.1 (hB1 y hy)
    have hdisj : Disjoint (orbit σ y) (orbit σ z₀) := orbit_disjoint σ hinj hyo
    have hx'ne : x' ≠ y := fun h => hyo (h ▸ iter_mem_orbit σ hinj z₀ k)
    set T := orbit σ z₀ ∪ orbit σ y
    obtain ⟨M', hM', hM'v, F', hF'v, hcnt⟩ :=
      IH T (hlt z₀ hz₀ T (Finset.mem_union_left _ (self_mem_orbit σ hinj z₀)))
    have hm1 : IsMatching G {(x', y)} :=
      ⟨fun q hq => by rw [Finset.mem_singleton.1 hq]; exact ⟨hx'ne, hxy⟩,
        fun q hq r hr hne => absurd ((Finset.mem_singleton.1 hq).trans
          (Finset.mem_singleton.1 hr).symm) hne⟩
    have hv1 : verts {(x', y)} = {x', y} := by ext v; simp [verts, eq_comm]
    have hm2 := orbMatch_isMatching σ hinj (G := G) x' 1 K (by omega) (hmut x' hx'dom)
    have hm3 := orbMatch_isMatching σ hinj (G := G) y 1 K₂ (by omega) (hmut y hy)
    have hd12 : Disjoint (verts {(x', y)}) (verts (orbMatch σ x' 1 K)) := by
      rw [hv1, Finset.disjoint_left]
      intro v hv hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact base_not_mem σ hinj x' (le_refl 1) (by omega) hv2
      · have := orbMatch_verts σ hinj x' 1 K hv2
        rw [hox] at this; exact hyo this
    have hd3 : Disjoint (verts ({(x', y)} ∪ orbMatch σ x' 1 K)) (verts (orbMatch σ y 1 K₂)) := by
      rw [verts_union, hv1, Finset.disjoint_left]
      intro v hv hv3
      have hvy := orbMatch_verts σ hinj y 1 K₂ hv3
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl) | hv
      · exact Finset.disjoint_left.1 hdisj hvy (iter_mem_orbit σ hinj z₀ k)
      · exact base_not_mem σ hinj v (le_refl 1) (by omega) hv3
      · have := orbMatch_verts σ hinj x' 1 K hv
        rw [hox] at this
        exact Finset.disjoint_left.1 hdisj hvy this
    have hMC := matching_union G (matching_union G hm1 hm2 hd12) hm3 hd3
    have hMCv : verts (({(x', y)} ∪ orbMatch σ x' 1 K) ∪ orbMatch σ y 1 K₂) ⊆ T := by
      rw [verts_union, verts_union, hv1]
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_union_left _ (iter_mem_orbit σ hinj z₀ k)
        · exact Finset.mem_union_right _ (self_mem_orbit σ hinj _)
      · exact (orbMatch_verts σ hinj x' 1 K).trans (hox ▸ Finset.subset_union_left)
      · exact (orbMatch_verts σ hinj y 1 K₂).trans Finset.subset_union_right
    obtain ⟨h1, h2, h3⟩ := combine G (X := ∅) hM' hM'v hMC hMCv
      (Finset.union_subset (hTv z₀ hz₀) (hTv y hy))
      (hdomT _ (fun u hu => by
        rcases Finset.mem_union.1 hu with h | h
        · exact Finset.mem_union_left _ (hpredT _ u h)
        · exact Finset.mem_union_right _ (hpredT _ u h)))
      (by
        intro u _ huT hu
        exfalso; apply hu
        rw [verts_union, verts_union, hv1]
        rcases Finset.mem_union.1 huT with h | h
        · rw [← hox] at h
          obtain ⟨i, hi, rfl⟩ := horbit_full x' u h
          rw [hLx] at hi
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (orbMatch_covers σ hinj x' 1 K i hi0 (by omega)))
        · obtain ⟨i, hi, rfl⟩ := horbit_full y u h
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · simp
          · exact Finset.mem_union_right _ (orbMatch_covers σ hinj y 1 K₂ i hi0 (by omega)))
    exact ⟨_, h1, h2, F', hfam_sub _ F' hF'v, by simpa using h3.trans (by simpa using hcnt)⟩
  push_neg at hB2
  -- the orbit of z₀ is an isolated odd cycle
  obtain ⟨M', hM', hM'v, F', hF'v, hcnt⟩ := IH (orbit σ z₀) (hlt z₀ hz₀ _ (self_mem_orbit σ hinj z₀))
  let C : MutualOddCycle G :=
    { length := L
      length_ge_three := by omega
      odd_length := ⟨K, hK⟩
      vertex := fun j => σ^[j.1] z₀
      vertex_injective := fun i j h => Fin.ext (iter_inj σ hinj z₀ i.2 j.2 h)
      compatible := by
        intro i
        show MutuallyCompatible G (σ^[i.1] z₀) (σ^[(i.1 + 1) % L] z₀)
        rw [iter_mod σ hinj z₀]
        exact (hmut z₀ hz₀ i.1).2 }
  have hC : ∀ v ∈ famVerts G F', ∀ j, C.vertex j ≠ v ∧ ¬ MutuallyCompatible G (C.vertex j) v := by
    intro v hv j
    have hv' : v ∈ verts (removeT N (orbit σ z₀)) := hF'v hv
    have hvN : v ∈ dom N := hvd ▸ verts_removeT_sub N _ hv'
    have hvo : v ∉ orbit σ z₀ := fun h => Finset.disjoint_left.1 (verts_removeT_disj N _) hv' h
    refine ⟨fun h => hvo (h ▸ iter_mem_orbit σ hinj z₀ j.1), hB2 j.1 v hvN hvo⟩
  obtain ⟨h1, h2, h3⟩ := combine G (X := {z₀}) hM' hM'v
    (orbMatch_isMatching σ hinj z₀ 1 K (by omega) (hmut z₀ hz₀)) (orbMatch_verts σ hinj z₀ 1 K)
    (hTv z₀ hz₀) (hdomT _ (hpredT z₀))
    (by
      intro u _ huT hu
      obtain ⟨i, hi, rfl⟩ := horbit_full z₀ u huT
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · exact absurd (orbMatch_covers σ hinj z₀ 1 K i hi0 (by omega)) hu)
  refine ⟨_, h1, h2, snocFamily G F' C hC, fun v hv => ?_, ?_⟩
  · rcases famVerts_snoc G F' C hC hv with h | ⟨j, rfl⟩
    · exact hfam_sub _ F' hF'v h
    · exact hTv z₀ hz₀ (iter_mem_orbit σ hinj z₀ j.1)
  · simp only [snocFamily, Finset.card_singleton] at h3 ⊢
    omega

theorem good_of_valid : ∀ (N : Finset (V × V)), Valid G N → Good G N := by
  intro N
  induction hc : N.card using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  intro hN
  subst hc
  have IH : ∀ T : Finset V, (removeT N T).card < N.card → Good G (removeT N T) :=
    fun T hT => ih _ hT _ rfl (valid_removeT G hN T)
  by_cases hA : ∃ p ∈ N, p.1 ∉ N.image Prod.snd
  · -- a path starts at `p.1`
    obtain ⟨p, hp, hpr⟩ := hA
    set T : Finset V := {p.1, p.2}
    obtain ⟨M', hM', hM'v, F', hF'v, hcnt⟩ := IH T (card_removeT_lt hp (by simp [T]))
    have hMC : IsMatching G {p} :=
      ⟨fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hN.1 p hp,
        fun q hq r hr hne => absurd ((Finset.mem_singleton.1 hq).trans
          (Finset.mem_singleton.1 hr).symm) hne⟩
    have hMCv : verts {p} = T := by ext v; simp [verts, T, eq_comm]
    obtain ⟨h1, h2, h3⟩ := combine G (X := ∅) hM' hM'v hMC hMCv.le
      (by intro v hv; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_verts.2 ⟨p, hp, Or.inl rfl⟩
          · exact mem_verts.2 ⟨p, hp, Or.inr rfl⟩)
      (by
        intro u hu huT
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
        refine Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, huT, fun hq2 => ?_⟩, rfl⟩
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq2 huT
        rcases hq2 with h | h
        · exact hpr (Finset.mem_image.2 ⟨q, hq, h⟩)
        · exact huT (Or.inl (congrArg Prod.fst (hN.2.2 q hq p hp h)))
      )
      (by intro u _ huT hu; rw [hMCv] at hu; exact absurd huT hu)
    exact ⟨_, h1, h2, F', hF'v.trans (by exact_mod_cast verts_removeT_sub N T),
      by simpa using h3.trans (by simpa using hcnt)⟩
  push_neg at hA
  by_cases hN0 : N = ∅
  · subst hN0; exact good_empty G
  exact good_caseB G N hN hA hN0 IH

end Main

end KCP

namespace KCF
open KCP

variable {Org V : Type*} [Fintype Org] [Fintype V]

theorem two_cycle_covers {E : Economy Org V} (h2 : E.graph.cycleBound = 2)
    (c : DirectedCycle E.graph) :
    ∃ a b, a ≠ b ∧ MutuallyCompatible E.graph a b ∧ ∀ x, c.Covers x ↔ x = a ∨ x = b := by
  have hl : c.length = 2 := by have := c.length_ge_two; have := c.length_le_bound; omega
  obtain ⟨l, h1, h2', f, hf, hc⟩ := c
  simp only at hl
  subst hl
  refine ⟨f 0, f 1, fun h => by have := hf h; simp at this, ⟨hc 0, ?_⟩, fun x => ?_⟩
  · have := hc 1
    simpa [cyclicSucc] using this
  · simp only [DirectedCycle.Covers]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

/-- Total weight of two-cycles through both `u` and `v`. -/
noncomputable def pairW {E : Economy Org V} (y : FractionalExchange E.graph) (u v : V) : ℝ :=
  (y.terms.map fun t => if t.1.Covers u ∧ t.1.Covers v ∧ u ≠ v then t.2 else 0).sum

theorem pairW_symm {E : Economy Org V} (y : FractionalExchange E.graph) (u v : V) :
    pairW y u v = pairW y v u := by
  unfold pairW
  congr 1
  apply List.map_congr_left
  intro t _
  congr 1
  apply propext
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨b, a, Ne.symm c⟩
  · rintro ⟨a, b, c⟩; exact ⟨b, a, Ne.symm c⟩

theorem sum_pairW {E : Economy Org V} (h2 : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (u : V) : ∑ v, pairW y u v = y.vertexLoad u := by
  unfold pairW FractionalExchange.vertexLoad
  obtain ⟨L⟩ := y
  simp only
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    obtain ⟨a, b, hab, -, hcov⟩ := two_cycle_covers h2 t.1
    by_cases hu : t.1.Covers u
    · rw [if_pos hu]
      have hu' := (hcov u).1 hu
      rcases hu' with rfl | rfl
      · rw [Finset.sum_eq_single b]
        · rw [if_pos ⟨hu, (hcov b).2 (Or.inr rfl), hab⟩]
        · intro v _ hv
          rw [if_neg]
          rintro ⟨-, hvc, hne⟩
          rcases (hcov v).1 hvc with rfl | rfl
          · exact hne rfl
          · exact hv rfl
        · simp
      · rw [Finset.sum_eq_single a]
        · rw [if_pos ⟨hu, (hcov a).2 (Or.inl rfl), Ne.symm hab⟩]
        · intro v _ hv
          rw [if_neg]
          rintro ⟨-, hvc, hne⟩
          rcases (hcov v).1 hvc with rfl | rfl
          · exact hv rfl
          · exact hne rfl
        · simp
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun v _ => by rw [if_neg]; rintro ⟨h, -⟩; exact hu h

theorem pairW_nonneg {E : Economy Org V} (y : FractionalExchange E.graph) (hy : y.IsFeasible)
    (u v : V) : 0 ≤ pairW y u v := by
  unfold pairW
  apply List.sum_nonneg
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  split_ifs
  · exact hy.1 t ht
  · exact le_rfl

theorem pairW_eq_zero {E : Economy Org V} (h2 : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (u v : V)
    (h : ¬ (u ≠ v ∧ MutuallyCompatible E.graph u v)) : pairW y u v = 0 := by
  unfold pairW
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hr
  rw [if_neg]
  rintro ⟨hu, hv, hne⟩
  apply h
  refine ⟨hne, ?_⟩
  obtain ⟨a, b, hab, hm, hcov⟩ := two_cycle_covers h2 t.1
  rcases (hcov u).1 hu with rfl | rfl <;> rcases (hcov v).1 hv with rfl | rfl
  · exact absurd rfl hne
  · exact hm
  · exact mutual_symm _ hm
  · exact absurd rfl hne

theorem pairW_le_one {E : Economy Org V} (h2 : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (hy : y.IsFeasible) (u v : V) : pairW y u v ≤ 1 := by
  calc pairW y u v ≤ ∑ w, pairW y u w :=
        Finset.single_le_sum (f := fun w => pairW y u w) (fun w _ => pairW_nonneg y hy u w)
          (Finset.mem_univ v)
    _ = y.vertexLoad u := sum_pairW h2 y u
    _ ≤ 1 := hy.2 u

end KCF

namespace KCF
open KCP CombOpt.Circulation

variable {Org V : Type*} [Fintype Org] [Fintype V]

abbrev Node (Org V : Type*) := Option (Org ⊕ (V ⊕ V))
abbrev Arc (Org V : Type*) := Org ⊕ (V ⊕ ((V × V) ⊕ V))

def tailF (E : Economy Org V) : Arc Org V → Node Org V
  | Sum.inl _ => none
  | Sum.inr (Sum.inl v) => if E.utilityBearing v then some (Sum.inl (E.owner v)) else none
  | Sum.inr (Sum.inr (Sum.inl q)) => some (Sum.inr (Sum.inl q.1))
  | Sum.inr (Sum.inr (Sum.inr v)) => some (Sum.inr (Sum.inr v))

def headF : Arc Org V → Node Org V
  | Sum.inl i => some (Sum.inl i)
  | Sum.inr (Sum.inl v) => some (Sum.inr (Sum.inl v))
  | Sum.inr (Sum.inr (Sum.inl q)) => some (Sum.inr (Sum.inr q.2))
  | Sum.inr (Sum.inr (Sum.inr _)) => none

def net (E : Economy Org V) : MultiDigraph (Node Org V) (Arc Org V) := ⟨tailF E, headF⟩

theorem excess_eq (E : Economy Org V) (x : Arc Org V → ℝ) (n : Node Org V) :
    excess (net E) x n = (∑ e, if headF e = n then x e else 0) -
      ∑ e, if tailF E e = n then x e else 0 := by
  unfold excess
  rw [Finset.sum_filter, Finset.sum_filter]
  rfl

theorem excess_none (E : Economy Org V) (x : Arc Org V → ℝ) :
    excess (net E) x none = (∑ v, x (Sum.inr (Sum.inr (Sum.inr v)))) -
      ((∑ i, x (Sum.inl i)) + ∑ v, if E.utilityBearing v then 0 else x (Sum.inr (Sum.inl v))) := by
  rw [excess_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp only [headF, tailF]
  simp only [reduceCtorEq, if_false, if_true, Finset.sum_const_zero, zero_add, add_zero]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

theorem excess_org (E : Economy Org V) (x : Arc Org V → ℝ) (i : Org) :
    excess (net E) x (some (Sum.inl i)) = x (Sum.inl i) -
      ∑ v, if E.utilityBearing v ∧ E.owner v = i then x (Sum.inr (Sum.inl v)) else 0 := by
  rw [excess_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp only [headF, tailF]
  simp only [reduceCtorEq, if_false, Finset.sum_const_zero, zero_add, add_zero, Option.some.injEq,
    Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

theorem excess_left (E : Economy Org V) (x : Arc Org V → ℝ) (u : V) :
    excess (net E) x (some (Sum.inr (Sum.inl u))) = x (Sum.inr (Sum.inl u)) -
      ∑ w, x (Sum.inr (Sum.inr (Sum.inl (u, w)))) := by
  rw [excess_eq]
  have h1 : ∀ v, (if tailF E (Sum.inr (Sum.inl v)) = (some (Sum.inr (Sum.inl u)) : Node Org V)
      then x (Sum.inr (Sum.inl v)) else 0) = 0 := by
    intro v; rw [if_neg]; by_cases hU : E.utilityBearing v <;> simp [tailF, hU]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, h1, Finset.sum_const_zero, zero_add]
  dsimp only [headF, tailF]
  simp only [reduceCtorEq, if_false, Finset.sum_const_zero, zero_add, add_zero, Option.some.injEq,
    Sum.inr.injEq, Sum.inl.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single u]
  · simp
  · intro b _ hb; rw [Finset.sum_eq_zero]; intro w _; rw [if_neg hb]
  · simp

theorem excess_right (E : Economy Org V) (x : Arc Org V → ℝ) (v : V) :
    excess (net E) x (some (Sum.inr (Sum.inr v))) =
      (∑ w, x (Sum.inr (Sum.inr (Sum.inl (w, v))))) - x (Sum.inr (Sum.inr (Sum.inr v))) := by
  rw [excess_eq]
  have h1 : ∀ w, (if tailF E (Sum.inr (Sum.inl w)) = (some (Sum.inr (Sum.inr v)) : Node Org V)
      then x (Sum.inr (Sum.inl w)) else 0) = 0 := by
    intro w; rw [if_neg]; by_cases hU : E.utilityBearing w <;> simp [tailF, hU]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, h1, Finset.sum_const_zero, zero_add]
  dsimp only [headF, tailF]
  simp only [reduceCtorEq, if_false, Finset.sum_const_zero, zero_add, add_zero, Option.some.injEq,
    Sum.inr.injEq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  try (congr 1
       refine Finset.sum_congr rfl fun w _ => ?_
       rw [Finset.sum_eq_single v]
       · simp
       · intro b _ hb; rw [if_neg (Ne.symm hb)]
       · simp)

end KCF

namespace KCF
open KCP CombOpt.Circulation

variable {Org V : Type*} [Fintype Org] [Fintype V]

theorem cycle_count_eq {G : CompatibilityGraph V}
    (c : DirectedCycle G) (P : Finset V) :
    (∑ j, if c.vertex j ∈ P then (1 : ℝ) else 0) = ∑ v ∈ P, if c.Covers v then (1 : ℝ) else 0 := by
  have h1 : ∀ j, (if c.vertex j ∈ P then (1 : ℝ) else 0) =
      ∑ v ∈ P, if c.vertex j = v then (1 : ℝ) else 0 := by
    intro j
    rw [Finset.sum_ite_eq]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : c.Covers v
  · obtain ⟨j0, rfl⟩ := hv
    rw [if_pos ⟨j0, rfl⟩]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (c.vertex_injective h)
    · simp
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    exact fun h => hv ⟨j, h⟩

theorem utility_eq_sum_load (E : Economy Org V)
    (y : FractionalExchange E.graph) (i : Org) :
    y.utility E i = ∑ v ∈ (Finset.univ.filter fun v => E.owner v = i ∧ E.utilityBearing v),
      y.vertexLoad v := by
  set P := Finset.univ.filter fun v => E.owner v = i ∧ E.utilityBearing v
  unfold FractionalExchange.utility FractionalExchange.vertexLoad
  obtain ⟨L⟩ := y
  simp only
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ← ih]
    congr 1
    have := cycle_count_eq t.1 P
    have hP : ∀ j, (E.owner (t.1.vertex j) = i ∧ E.utilityBearing (t.1.vertex j)) ↔
        t.1.vertex j ∈ P := by
      intro j; simp [P]
    simp_rw [hP]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

theorem load_nonneg {E : Economy Org V} (y : FractionalExchange E.graph) (hy : y.IsFeasible)
    (v : V) : 0 ≤ y.vertexLoad v := by
  unfold FractionalExchange.vertexLoad
  apply List.sum_nonneg
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  split_ifs
  · exact hy.1 t ht
  · exact le_rfl

/-- The two-cycle on a mutually compatible pair. -/
def pairCycle {G : CompatibilityGraph V} (p : V × V) (hp : p.1 ≠ p.2 ∧ MutuallyCompatible G p.1 p.2) :
    DirectedCycle G where
  length := 2
  length_ge_two := le_rfl
  length_le_bound := G.cycleBound_ge_two
  vertex := ![p.1, p.2]
  vertex_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  compatible := by
    intro i
    fin_cases i
    · simpa [cyclicSucc] using hp.2.1
    · simpa [cyclicSucc] using hp.2.2

theorem pairCycle_covers {G : CompatibilityGraph V} (p : V × V) hp (v : V) :
    (pairCycle (G := G) p hp).Covers v ↔ p.1 = v ∨ p.2 = v := by
  simp only [DirectedCycle.Covers, pairCycle]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The exchange formed by a matching. -/
def matchingExchange {G : CompatibilityGraph V} (M : Finset (V × V)) (hM : IsMatching G M) :
    Exchange G where
  cycles := M.attach.toList.map fun p => pairCycle p.1 (hM.1 p.1 p.2)
  vertex_disjoint := by
    intro c₁ h₁ c₂ h₂ hne v hv
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 h₁
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 h₂
    have hpq : p.1 ≠ q.1 := fun h => hne (by
      have : p = q := Subtype.ext h
      subst this; rfl)
    obtain ⟨a, b, c, d⟩ := hM.2 p.1 p.2 q.1 q.2 hpq
    rw [pairCycle_covers, pairCycle_covers] at hv
    rcases hv with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> simp_all

theorem matchingExchange_covers {G : CompatibilityGraph V} (M : Finset (V × V))
    (hM : IsMatching G M) (v : V) : (matchingExchange M hM).Covers v ↔ v ∈ verts M := by
  rw [mem_verts]
  constructor
  · rintro ⟨c, hc, hcv⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨p.1, p.2, (pairCycle_covers _ _ v).1 hcv⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨_, List.mem_map.2 ⟨⟨p, hp⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩,
      (pairCycle_covers _ _ v).2 h⟩

theorem main (E : Economy Org V) (h2 : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (hy : y.IsFeasible) (ν : ℕ)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    ∃ X : Exchange E.graph, aggregateDeficit E (y.utilityFloor E) X ≤ ν := by
  set b := y.utilityFloor E with hbdef
  let lo : Arc Org V → EReal := fun e => match e with
    | Sum.inl i => (((b i : ℕ) : ℝ) : EReal)
    | _ => 0
  let hi : Arc Org V → EReal := fun e => match e with
    | Sum.inl _ => ⊤
    | Sum.inr (Sum.inr (Sum.inl q)) =>
        if q.1 ≠ q.2 ∧ MutuallyCompatible E.graph q.1 q.2 then 1 else 0
    | _ => 1
  let x : Arc Org V → ℝ := fun e => match e with
    | Sum.inl i => y.utility E i
    | Sum.inr (Sum.inl v) => y.vertexLoad v
    | Sum.inr (Sum.inr (Sum.inl q)) => pairW y q.1 q.2
    | Sum.inr (Sum.inr (Sum.inr v)) => y.vertexLoad v
  have hutil : ∀ i, y.utility E i =
      ∑ v, if E.utilityBearing v ∧ E.owner v = i then y.vertexLoad v else 0 := by
    intro i
    rw [utility_eq_sum_load, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [and_comm]
  have hcirc : IsCirculation (net E) x := by
    intro n
    rcases n with _ | (i | (u | v))
    · rw [excess_none]
      simp only [x, hutil]
      rw [Finset.sum_comm]
      have : ∀ v, (∑ i, if E.utilityBearing v ∧ E.owner v = i then y.vertexLoad v else 0) =
          if E.utilityBearing v then y.vertexLoad v else 0 := by
        intro v
        by_cases hU : E.utilityBearing v
        · simp [hU]
        · simp [hU]
      simp only [this, ← Finset.sum_add_distrib]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    · rw [excess_org]; simp only [x, hutil]; ring
    · rw [excess_left]; simp only [x]; rw [sum_pairW h2]; ring
    · rw [excess_right]; simp only [x]
      simp_rw [pairW_symm y _ v]
      rw [sum_pairW h2]; ring
  have hu0 : ∀ i, 0 ≤ y.utility E i := fun i => by
    rw [hutil]; exact Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact load_nonneg y hy v
      · exact le_rfl
  have hbd : ∀ e, lo e ≤ (x e : EReal) ∧ (x e : EReal) ≤ hi e := by
    intro e
    rcases e with i | (v | (q | v))
    · refine ⟨?_, le_top⟩
      simp only [lo, x]
      apply EReal.coe_le_coe_iff.2
      have := Int.floor_le (y.utility E i)
      have hnn : 0 ≤ ⌊y.utility E i⌋ := Int.floor_nonneg.2 (hu0 i)
      have e : ((Int.toNat ⌊y.utility E i⌋ : ℕ) : ℝ) = ((⌊y.utility E i⌋ : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg hnn; exact_mod_cast this
      simp only [hbdef, FractionalExchange.utilityFloor, e]
      exact this
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (load_nonneg y hy v), EReal.coe_le_coe_iff.2 (hy.2 v)⟩
    · simp only [lo, hi, x]
      refine ⟨EReal.coe_le_coe_iff.2 (pairW_nonneg y hy _ _), ?_⟩
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 (pairW_le_one h2 y hy _ _)
      · rw [pairW_eq_zero h2 y _ _ h]; simp
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (load_nonneg y hy v), EReal.coe_le_coe_iff.2 (hy.2 v)⟩
  have hlo : ∀ e, lo e ≠ ⊤ := by
    intro e; rcases e with i | (v | (q | v)) <;> simp [lo]
    exact EReal.natCast_ne_top _
  have hhi : ∀ e, hi e ≠ ⊥ := by
    intro e; rcases e with i | (v | (q | v)) <;> simp only [hi] <;> try split_ifs
    all_goals (try simp) <;> exact EReal.coe_ne_bot 1
  have hlohi : ∀ e, lo e ≤ hi e := fun e => (hbd e).1.trans (hbd e).2
  have hIlo : IsIntegralBound lo := by
    intro e _ _
    rcases e with i | (v | (q | v))
    · exact ⟨b i, by simp [lo]⟩
    all_goals exact ⟨0, by simp [lo]⟩
  have hIhi : IsIntegralBound hi := by
    intro e h1 _
    rcases e with i | (v | (q | v))
    · exact absurd rfl h1
    · exact ⟨1, by simp [hi]⟩
    · simp only [hi]; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [hi]⟩
  obtain ⟨hreal, hint⟩ := theorem_3_17 (net E) lo hi hlo hhi hlohi
  have hcut := hreal.1 ⟨x, hcirc, hbd⟩
  obtain ⟨z, hzint, hzcirc, hzbd⟩ := (hint hIlo hIhi).2 hcut
  -- extracted facts about the integral circulation
  let zm : V × V → ℝ := fun q => z (Sum.inr (Sum.inr (Sum.inl q)))
  have hzm01 : ∀ q, zm q = 0 ∨ zm q = 1 := by
    intro q
    obtain ⟨n, hn⟩ := hzint (Sum.inr (Sum.inr (Sum.inl q)))
    have h1 := (hzbd (Sum.inr (Sum.inr (Sum.inl q)))).1
    have h2 := (hzbd (Sum.inr (Sum.inr (Sum.inl q)))).2
    simp only [lo, hi] at h1 h2
    have h0 : (0 : ℝ) ≤ zm q := by exact_mod_cast h1
    have h1' : zm q ≤ 1 := by
      split_ifs at h2
      · exact_mod_cast h2
      · have : zm q ≤ 0 := by exact_mod_cast h2
        linarith
    simp only [zm] at h0 h1' ⊢
    rw [hn] at h0 h1' ⊢
    have : (0 : ℤ) ≤ n := by exact_mod_cast h0
    have : n ≤ 1 := by exact_mod_cast h1'
    interval_cases n <;> simp
  have hzm_nn : ∀ q, 0 ≤ zm q := fun q => by rcases hzm01 q with h | h <;> rw [h] <;> norm_num
  have hzm_cond : ∀ q, zm q = 1 → q.1 ≠ q.2 ∧ MutuallyCompatible E.graph q.1 q.2 := by
    intro q hq
    have h2 := (hzbd (Sum.inr (Sum.inr (Sum.inl q)))).2
    simp only [hi] at h2
    split_ifs at h2 with h
    · exact h
    · have : zm q ≤ 0 := by exact_mod_cast h2
      linarith
  have hleft : ∀ u, z (Sum.inr (Sum.inl u)) = ∑ w, zm (u, w) := by
    intro u; have := hzcirc (some (Sum.inr (Sum.inl u))); rw [excess_left] at this; linarith
  have hright : ∀ v, ∑ w, zm (w, v) = z (Sum.inr (Sum.inr (Sum.inr v))) := by
    intro v; have := hzcirc (some (Sum.inr (Sum.inr v))); rw [excess_right] at this; linarith
  have horg : ∀ i, z (Sum.inl i) =
      ∑ v, if E.utilityBearing v ∧ E.owner v = i then z (Sum.inr (Sum.inl v)) else 0 := by
    intro i; have := hzcirc (some (Sum.inl i)); rw [excess_org] at this; linarith
  have hinL1 : ∀ u, z (Sum.inr (Sum.inl u)) ≤ 1 := by
    intro u; have := (hzbd (Sum.inr (Sum.inl u))).2; simp only [hi] at this; exact_mod_cast this
  have houtR1 : ∀ v, z (Sum.inr (Sum.inr (Sum.inr v))) ≤ 1 := by
    intro v; have := (hzbd (Sum.inr (Sum.inr (Sum.inr v)))).2; simp only [hi] at this
    exact_mod_cast this
  have horgb : ∀ i, (b i : ℝ) ≤ z (Sum.inl i) := by
    intro i; have := (hzbd (Sum.inl i)).1; simp only [lo] at this; exact_mod_cast this
  -- the arc set
  let N : Finset (V × V) := Finset.univ.filter fun q => zm q = 1
  have two_le : ∀ (f : V → ℝ), (∀ w, 0 ≤ f w) → ∀ v w, v ≠ w → f v = 1 → f w = 1 →
      2 ≤ ∑ w, f w := by
    intro f hf v w hvw hv hw
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {v, w})
      (fun x _ _ => hf x)
    rw [Finset.sum_pair hvw, hv, hw] at this
    linarith
  have hvalid : Valid E.graph N := by
    refine ⟨fun p hp => hzm_cond p (Finset.mem_filter.1 hp).2, fun p hp q hq h => ?_,
      fun p hp q hq h => ?_⟩
    · by_contra hne
      have hp2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h h2)
      have := two_le (fun w => zm (p.1, w)) (fun w => hzm_nn _) p.2 q.2 hp2
        (Finset.mem_filter.1 hp).2 (by rw [h]; exact (Finset.mem_filter.1 hq).2)
      rw [← hleft] at this
      linarith [hinL1 p.1]
    · by_contra hne
      have hp1 : p.1 ≠ q.1 := fun h1 => hne (Prod.ext h1 h)
      have := two_le (fun w => zm (w, p.2)) (fun w => hzm_nn _) p.1 q.1 hp1
        (Finset.mem_filter.1 hp).2 (by rw [h]; exact (Finset.mem_filter.1 hq).2)
      rw [hright] at this
      linarith [houtR1 p.2]
  have hinL : ∀ u, z (Sum.inr (Sum.inl u)) = if u ∈ dom N then 1 else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
      have hq1 := (Finset.mem_filter.1 hq).2
      have : zm q ≤ ∑ w, zm (q.1, w) :=
        Finset.single_le_sum (f := fun w => zm (q.1, w)) (fun w _ => hzm_nn _)
          (Finset.mem_univ q.2)
      rw [← hleft] at this
      linarith [hinL1 q.1]
    · rw [hleft]
      refine Finset.sum_eq_zero fun w _ => ?_
      rcases hzm01 (u, w) with h | h
      · exact h
      · exact absurd (Finset.mem_image.2 ⟨(u, w), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
          rfl⟩) hu
  have hcountN : ∀ i, b i ≤
      ((dom N).filter fun v => E.utilityBearing v ∧ E.owner v = i).card := by
    intro i
    have h := horgb i
    rw [horg] at h
    simp only [hinL] at h
    have : (∑ v, if E.utilityBearing v ∧ E.owner v = i then
        (if v ∈ dom N then (1 : ℝ) else 0) else 0) =
        ((dom N).filter fun v => E.utilityBearing v ∧ E.owner v = i).card := by
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ (dom N))]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [hv]
      · intro v _ hv; simp [hv]
    rw [this] at h
    exact_mod_cast h
  obtain ⟨M, hM, _hMN, F, _hFN, hcard⟩ := KCP.good_of_valid E.graph N hvalid
  refine ⟨matchingExchange M hM, ?_⟩
  have hper : ∀ i, positiveDeficit (b i) (organizationUtility E (matchingExchange M hM) i) ≤
      ((dom N).filter fun v => (E.utilityBearing v ∧ E.owner v = i) ∧ v ∉ verts M).card := by
    intro i
    have hu : ((dom N).filter fun v => (E.utilityBearing v ∧ E.owner v = i) ∧ v ∈ verts M).card ≤
        organizationUtility E (matchingExchange M hM) i := by
      unfold organizationUtility
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hv.2.1.2, hv.2.1.1, (matchingExchange_covers M hM v).2 hv.2.2⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (dom N).filter fun v => E.utilityBearing v ∧ E.owner v = i) (fun v => v ∈ verts M)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hc := hcountN i
    unfold positiveDeficit
    split_ifs <;> omega
  have hsum : (∑ i, ((dom N).filter fun v =>
      (E.utilityBearing v ∧ E.owner v = i) ∧ v ∉ verts M).card) ≤
      ((dom N).filter (· ∉ verts M)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := E.owner) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨⟨hv.1, hv.2.2⟩, hv.2.1.2⟩
  have hF := hν.2 F
  show (∑ i, positiveDeficit (b i) (organizationUtility E (matchingExchange M hM) i)) ≤ ν
  calc (∑ i, positiveDeficit (b i) (organizationUtility E (matchingExchange M hM) i))
      ≤ ∑ i, ((dom N).filter fun v =>
        (E.utilityBearing v ∧ E.owner v = i) ∧ v ∉ verts M).card := Finset.sum_le_sum fun i _ => hper i
    _ ≤ ν := hsum.trans (hcard.trans hF)

end KCF

end

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hpairwise : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (hy : y.IsFeasible) (ν : ℕ)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    ∃ X : Exchange E.graph, aggregateDeficit E (y.utilityFloor E) X ≤ ν :=
  KCF.main E hpairwise y hy ν hν
