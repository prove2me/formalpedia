-- Prove2me | solution 1 for MinModulusMission.minimum_rigid_cube_reflected_double_count
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T08:02:06.459103+00:00
-- url     : https://prove2.me/submissions/19ec25e3-a323-473a-94e1-5cb7686cbdf8

import Mathlib
set_option autoImplicit false
open Finset
open scoped Classical
namespace DoublingEscape
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
def ind (S : Finset ι) (i : ι) : ℕ := if i ∈ S then 1 else 0

theorem sum_ind (S : Finset ι) : ∑ i, ind S i = S.card := by
  simp [ind]

theorem sum_ind_smul (S : Finset ι) (b : ι → G) :
    ∑ i, ind S i • b i = ∑ i ∈ S, b i := by
  simp [ind]

end DoublingEscape
open Finset DoublingEscape
namespace MinimumCubeEscape
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
variable (z : ι → G)

theorem rigidity_of_full_sum
    (hfull : ∀ k : ι → ℕ, (∑ i, k i) ≤ Fintype.card ι →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (T : Finset ι) (k : ι → ℕ) (hk : (∑ i, k i) ≤ T.card)
    (hs : (∑ i, k i • z i) = ∑ i ∈ T, z i) : ∀ i, k i = ind T i := by
  let k' := fun i => k i + ind Tᶜ i
  have hc : T.card + Tᶜ.card = Fintype.card ι := by simp
  have hw : (∑ i, k' i) ≤ Fintype.card ι := by
    simp only [k', sum_add_distrib, sum_ind]
    omega
  have he : (∑ i, k' i • z i) = ∑ i, z i := by
    simp only [k', add_smul, sum_add_distrib, sum_ind_smul, hs]
    exact sum_add_sum_compl T z
  intro i
  have hh := hfull k' hw he i
  by_cases hi : i ∈ T <;> simp_all [k', ind]

variable (hr : ∀ (T : Finset ι) (k : ι → ℕ), (∑ i, k i) ≤ T.card →
  (∑ i, k i • z i) = ∑ i ∈ T, z i → ∀ i, k i = ind T i)
include hr

theorem cube_injective : Function.Injective (fun S : Finset ι => ∑ i ∈ S, z i) := by
  suffices aux : ∀ S T : Finset ι, S.card ≤ T.card →
      (∑ i ∈ S, z i) = (∑ i ∈ T, z i) → S = T by
    intro S T he
    rcases le_total S.card T.card with hl | hl
    · exact aux S T hl he
    · exact (aux T S hl he.symm).symm
  intro S T hl he
  have hh := hr T (ind S) (by simpa [sum_ind] using hl) (by
    simpa [sum_ind_smul] using he)
  ext i
  have hi := hh i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [ind]

end MinimumCubeEscape
namespace CyclicInvolution
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]

theorem unique_nonzero_involution (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx2 : 2 • x = 0) (hy2 : 2 • y = 0) : x = y := by
  classical
  by_contra hxy
  have hsub : ({0, x, y} : Finset G) ⊆ univ.filter (fun z => 2 • z = 0) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [hx2, hy2]
  have hc := card_le_card hsub
  have hb := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) (by omega)
  have hthree : ({0, x, y} : Finset G).card = 3 := by
    simp [hxy, Ne.symm hx, Ne.symm hy]
  omega

theorem double_fiber_coherence (a b d e : G) (hab : a ≠ b) (hde : d ≠ e)
    (h2ab : 2 • a = 2 • b) (h2de : 2 • d = 2 • e) : a - b = d - e := by
  apply unique_nonzero_involution
  · exact sub_ne_zero.mpr hab
  · exact sub_ne_zero.mpr hde
  · rw [nsmul_sub, h2ab, sub_self]
  · rw [nsmul_sub, h2de, sub_self]

end CyclicInvolution
namespace CyclicCubeDoubling
open Finset
open scoped Classical
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
variable (z : ι → G)
variable (hc : Function.Injective (fun S : Finset ι => ∑ i ∈ S, z i))
include hc

theorem atom_injective : Function.Injective z := by
  intro a b he
  have hh : ({a} : Finset ι) = {b} := hc (by simpa using he)
  simpa using hh

theorem atom_ne_zero (a : ι) : z a ≠ 0 := by
  intro he
  have hh : ({a} : Finset ι) = ∅ := hc (by simpa using he)
  simp at hh

theorem double_injective_away_from_collision (a b : ι) (hab : a ≠ b)
    (he : 2 • z a = 2 • z b) :
    Set.InjOn (fun i => 2 • z i) {i | i ≠ a} := by
  classical
  intro p hp q hq hpq
  by_contra hne
  have hd := CyclicInvolution.double_fiber_coherence (z a) (z b) (z p) (z q)
    (fun h => hab (atom_injective z hc h))
    (fun h => hne (atom_injective z hc h)) he hpq
  have hs : z a + z q = z b + z p := by
    exact ((sub_eq_sub_iff_add_eq_add).mp hd).trans (add_comm _ _)
  have hbp : b ≠ p := by
    intro hbp
    rw [← hbp, ← two_nsmul, ← he, two_nsmul] at hs
    exact hq (atom_injective z hc (add_left_cancel hs))
  have hsets : ({a,q} : Finset ι) = {b,p} := hc (by
    simpa [Ne.symm hq, hbp] using hs)
  have ha : a ∈ ({b,p} : Finset ι) := hsets ▸ (by simp)
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with ha | ha
  · exact hab ha
  · exact hp ha.symm

theorem double_image_card (S : Finset ι) :
    S.card ≤ (S.image (fun i => 2 • z i)).card + 1 := by
  classical
  by_cases hi : Set.InjOn (fun i => 2 • z i) (S : Set ι)
  · rw [card_image_of_injOn hi]
    omega
  · simp only [Set.InjOn] at hi
    push Not at hi
    obtain ⟨a, ha, b, hb, he, hab⟩ := hi
    have hdel : Set.InjOn (fun i => 2 • z i) ((S.erase a : Finset ι) : Set ι) := by
      intro p hp q hq hpq
      exact double_injective_away_from_collision z hc a b hab he
        (mem_erase.mp hp).1 (mem_erase.mp hq).1 hpq
    have hle := card_le_card (image_subset_image (erase_subset a S) (f := fun i => 2 • z i))
    rw [card_image_of_injOn hdel, card_erase_of_mem ha] at hle
    omega

theorem double_injective_of_zero (a : ι) (ha : 2 • z a = 0) :
    Function.Injective (fun i => 2 • z i) := by
  classical
  intro b c he
  dsimp only at he
  by_contra hbc
  have hh : z a = z b - z c := CyclicInvolution.unique_nonzero_involution _ _
    (atom_ne_zero z hc a) (sub_ne_zero.mpr (fun h => hbc (atom_injective z hc h)))
    ha (by rw [nsmul_sub, he, sub_self])
  have hs : z b = z a + z c := by
    rw [hh, sub_add_cancel]
  have hac : a ≠ c := by
    intro heq
    have hzero : z b = 0 := by rw [← heq, ← two_nsmul, ha] at hs; exact hs
    exact atom_ne_zero z hc b hzero
  have hsets : ({b} : Finset ι) = {a,c} := hc (by simpa [hac] using hs)
  have hcard := congrArg Finset.card hsets
  simp [hac] at hcard

end CyclicCubeDoubling

/-! Distinct doubled top atoms and their reflections give two disjoint
families outside a minimum-rigid cube. This is an aggregate count. -/
set_option autoImplicit false
open Finset DoublingEscape
open scoped Classical
namespace MinimumCubeDoubleCount
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
variable (K : ℕ) (z : Fin K → G)
variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i=1)
include hmin

theorem top_outside (a : Fin K) (ha0 : 2 • z a ≠ 0)
    (ha1 : ∀ b, 2 • z a ≠ z b) (S : Finset (Fin K)) :
    2 • z a ≠ ∑ i ∈ S, z i := by
  classical
  intro he
  by_cases hs : S.card ≤ 1
  · rcases S.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
    · exact ha0 (by simpa using he)
    · have hS : S={b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
        (by simpa using hs)).symm
      exact ha1 b (by simpa [hS] using he)
  · let k := fun i => 2 * ind {a} i
    have hw : (∑ i, k i) ≤ S.card := by simp [k,← mul_sum,sum_ind]; omega
    have hv : (∑ i, k i • z i) = ∑ i ∈ S, z i := by
      simpa [k,mul_smul,← smul_sum,sum_ind_smul] using he
    have hh := MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin) S k hw hv a
    by_cases ha : a ∈ S <;> simp [k,ind,ha] at hh

theorem two_doubles_ne_full (hK : 4 ≤ K) (a b : Fin K) :
    2 • z a + 2 • z b ≠ ∑ i, z i := by
  classical
  intro he
  let k := fun i => 2 * ind {a} i + 2 * ind {b} i
  have hw : (∑ i, k i) ≤ K := by simp [k,sum_add_distrib,← mul_sum,sum_ind]; omega
  have hv : (∑ i, k i • z i) = ∑ i, z i := by
    simpa [k,add_smul,sum_add_distrib,mul_smul,← smul_sum,sum_ind_smul] using he
  have hh := hmin k hw hv a
  simp [k,ind] at hh
  omega

theorem top_image_count (m : ℕ)
    (ht : (univ.filter (fun b : Fin K => ∃ a, 2 • z a=z b)).card < m) :
    K ≤ ((univ.filter (fun a : Fin K => 2 • z a≠0 ∧ ∀ b, 2 • z a≠z b)).image
      (fun a => 2 • z a)).card + m := by
  classical
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  let T := univ.filter (fun b : Fin K => ∃ a, 2 • z a=z b)
  let P := univ.filter (fun a : Fin K => 2 • z a≠0 ∧ ∀ b, 2 • z a≠z b)
  let D := P.image (fun a => 2 • z a)
  let B := univ.image (fun a : Fin K => 2 • z a)
  let A := T.image z
  have hA : A.card ≤ T.card := card_image_le
  have hT : T.card < m := ht
  change K ≤ D.card+m
  have cover (a : Fin K) (ha : 2 • z a≠0) : 2 • z a ∈ D ∪ A := by
    by_cases hp : a ∈ P
    · exact mem_union_left _ (mem_image.mpr ⟨a,hp,rfl⟩)
    · have hhit : ∃ b, 2 • z a=z b := by
        simpa [P,ha] using hp
      obtain ⟨b,hb⟩ := hhit
      exact mem_union_right _ (mem_image.mpr ⟨b,by simp [T]; exact ⟨a,hb⟩,hb.symm⟩)
  by_cases hz : ∃ a, 2 • z a=0
  · obtain ⟨a,ha⟩ := hz
    have hi := CyclicCubeDoubling.double_injective_of_zero z hc a ha
    have hB : B.card=K := by simp [B,card_image_of_injective _ hi]
    have hsub : B ⊆ insert 0 (D ∪ A) := by
      intro x hx
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      by_cases hb : 2 • z b=0
      · simp [hb]
      · exact mem_insert_of_mem (cover b hb)
    have hb := card_le_card hsub
    have hu := card_union_le D A
    have hi := card_insert_le 0 (D ∪ A)
    omega
  · have hB : K ≤ B.card+1 := by
      simpa only [card_univ,Fintype.card_fin] using CyclicCubeDoubling.double_image_card z hc univ
    have hsub : B ⊆ D ∪ A := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact cover a (fun ha => hz ⟨a,ha⟩)
    have hb := card_le_card hsub
    have hu := card_union_le D A
    omega

theorem cube_plus_reflected_doubles (hK : 4 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun b : Fin K => ∃ a, 2 • z a=z b)).card < m) :
    2^K+2*(K-m) ≤ Fintype.card G := by
  classical
  let C := univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i)
  let P := univ.filter (fun a : Fin K => 2 • z a≠0 ∧ ∀ b, 2 • z a≠z b)
  let D := P.image (fun a => 2 • z a)
  let reflect : G → G := fun x => (∑ i, z i)-x
  let R := D.image reflect
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hC : C.card=2^K := by simp [C,card_image_of_injective _ hc]
  have hD : K ≤ D.card+m := top_image_count K z hmin m ht
  have hrinj : Function.Injective reflect := by intro x y he; simpa [reflect] using he
  have hR : R.card=D.card := card_image_of_injective _ hrinj
  have hCD : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hd
    obtain ⟨S,_,hS⟩ := mem_image.mp hx
    obtain ⟨a,ha,hax⟩ := mem_image.mp hd
    have hp := (mem_filter.mp ha).2
    exact top_outside K z hmin a hp.1 hp.2 S (hax.trans hS.symm)
  have hreflect (x : G) (hx : x ∈ C) : reflect x ∈ C := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    apply mem_image.mpr
    refine ⟨Sᶜ,mem_univ _,?_⟩
    have hh := sum_add_sum_compl S z
    dsimp only [reflect]
    apply eq_sub_iff_add_eq.mpr
    simpa [add_comm] using hh
  have hCR : Disjoint C R := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    have hh := hreflect (reflect d) hx
    have hdd : reflect (reflect d)=d := by simp [reflect]
    rw [hdd] at hh
    exact disjoint_left.mp hCD hh hd
  have hDR : Disjoint D R := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨a,ha,hax⟩ := mem_image.mp hx
    obtain ⟨d,hd,hdx⟩ := mem_image.mp hr
    obtain ⟨b,hb,hbd⟩ := mem_image.mp hd
    have he : 2 • z a+2 • z b=∑ i, z i := by
      rw [hax,hbd,← hdx]
      simp [reflect]
    exact two_doubles_ne_full K z hmin hK a b he
  have hall : Disjoint (C ∪ D) R := disjoint_union_left.mpr ⟨hCR,hDR⟩
  have hbound := card_le_univ ((C ∪ D) ∪ R)
  rw [card_union_of_disjoint hall,card_union_of_disjoint hCD,hC,hR] at hbound
  omega

end MinimumCubeDoubleCount

theorem solution (K q m : ℕ) (hq : 0 < q) (hK : 4 ≤ K) (z : Fin K → ZMod q)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (Finset.univ.filter (fun b : Fin K => ∃ a, 2 • z a = z b)).card < m) :
    2 ^ K + 2 * (K-m) ≤ q := by
  letI : NeZero q := ⟨hq.ne'⟩
  simpa using MinimumCubeDoubleCount.cube_plus_reflected_doubles K z hmin hK m (by simpa using ht)

#print axioms solution
