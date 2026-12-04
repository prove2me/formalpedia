-- Prove2me | solution 1 for MinModulusMission.minimum_rigid_cube_two_degree_reflection_bound
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T08:21:14.476801+00:00
-- url     : https://prove2.me/submissions/380c0488-5ae8-4494-bb84-93b1c5667698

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

/-! All-degree reflection counting in a finite abelian group. The two
outside families may have different weight cutoffs. -/
set_option autoImplicit false
open Finset DoublingEscape
open scoped Classical
namespace MinimumCubeReflection
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (K : ℕ) (z : Fin K → G)

noncomputable def cube : Finset G := univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i)
noncomputable def lowValues (r : ℕ) : Finset G :=
  univ.filter (fun x => ∃ k : Fin K → ℕ, (∑ i, k i) ≤ r ∧ (∑ i, k i • z i)=x)
noncomputable def outside (r : ℕ) : Finset G := lowValues K z r \ cube K z

theorem binary_mem_cube (k : Fin K → ℕ) (hk : ∀ i, k i ≤ 1) :
    (∑ i, k i • z i) ∈ cube K z := by
  classical
  let S := univ.filter (fun i => k i=1)
  have hind : ∀ i, k i=ind S i := by
    intro i
    by_cases hi : k i=1
    · simp [S,ind,hi]
    · have hz : k i=0 := by have := hk i; omega
      simp [S,ind,hz]
  apply mem_image.mpr
  refine ⟨S,mem_univ _,?_⟩
  simp only [hind,sum_ind_smul]

variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i)=∑ i, z i → ∀ i, k i=1)
include hmin

theorem outside_reflected_disjoint (r s : ℕ) (hrs : r+s ≤ K) :
    Disjoint (outside K z r) ((outside K z s).image (fun x => (∑ i, z i)-x)) := by
  classical
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxv,hxc⟩ := mem_sdiff.mp hx
  obtain ⟨k,hkw,hkx⟩ := (mem_filter.mp hxv).2
  obtain ⟨y,hy,hyx⟩ := mem_image.mp hy
  obtain ⟨l,hlw,hly⟩ := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hw : (∑ i, (k i + l i)) ≤ K := by rw [sum_add_distrib]; omega
  have he : (∑ i, (k i + l i) • z i)=∑ i, z i := by
    simp only [add_smul,sum_add_distrib,hkx,hly]
    rw [← hyx]
    abel
  have hk : ∀ i, k i ≤ 1 := by intro i; have := hmin _ hw he i; omega
  exact hxc (hkx ▸ binary_mem_cube K z k hk)

theorem cube_plus_two_outside (r s : ℕ) (hrs : r+s ≤ K) :
    2^K+(outside K z r).card+(outside K z s).card ≤ Fintype.card G := by
  classical
  let C := cube K z
  let D := outside K z r
  let E := outside K z s
  let f : G → G := fun x => (∑ i,z i)-x
  let R := E.image f
  have hi := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hC : C.card=2^K := by simp [C,cube,card_image_of_injective _ hi]
  have hfinj : Function.Injective f := by intro x y he; simpa [f] using he
  have hR : R.card=E.card := card_image_of_injective _ hfinj
  have hCD : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hd
    exact (mem_sdiff.mp hd).2 hx
  have hreflect (x : G) (hx : x ∈ C) : f x ∈ C := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp hx
    apply mem_image.mpr
    refine ⟨Sᶜ,mem_univ _,?_⟩
    dsimp only [f]
    apply eq_sub_iff_add_eq.mpr
    simpa [add_comm] using sum_add_sum_compl S z
  have hCR : Disjoint C R := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    have hh := hreflect (f d) hx
    have hdd : f (f d)=d := by simp [f]
    rw [hdd] at hh
    exact (mem_sdiff.mp hd).2 hh
  have hDR : Disjoint D R := outside_reflected_disjoint K z hmin r s hrs
  have hall : Disjoint (C ∪ D) R := disjoint_union_left.mpr ⟨hCR,hDR⟩
  have hb := card_le_univ ((C ∪ D) ∪ R)
  rw [card_union_of_disjoint hall,card_union_of_disjoint hCD,hC,hR] at hb
  exact hb

end MinimumCubeReflection

theorem solution (G : Type) [AddCommGroup G] [Fintype G]
    (K r s : ℕ) (hrs : r+s ≤ K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i)=∑ i, z i → ∀ i, k i=1) :
    let C : Finset G := Finset.univ.image (fun S : Finset (Fin K) => ∑ i ∈ S, z i)
    let V : ℕ → Finset G := fun d => Finset.univ.filter (fun x =>
      ∃ k : Fin K → ℕ, (∑ i, k i) ≤ d ∧ (∑ i, k i • z i)=x)
    2^K+(V r \ C).card+(V s \ C).card ≤ Fintype.card G := by
  exact MinimumCubeReflection.cube_plus_two_outside K z hmin r s hrs

#print axioms solution
