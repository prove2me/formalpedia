-- Prove2me | solution 1 for MinModulusMission.minimum_rigid_five_cube_two_target_bound
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:11:23.202993+00:00
-- url     : https://prove2.me/submissions/8e334529-5705-421a-ae13-4384ff2cbaf3

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
import Theorems.hex_b0.hex_78.Thm_MinModulusMission_minimum_cube_certificate_40_low
import Theorems.hex_d9.hex_a5.Thm_MinModulusMission_minimum_cube_certificate_40_middle
import Theorems.hex_0f.hex_a0.Thm_MinModulusMission_minimum_cube_certificate_40_high
import Theorems.hex_c2.hex_02.Thm_MinModulusMission_minimum_cube_certificate_41_low
import Theorems.hex_ee.hex_19.Thm_MinModulusMission_minimum_cube_certificate_41_middle
import Theorems.hex_1c.hex_39.Thm_MinModulusMission_minimum_cube_certificate_41_high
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


/-! Escape from a minimum-weight-rigid cube. A completely blocked nonempty
subset forces a doubled atom to be zero or an atom outside that subset.
This supplies singleton Hall inequalities for complementary pairs, not Hall
inequalities for arbitrary families. -/
set_option autoImplicit false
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

theorem blocked_shape (S T : Finset ι) (i : ι) (hi : i ∈ S)
    (he : (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    i ∉ T ∧ T.card ≤ S.card := by
  have hn : i ∉ T := by
    intro hit
    have hs : (∑ j ∈ S, z j) = ∑ j ∈ T.erase i, z j :=
      add_right_cancel (he.trans (sum_erase_add T z hit).symm)
    have heq := cube_injective z hr hs
    have : i ∈ T.erase i := heq ▸ hi
    simp at this
  refine ⟨hn, ?_⟩
  by_contra hcard
  let k := fun j => ind S j + ind {i} j
  have hw : (∑ j, k j) ≤ T.card := by
    simp only [k, sum_add_distrib, sum_ind, card_singleton]
    omega
  have hs : (∑ j, k j • z j) = ∑ j ∈ T, z j := by
    simpa [k, add_smul, sum_add_distrib, sum_ind_smul] using he
  have hh := hr T k hw hs i
  simp [k, ind, hi, hn] at hh

theorem blocked_subset_has_outgoing_double (S : Finset ι) (hS : S.Nonempty)
    (hblock : ∀ i ∈ S, ∃ T : Finset ι, (∑ j ∈ S, z j) + z i = ∑ j ∈ T, z j) :
    ∃ i ∈ S, 2 • z i = 0 ∨ ∃ b ∉ S, 2 • z i = z b := by
  classical
  choose T hT using hblock
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image
    (fun i => if hi : i ∈ S then (T i hi).card else 0) hS
  let U := T i hi
  have he : (∑ j ∈ S, z j) + z i = ∑ j ∈ U, z j := hT i hi
  obtain ⟨hiU, hcard⟩ := blocked_shape z hr S U i hi he
  have hsub : S.erase i ⊆ U := by
    intro j hj
    obtain ⟨hji, hjS⟩ := mem_erase.mp hj
    by_contra hjU
    let V := T j hjS
    have hV : (∑ t ∈ S, z t) + z j = ∑ t ∈ V, z t := hT j hjS
    have hVU : V.card ≤ U.card := by simpa [hi, hjS, V, U] using hmax j hjS
    let k := fun t => ind V t + ind {i} t
    have hk : (∑ t, k t) ≤ (insert j U).card := by
      simp only [k, sum_add_distrib, sum_ind, card_singleton, card_insert_of_notMem hjU]
      omega
    have hs : (∑ t, k t • z t) = ∑ t ∈ insert j U, z t := by
      simp only [k, add_smul, sum_add_distrib, sum_ind_smul, sum_singleton, sum_insert hjU]
      rw [← he, ← hV]
      abel
    have hh := hr (insert j U) k hk hs i
    simp [k, ind, hiU, Ne.symm hji] at hh
  let R := U \ S.erase i
  have hRcard : R.card ≤ 1 := by
    have hh := card_sdiff_add_card_eq_card hsub
    rw [card_erase_of_mem hi] at hh
    dsimp only [R]
    omega
  have hRout : ∀ b ∈ R, b ∉ S := by
    intro b hb hbS
    obtain ⟨hbU, hbnot⟩ := mem_sdiff.mp hb
    apply hbnot
    exact mem_erase.mpr ⟨fun h => hiU (h ▸ hbU), hbS⟩
  have hdouble : 2 • z i = ∑ b ∈ R, z b := by
    have hu : (∑ b ∈ R, z b) + (∑ b ∈ S.erase i, z b) = ∑ b ∈ U, z b :=
      sum_sdiff hsub
    have hs := sum_erase_add S z hi
    apply add_left_cancel (a := ∑ b ∈ S.erase i, z b)
    calc
      _ = (∑ j ∈ S, z j) + z i := by rw [← hs, two_nsmul]; abel
      _ = (∑ b ∈ S.erase i, z b) + ∑ b ∈ R, z b := by rw [he, ← hu]; abel
  refine ⟨i, hi, ?_⟩
  obtain hR | ⟨b, hb⟩ := R.eq_empty_or_nonempty
  · left; simpa [hR] using hdouble
  · right
    have heq : R = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by simpa using hRcard)).symm
    exact ⟨b, hRout b hb, by simpa [heq] using hdouble⟩

theorem all_top_subset_escape
    (htop : ∀ i, 2 • z i ≠ 0 ∧ ∀ b, 2 • z i ≠ z b)
    (S : Finset ι) (hS : S.Nonempty) :
    ∃ i ∈ S, ∀ T : Finset ι, (∑ j ∈ S, z j) + z i ≠ ∑ j ∈ T, z j := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i, hi, he⟩ := blocked_subset_has_outgoing_double z hr S hS hn
  rcases he with hz | ⟨b, hb, he⟩
  · exact (htop i).1 hz
  · exact (htop i).2 b he

end MinimumCubeEscape


/-! Repeated support relations in a cyclic cube share one involution.
This rules out the abstract 14/16 family in `PatternFreeObstruction`.
It does not assert a universal bound on blocking density. -/
set_option autoImplicit false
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

theorem double_fiber_card_le_two {ι : Type*} (z : ι → G)
    (hinj : Function.Injective (fun S : Finset ι => ∑ i ∈ S, z i))
    (F : Finset (Finset ι)) (w : G) (hF : ∀ S ∈ F, 2 • (∑ i ∈ S, z i) = w) :
    F.card ≤ 2 := by
  classical
  obtain hF0 | ⟨A, hA⟩ := F.eq_empty_or_nonempty
  · simp [hF0]
  let f := fun S : Finset ι => (∑ i ∈ S, z i) - ∑ i ∈ A, z i
  have hf : Function.Injective f := by
    intro S T he
    exact hinj (sub_left_inj.mp he)
  have hsub : F.image f ⊆ univ.filter (fun x : G => 2 • x = 0) := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [mem_filter, mem_univ, true_and, f, nsmul_sub, hF S hS, hF A hA,
      sub_self]
  have hc := card_le_card hsub
  rw [card_image_of_injective F hf] at hc
  exact hc.trans (IsAddCyclic.card_nsmul_eq_zero_le (by omega))

/-- Four relations from the 14/16 family already force a subset collision. -/
theorem four_relations_force_collision (c a b d e : G)
    (h1 : 2 • c + d - a - e = 0)
    (h2 : 2 • c + e - a - d = 0)
    (h3 : 2 • c + a + e - b = 0)
    (h4 : 2 • c + a + b + e = 0) :
    b = 0 ∨ d = e ∨ d = e + b := by
  by_cases hb : b = 0
  · exact Or.inl hb
  by_cases hde : d = e
  · exact Or.inr (Or.inl hde)
  right; right
  have hdb : d - e = b := by
    apply unique_nonzero_involution _ _ (sub_ne_zero.mpr hde) hb
    · have hh : 2 • (d - e) =
          (2 • c + d - a - e) - (2 • c + e - a - d) := by abel
      rw [hh, h1, h2, sub_self]
    · have hh : 2 • b =
          (2 • c + a + b + e) - (2 • c + a + e - b) := by abel
      rw [hh, h4, h3, sub_self]
  exact sub_eq_iff_eq_add.mp hdb |>.trans (add_comm b e)

theorem no_four_relations_in_cube (z : Fin 4 → G)
    (hinj : Function.Injective (fun S : Finset (Fin 4) => ∑ i ∈ S, z i)) (c : G) :
    ¬(2 • c + z 2 - z 0 - z 3 = 0 ∧
      2 • c + z 3 - z 0 - z 2 = 0 ∧
      2 • c + z 0 + z 3 - z 1 = 0 ∧
      2 • c + z 0 + z 1 + z 3 = 0) := by
  intro ⟨h1, h2, h3, h4⟩
  rcases four_relations_force_collision c (z 0) (z 1) (z 2) (z 3) h1 h2 h3 h4 with hb | hde | hdb
  · have hh : ({1} : Finset (Fin 4)) = ∅ := hinj (by simpa using hb)
    simp at hh
  · have hh : ({2} : Finset (Fin 4)) = {3} := hinj (by simpa using hde)
    exact (by decide : ({2} : Finset (Fin 4)) ≠ {3}) hh
  · have hh : ({2} : Finset (Fin 4)) = {3, 1} := hinj (by simpa using hdb)
    exact (by decide : ({2} : Finset (Fin 4)) ≠ {3, 1}) hh

end CyclicInvolution


/-! Doubling loses at most one atom of a proper cube in a cyclic group.
If a cube atom doubles to zero, doubling is injective on all cube atoms.
These are cardinal restrictions, not an aggregate boundary estimate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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

/-- Sources whose doubles hit zero or a prescribed set of cube atoms. -/
theorem bad_sources_card [Fintype ι] (T : Finset ι) :
    (univ.filter (fun a => 2 • z a = 0 ∨ ∃ b ∈ T, 2 • z a = z b)).card ≤ T.card + 1 := by
  classical
  let B := univ.filter (fun a => 2 • z a = 0 ∨ ∃ b ∈ T, 2 • z a = z b)
  change B.card ≤ T.card + 1
  by_cases hz : ∃ a, 2 • z a = 0
  · obtain ⟨a, ha⟩ := hz
    have hi := double_injective_of_zero z hc a ha
    have hsub : B.image (fun i => 2 • z i) ⊆ insert 0 (T.image z) := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      rcases (mem_filter.mp hb).2 with hzero | ⟨c, hcT, he⟩
      · simp [hzero]
      · exact mem_insert_of_mem (mem_image.mpr ⟨c, hcT, he.symm⟩)
    have hle := card_le_card hsub
    rw [card_image_of_injective B hi] at hle
    exact hle.trans ((card_insert_le _ _).trans (by
      have := card_image_le (s := T) (f := z)
      omega))
  · have hsub : B.image (fun i => 2 • z i) ⊆ T.image z := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      rcases (mem_filter.mp hb).2 with hzero | ⟨c, hcT, he⟩
      · exact False.elim (hz ⟨b, hzero⟩)
      · exact mem_image.mpr ⟨c, hcT, he.symm⟩
    have hle := card_le_card hsub
    have him := card_image_le (s := T) (f := z)
    have hB := double_image_card z hc B
    omega

/-- A bounded number of doubled targets gives many escaping atom directions. -/
theorem many_top_sources [Fintype ι] (m : ℕ)
    (ht : (univ.filter (fun b : ι => ∃ a : ι, 2 • z a = z b)).card < m) :
    Fintype.card ι ≤
      (univ.filter (fun a : ι => 2 • z a ≠ 0 ∧ ∀ b : ι, 2 • z a ≠ z b)).card + m := by
  classical
  let T := univ.filter (fun b : ι => ∃ a : ι, 2 • z a = z b)
  let P := fun a : ι => 2 • z a = 0 ∨ ∃ b : ι, 2 • z a = z b
  have hsub : univ.filter P ⊆
      univ.filter (fun a => 2 • z a = 0 ∨ ∃ b ∈ T, 2 • z a = z b) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rcases ha with hzero | ⟨b, he⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨b, by simp only [T, mem_filter, mem_univ, true_and]; exact ⟨a, he⟩, he⟩
  have hbad := (card_le_card hsub).trans (bad_sources_card z hc T)
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι)) P
  have hT : T.card < m := ht
  simp only [P, not_or, not_exists, card_univ] at hpart
  change (univ.filter P).card +
    (univ.filter (fun a : ι => 2 • z a ≠ 0 ∧ ∀ b : ι, 2 • z a ≠ z b)).card =
      Fintype.card ι at hpart
  omega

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


/-! Parity obstructions to having only even cubic values outside a
minimum-rigid subset-sum cube. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset DoublingEscape MinimumCubeReflection
open scoped Classical
namespace MinimumCubeCubicParity
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
variable (K : ℕ) (z : Fin K → G)
theorem parity_double (χ : G →+ ZMod 2) (x : G) : χ (2 • x) = 0 := by
  rw [map_nsmul, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

theorem parity_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)

theorem triple_low (a b : Fin K) : 2 • z b + z a ∈ lowValues K z 3 := by
  classical
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  refine ⟨fun i => 2 * ind {b} i + ind {a} i, ?_, ?_⟩
  · simp [sum_add_distrib, ← mul_sum, sum_ind]
  · simp [add_smul, sum_add_distrib, mul_smul, ← smul_sum, sum_ind_smul]

theorem odd_low_mem_cube (χ : G →+ ZMod 2)
    (hodd : ∀ x ∈ outside K z 3, χ x = 0)
    (x : G) (hx : x ∈ lowValues K z 3) (hp : χ x = 1) : x ∈ cube K z := by
  classical
  by_contra hn
  have he := hodd x (mem_sdiff.mpr ⟨hx, hn⟩)
  rw [hp] at he
  exact one_ne_zero he

theorem odd_triple_mem_cube (χ : G →+ ZMod 2)
    (hodd : ∀ x ∈ outside K z 3, χ x = 0) (a b : Fin K)
    (ha : χ (z a) = 1) : 2 • z b + z a ∈ cube K z := by
  apply odd_low_mem_cube K z χ hodd _ (triple_low K z a b)
  simp only [map_add, parity_double, zero_add, ha]

include hmin

theorem odd_top_unique (χ : G →+ ZMod 2)
    (hodd : ∀ x ∈ outside K z 3, χ x = 0)
    (a b : Fin K) (ha : χ (z a) = 1) (hb : χ (z b) = 1)
    (hat : 2 • z a ≠ 0 ∧ ∀ c, 2 • z a ≠ z c)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) : a = b := by
  classical
  by_contra hab
  have hr := MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin)
  have hblock : ∀ i ∈ ({a,b} : Finset (Fin K)),
      ∃ T : Finset (Fin K), (∑ j ∈ ({a,b} : Finset (Fin K)), z j) + z i =
        ∑ j ∈ T, z j := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi
    · rw [hi]
      obtain ⟨T, _, hT⟩ := mem_image.mp (odd_triple_mem_cube K z χ hodd b a hb)
      refine ⟨T, ?_⟩
      rw [sum_pair hab, hT, two_nsmul]
      abel
    · rw [hi]
      obtain ⟨T, _, hT⟩ := mem_image.mp (odd_triple_mem_cube K z χ hodd a b ha)
      refine ⟨T, ?_⟩
      rw [sum_pair hab, hT, two_nsmul]
      abel
  obtain ⟨i, hi, hz | ⟨c, _, he⟩⟩ :=
    MinimumCubeEscape.blocked_subset_has_outgoing_double z hr {a,b} (by simp) hblock
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hat.1 hz
    · exact hbt.1 hz
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hat.2 c he
    · exact hbt.2 c he

/-- If the other repeated-pair sum has a short representation containing
the top atom, a blocked translate of its double must itself be an atom. -/
theorem short_pair_target (a b : Fin K) (hab : a ≠ b)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c)
    (U T : Finset (Fin K)) (hUb : b ∈ U) (hUc : U.card ≤ 2)
    (hU : 2 • z a + z b = ∑ i ∈ U, z i)
    (hT : 2 • z b + z a = ∑ i ∈ T, z i) : T.card ≤ 1 := by
  classical
  have hr := MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin)
  have hp : (∑ i ∈ ({a,b} : Finset (Fin K)), z i) + z b = ∑ i ∈ T, z i := by
    rw [sum_pair hab, ← hT, two_nsmul]
    abel
  obtain ⟨hbT,hTc⟩ := MinimumCubeEscape.blocked_shape z hr {a,b} T b (by simp) hp
  have hTtwo : T.card ≤ 2 := by simpa [hab] using hTc
  by_contra hcard
  have hTcard : T.card = 2 := by omega
  have haT : a ∈ T := by
    by_contra haT
    let k := fun i => ind U i + ind {b} i
    have hw : (∑ i, k i) ≤ (insert a T).card := by
      simp only [k, sum_add_distrib, sum_ind, card_singleton, card_insert_of_notMem haT]
      omega
    have he : (∑ i, k i • z i) = ∑ i ∈ insert a T, z i := by
      simp only [k, add_smul, sum_add_distrib, sum_ind_smul, sum_singleton, sum_insert haT]
      rw [← hU, ← hT, two_nsmul, two_nsmul]
      abel
    have hh := hr (insert a T) k hw he b
    simp [k, ind, hUb, hbT, Ne.symm hab] at hh
  have he : 2 • z b = ∑ i ∈ T.erase a, z i := by
    apply add_right_cancel (b := z a)
    rw [hT, sum_erase_add T z haT]
  exact MinimumCubeDoubleCount.top_outside K z hmin b hbt.1 hbt.2 (T.erase a) he

theorem top_translate_is_atom (χ : G →+ ZMod 2)
    (hodd : ∀ x ∈ outside K z 3, χ x = 0)
    (a b : Fin K) (hab : a ≠ b) (ha : χ (z a) = 1)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c)
    (ha2 : 2 • z a = 0 ∨ ∃ c, c ≠ b ∧ 2 • z a = z c) :
    ∃ d, d ≠ b ∧ χ (z d) = 1 ∧ 2 • z b + z a = z d := by
  classical
  obtain ⟨T, _, hT⟩ := mem_image.mp (odd_triple_mem_cube K z χ hodd a b ha)
  have hTc : T.card ≤ 1 := by
    rcases ha2 with hz | ⟨c, hcb, hc⟩
    · apply short_pair_target K z hmin a b hab hbt {b} T (by simp) (by simp)
      · simp [hz]
      · exact hT.symm
    · apply short_pair_target K z hmin a b hab hbt {b,c} T (by simp)
        (by simp [Ne.symm hcb])
      · simp [Ne.symm hcb, hc, add_comm]
      · exact hT.symm
  have hp : χ (∑ i ∈ T, z i) = 1 := by
    rw [hT]
    simp only [map_add, parity_double, zero_add, ha]
  obtain rfl | ⟨d,hd⟩ := T.eq_empty_or_nonempty
  · simp at hp
  have hTs : T = {d} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hd)
    (by simpa using hTc)).symm
  have he : 2 • z b + z a = z d := by simpa [hTs] using hT.symm
  refine ⟨d, ?_, by simpa [hTs] using hp, he⟩
  intro hdb
  have he0 : z a + z b = 0 := by
    rw [hdb, two_nsmul] at he
    apply add_left_cancel (a := z b)
    simpa [add_assoc, add_comm, add_left_comm] using he
  have hcube := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hs : ({a,b} : Finset (Fin K)) = ∅ := hcube (by simpa [hab] using he0)
  simp at hs

omit hmin in
theorem order_le_card_of_translate_closed (e : G) (A : Finset G) (hA : A.Nonempty)
    (hclosed : ∀ x ∈ A, e+x ∈ A) : addOrderOf e ≤ A.card := by
  classical
  obtain ⟨x,hx⟩ := hA
  have hm (n : ℕ) : n • e + x ∈ A := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [succ_nsmul, add_assoc, add_comm, add_left_comm] using hclosed _ ih
  apply le_card_of_inj_on_range (fun n => n • e + x) (fun n _ => hm n)
  intro i hi j hj he
  exact nsmul_injOn_Iio_addOrderOf hi hj (add_right_cancel he)

theorem odd_top_order_bound (χ : G →+ ZMod 2)
    (hodd : ∀ x ∈ outside K z 3, χ x = 0) (b : Fin K)
    (hb : χ (z b) = 1)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m) :
    addOrderOf (2 • z b) ≤ m := by
  classical
  let I := univ.filter (fun a : Fin K => a ≠ b ∧ χ (z a) = 1)
  let A := I.image z
  have ha2 (a : Fin K) (ha : a ∈ I) :
      2 • z a = 0 ∨ ∃ c, c ≠ b ∧ 2 • z a = z c := by
    obtain ⟨hab,hap⟩ := (mem_filter.mp ha).2
    by_cases hz : 2 • z a = 0
    · exact Or.inl hz
    · right
      have hn : ¬ ∀ c, 2 • z a ≠ z c := by
        intro hn
        exact hab (odd_top_unique K z hmin χ hodd a b hap hb ⟨hz,hn⟩ hbt)
      push Not at hn
      obtain ⟨c,hc⟩ := hn
      refine ⟨c, ?_, hc⟩
      intro hcb
      have hp := congrArg χ hc
      rw [hcb] at hp
      simp only [parity_double, hb] at hp
      exact zero_ne_one hp
  have hclosed : ∀ x ∈ A, 2 • z b + x ∈ A := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hab,hap⟩ := (mem_filter.mp ha).2
    obtain ⟨d,hdb,hdp,he⟩ := top_translate_is_atom K z hmin χ hodd a b hab hap hbt (ha2 a ha)
    exact mem_image.mpr ⟨d, by simp [I,hdb,hdp], he.symm⟩
  have hA : A.Nonempty := by
    obtain ⟨T, _, hT⟩ := mem_image.mp (odd_triple_mem_cube K z χ hodd b b hb)
    have hbT : b ∉ T := by
      intro hbin
      have he : 2 • z b = ∑ i ∈ T.erase b, z i := by
        apply add_right_cancel (b := z b)
        rw [← hT, sum_erase_add T z hbin]
      exact MinimumCubeDoubleCount.top_outside K z hmin b hbt.1 hbt.2 _ he
    have hsome : ∃ a ∈ T, χ (z a) ≠ 0 := by
      by_contra hn
      push Not at hn
      have hp : χ (∑ i ∈ T, z i) = 0 := by rw [map_sum]; exact sum_eq_zero hn
      rw [hT] at hp
      simp only [map_add, parity_double, zero_add, hb] at hp
      exact one_ne_zero hp
    obtain ⟨a,ha,hap⟩ := hsome
    have hp : χ (z a) = 1 := (parity_cases _).resolve_left hap
    exact ⟨z a, mem_image.mpr ⟨a, by simp [I,hp]; exact fun he => hbT (he ▸ ha), rfl⟩⟩
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  let T := univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)
  have hsub : I ⊆ univ.filter (fun a => 2 • z a = 0 ∨ ∃ c ∈ T, 2 • z a = z c) := by
    intro a ha
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases ha2 a ha with hz | ⟨c,_,hc⟩
    · exact Or.inl hz
    · exact Or.inr ⟨c, by simp [T]; exact ⟨a,hc⟩, hc⟩
  have hbad : (univ.filter (fun a : Fin K =>
      2 • z a = 0 ∨ ∃ c ∈ T, 2 • z a = z c)).card ≤ T.card + 1 := by
    convert CyclicCubeDoubling.bad_sources_card z hc T using 1
    congr 1
    ext a
    simp only [mem_filter]
  have hcard : I.card ≤ T.card + 1 := (card_le_card hsub).trans hbad
  have hT : T.card < m := ht
  have hAI : A.card ≤ I.card := card_image_le
  have ho := order_le_card_of_translate_closed (2 • z b) A hA hclosed
  omega

omit hmin in
/-- An involution among the cube atoms makes the cube translation invariant. -/
theorem cube_add_involution_mem (a : Fin K) (ha : 2 • z a = 0)
    (x : G) (hx : x ∈ cube K z) : x + z a ∈ cube K z := by
  classical
  obtain ⟨S,_,rfl⟩ := mem_image.mp hx
  by_cases haS : a ∈ S
  · refine mem_image.mpr ⟨S.erase a, mem_univ _, ?_⟩
    have he := sum_erase_add S z haS
    calc
      (∑ i ∈ S.erase a, z i) = (∑ i ∈ S.erase a, z i) + 2 • z a := by rw [ha, add_zero]
      _ = (∑ i ∈ S, z i) + z a := by rw [two_nsmul, ← he]; abel
  · exact mem_image.mpr ⟨insert a S, mem_univ _, by simp [haS, add_comm]⟩

theorem odd_involution_cubic_escape (χ : G →+ ZMod 2)
    (a b : Fin K) (ha : 2 • z a = 0) (hap : χ (z a) = 1)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) :
    2 • z b + z a ∈ outside K z 3 ∧ χ (2 • z b + z a) = 1 := by
  classical
  refine ⟨mem_sdiff.mpr ⟨triple_low K z a b, ?_⟩, ?_⟩
  · intro hx
    have hh := cube_add_involution_mem K z a ha _ hx
    have he : 2 • z b + z a + z a = 2 • z b := by rw [add_assoc, ← two_nsmul, ha, add_zero]
    rw [he] at hh
    obtain ⟨S,_,hS⟩ := mem_image.mp hh
    exact MinimumCubeDoubleCount.top_outside K z hmin b hbt.1 hbt.2 S hS.symm
  · simp only [map_add, parity_double, zero_add, hap]

theorem unique_odd_cubic_escape (χ : G →+ ZMod 2)
    (a b : Fin K) (ha : χ (z a) = 1)
    (hu : ∀ c, χ (z c) = 1 → c = a)
    (hbt : 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) :
    2 • z b + z a ∈ outside K z 3 ∧ χ (2 • z b + z a) = 1 := by
  classical
  have hp : χ (2 • z b + z a) = 1 := by simp only [map_add, parity_double, zero_add, ha]
  refine ⟨mem_sdiff.mpr ⟨triple_low K z a b, ?_⟩, hp⟩
  intro hx
  obtain ⟨T,_,hT⟩ := mem_image.mp hx
  have haT : a ∈ T := by
    by_contra haT
    have hz (c : Fin K) (hc : c ∈ T) : χ (z c) = 0 := by
      have hne : χ (z c) ≠ 1 := fun he => haT (hu c he ▸ hc)
      exact (parity_cases _).resolve_right hne
    have hh : χ (∑ i ∈ T, z i) = 0 := by rw [map_sum]; exact sum_eq_zero hz
    rw [hT, hp] at hh
    exact one_ne_zero hh
  have he : 2 • z b = ∑ i ∈ T.erase a, z i := by
    apply add_right_cancel (b := z a)
    rw [← hT, sum_erase_add T z haT]
  exact MinimumCubeDoubleCount.top_outside K z hmin b hbt.1 hbt.2 _ he

theorem cubic_parity_count (hK : 6 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hx : ∃ x ∈ outside K z 3, χ x = 1) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by
  classical
  let P := univ.filter (fun a : Fin K => 2 • z a ≠ 0 ∧ ∀ b, 2 • z a ≠ z b)
  let D := P.image (fun a => 2 • z a)
  obtain ⟨x,hx,hxp⟩ := hx
  have hsub : D ⊆ outside K z 3 := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha0,ha1⟩ := (mem_filter.mp ha).2
    apply mem_sdiff.mpr
    refine ⟨?_, ?_⟩
    · apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      refine ⟨fun i => 2 * ind {a} i, ?_, ?_⟩
      · simp [← mul_sum, sum_ind]
      · simp [mul_smul, ← smul_sum, sum_ind_smul]
    · intro hc
      obtain ⟨S,_,hS⟩ := mem_image.mp hc
      exact MinimumCubeDoubleCount.top_outside K z hmin a ha0 ha1 S hS.symm
  have hxD : x ∉ D := by
    intro hh
    obtain ⟨a,_,ha⟩ := mem_image.mp hh
    have hp := parity_double χ (z a)
    rw [ha,hxp] at hp
    exact one_ne_zero hp
  have hE := card_le_card (insert_subset hx hsub)
  rw [card_insert_of_notMem hxD] at hE
  have hD : K ≤ D.card + m := MinimumCubeDoubleCount.top_image_count K z hmin m ht
  have href := MinimumCubeReflection.cube_plus_two_outside K z hmin 3 3 (by omega)
  omega

/-- Three independent parity criteria each supply one additional cubic
outside value and its disjoint reflection. -/
theorem cubic_parity_improvement (hK : 6 ≤ K) (m : ℕ) (hm : m < K)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2)
    (hparity :
      (∃ a, χ (z a) = 1 ∧ 2 • z a = 0) ∨
      (∃ a, χ (z a) = 1 ∧ ∀ c, χ (z c) = 1 → c = a) ∨
      (∃ b, χ (z b) = 1 ∧ (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) ∧
        m < addOrderOf (2 • z b))) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by
  classical
  apply cubic_parity_count K z hmin hK m ht χ
  have htop : ∃ b : Fin K, 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c := by
    have hcount := MinimumCubeDoubleCount.top_image_count K z hmin m ht
    by_contra hn
    have he : univ.filter (fun b : Fin K => 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hn ⟨b,(mem_filter.mp hb).2⟩
    rw [he, image_empty, card_empty] at hcount
    omega
  rcases hparity with ⟨a,ha,ha0⟩ | ⟨a,ha,hu⟩ | ⟨b,hb,hbt,hbo⟩
  · obtain ⟨b,hbt⟩ := htop
    exact ⟨_, odd_involution_cubic_escape K z hmin χ a b ha0 ha hbt⟩
  · obtain ⟨b,hbt⟩ := htop
    exact ⟨_, unique_odd_cubic_escape K z hmin χ a b ha hu hbt⟩
  · by_contra hn
    have hodd : ∀ x ∈ outside K z 3, χ x = 0 := by
      intro x hx
      exact (parity_cases _).resolve_right (fun hp => hn ⟨x,hx,hp⟩)
    have ho := odd_top_order_bound K z hmin χ hodd b hb hbt m ht
    omega

end MinimumCubeCubicParity

namespace MinimumCubeParityFiber
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
variable (K : ℕ) (z : Fin K → G)
variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
include hmin

theorem translate_ne_predecessor (χ : G →+ ZMod 2)
    (a b c : Fin K) (ha : χ (z a) = 1) (hb : χ (z b) ≠ 1)
    (hc : χ (z c) = 1) (hac : a ≠ c) (hab : 2 • z a = z b) :
    2 • z b + z c ≠ z a := by
  classical
  intro he
  have habn : a ≠ b := fun hh => hb (hh ▸ ha)
  have hbcn : b ≠ c := fun hh => hb (hh ▸ hc)
  have hz : z a + z b + z c = 0 := by
    apply add_left_cancel (a := z a)
    calc
      z a + (z a + z b + z c) = 2 • z b + z c := by rw [← hab, two_nsmul]; abel
      _ = z a + 0 := by simpa using he
  have hi := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hs : ({a,b,c} : Finset (Fin K)) = ∅ := hi (by
    simpa [habn,hac,hbcn,add_assoc] using hz)
  simp at hs

end MinimumCubeParityFiber

/-! A nontrivial parity and large orders of top doubles force a cubic
escape. No injectivity of doubling on the odd atom indices is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset DoublingEscape MinimumCubeReflection MinimumCubeCubicParity MinimumCubeParityFiber
open scoped Classical
namespace MinimumCubeParityUnrestricted
variable {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
variable (K : ℕ) (z : Fin K → G)
variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
include hmin

theorem odd_cubic_escape (m : ℕ) (hm : m < K)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hlarge : ∀ b, (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) →
      m < addOrderOf (2 • z b)) :
    ∃ x ∈ outside K z 3, χ x = 1 := by
  classical
  by_contra hn
  have hodd : ∀ x ∈ outside K z 3, χ x = 0 := by
    intro x hx
    exact (parity_cases _).resolve_right (fun he => hn ⟨x,hx,he⟩)
  have hnotop (a : Fin K) (ha : χ (z a) = 1) :
      ¬ (2 • z a ≠ 0 ∧ ∀ c, 2 • z a ≠ z c) := by
    intro hat
    have ho := odd_top_order_bound K z hmin χ hodd a ha hat m ht
    exact (not_lt_of_ge ho) (hlarge a hat)
  have hdouble (a : Fin K) (ha : χ (z a) = 1) :
      2 • z a = 0 ∨ ∃ c, 2 • z a = z c := by
    by_cases hz : 2 • z a = 0
    · exact Or.inl hz
    · right
      by_contra hh
      push Not at hh
      exact hnotop a ha ⟨hz,hh⟩
  let I := univ.filter (fun a : Fin K => χ (z a) = 1)
  let T := univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)
  have hT : T.card < m := ht
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hsub : I ⊆ univ.filter (fun a => 2 • z a = 0 ∨ ∃ c ∈ T, 2 • z a = z c) := by
    intro a ha
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hdouble a (mem_filter.mp ha).2 with hz | ⟨c,he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨c, by simp [T]; exact ⟨a,he⟩, he⟩
  have hbad : (univ.filter (fun a : Fin K =>
      2 • z a = 0 ∨ ∃ c ∈ T, 2 • z a = z c)).card ≤ T.card + 1 := by
    convert CyclicCubeDoubling.bad_sources_card z hc T using 1
    congr 1
    ext a
    simp only [mem_filter]
  have hIc : I.card ≤ m := by
    have hh := (card_le_card hsub).trans hbad
    omega
  obtain ⟨b,hbt⟩ : ∃ b : Fin K, 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c := by
    have hcount := MinimumCubeDoubleCount.top_image_count K z hmin m ht
    by_contra hh
    have he : univ.filter (fun b : Fin K => 2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hh ⟨b,(mem_filter.mp hb).2⟩
    rw [he, image_empty, card_empty] at hcount
    omega
  have hbp : χ (z b) ≠ 1 := fun hh => hnotop b hh hbt
  have htarget (a : Fin K) (ha : χ (z a) = 1) (ha2 : 2 • z a ≠ z b) :
      ∃ d, χ (z d) = 1 ∧ 2 • z b + z a = z d := by
    have hab : a ≠ b := fun hh => hbp (hh ▸ ha)
    have hform : 2 • z a = 0 ∨ ∃ c, c ≠ b ∧ 2 • z a = z c := by
      rcases hdouble a ha with hz | ⟨c,hc⟩
      · exact Or.inl hz
      · exact Or.inr ⟨c,fun hh => ha2 (hh ▸ hc),hc⟩
    obtain ⟨d,_,hd,he⟩ := top_translate_is_atom K z hmin χ hodd a b hab ha hbt hform
    exact ⟨d,hd,he⟩
  let J := I.filter (fun c => 2 • z c ≠ z b)
  have hJ : J.Nonempty := by
    by_contra hJn
    have hpre (a : Fin K) (ha : χ (z a) = 1) : 2 • z a = z b := by
      by_contra he
      exact hJn ⟨a,by simp [J,I,ha,he]⟩
    obtain ⟨a,ha⟩ := hp
    have hab : a ≠ b := fun hh => hbp (hh ▸ ha)
    obtain ⟨T',_,hT'⟩ := mem_image.mp (odd_triple_mem_cube K z χ hodd a b ha)
    have haT : a ∉ T' := by
      intro hh
      have he : 2 • z b = ∑ i ∈ T'.erase a, z i := by
        apply add_right_cancel (b := z a)
        rw [← hT',sum_erase_add T' z hh]
      exact MinimumCubeDoubleCount.top_outside K z hmin b hbt.1 hbt.2 _ he
    have hsome : ∃ c ∈ T', χ (z c) = 1 := by
      by_contra hh
      push Not at hh
      have hz (c : Fin K) (hc : c ∈ T') : χ (z c) = 0 :=
        (parity_cases _).resolve_right (hh c hc)
      have he : χ (∑ i ∈ T', z i) = 0 := by rw [map_sum]; exact sum_eq_zero hz
      rw [hT'] at he
      simp only [map_add,parity_double,zero_add,ha] at he
      exact one_ne_zero he
    obtain ⟨c,hcT,hcp⟩ := hsome
    have hac : a ≠ c := fun hh => haT (hh.symm ▸ hcT)
    have hbc : b ≠ c := fun hh => hbp (hh ▸ hcp)
    have hcb : 2 • z c = z b := hpre c hcp
    have he : (∑ i ∈ T'.erase c, z i) = z a + z b + z c := by
      apply add_right_cancel (b := z c)
      calc
        (∑ i ∈ T'.erase c, z i) + z c = 2 • z b + z a :=
          (sum_erase_add T' z hcT).trans hT'
        _ = (z a + z b + z c) + z c := by rw [← hcb,two_nsmul]; abel
    have heq : T'.erase c = ({a,b,c} : Finset (Fin K)) := hc (by
      simpa [hab,hac,hbc,add_assoc] using he)
    have ham : a ∈ T'.erase c := by rw [heq]; simp
    exact haT (mem_of_mem_erase ham)
  have hclosed : ∀ c ∈ J, ∃ d ∈ J, 2 • z b + z c = z d := by
    intro c hcJ
    obtain ⟨hcI,hcb⟩ := mem_filter.mp hcJ
    have hcp : χ (z c) = 1 := (mem_filter.mp hcI).2
    obtain ⟨d,hd,he⟩ := htarget c hcp hcb
    have hdb : 2 • z d ≠ z b := by
      intro hh
      have hdc : d ≠ c := fun h => hcb (h ▸ hh)
      exact translate_ne_predecessor K z hmin χ d b c hd hbp hcp hdc hh he
    exact ⟨d,by simp [J,I,hd,hdb],he⟩
  let A := J.image z
  have hA : A.Nonempty := hJ.image _
  have hclosedA : ∀ x ∈ A, 2 • z b + x ∈ A := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,he⟩ := hclosed c hc
    exact mem_image.mpr ⟨d,hd,he.symm⟩
  have hJI : J ⊆ I := filter_subset _ _
  have hAI : A.card ≤ I.card := card_image_le.trans (card_le_card hJI)
  have ho := order_le_card_of_translate_closed (2 • z b) A hA hclosedA
  have hl := hlarge b hbt
  omega

theorem cubic_growth (hK : 6 ≤ K) (m : ℕ) (hm : m < K)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hlarge : ∀ b, (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) →
      m < addOrderOf (2 • z b)) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by
  exact cubic_parity_count K z hmin hK m ht χ
    (odd_cubic_escape K z hmin m hm ht χ hp hlarge)

end MinimumCubeParityUnrestricted


/-! Counting reflected outside values in an individual parity class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset DoublingEscape MinimumCubeReflection MinimumCubeCubicParity
open scoped Classical
namespace MinimumCubeParityCount
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem twice_even_card_le (χ : G →+ ZMod 2) (a : G) (ha : χ a = 1)
    (A : Finset G) (hA : ∀ x ∈ A, χ x = 0) : 2*A.card ≤ Fintype.card G := by
  classical
  have hi : Function.Injective (fun x : G => a+x) := fun _ _ h => add_left_cancel h
  have hd : Disjoint A (A.image (fun x => a+x)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyA,rfl⟩ := mem_image.mp hy
    have he := hA (a+y) hx
    simp [map_add,ha,hA y hyA] at he
  have hh := card_le_univ (A ∪ A.image (fun x => a+x))
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi] at hh
  omega

variable (K : ℕ) (z : Fin K → G)
variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
include hmin

theorem even_cube_half (χ : G →+ ZMod 2) (a : Fin K) (ha : χ (z a) = 1) :
    2^K ≤ 2*((cube K z).filter (fun x => χ x = 0)).card := by
  classical
  let A := (univ.erase a).powerset
  let f := fun S : Finset (Fin K) => if χ (∑ i ∈ S, z i) = 0 then S else insert a S
  have hnot (S : Finset (Fin K)) (hS : S ∈ A) : a ∉ S := by
    intro hh
    exact notMem_erase a _ ((mem_powerset.mp hS) hh)
  have herase (S : Finset (Fin K)) (hS : S ∈ A) : (f S).erase a = S := by
    dsimp [f]
    split <;> simp [hnot S hS]
  have hi : Set.InjOn f A := by
    intro S hS T hT he
    simpa [herase S hS,herase T hT] using congrArg (fun U => U.erase a) he
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  let B := (A.image f).image (fun S => ∑ i ∈ S, z i)
  have hB : B.card = 2^(K-1) := by
    simp [B,card_image_of_injective _ hc,card_image_of_injOn hi,A]
  have hsub : B ⊆ (cube K z).filter (fun x => χ x = 0) := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    refine mem_filter.mpr ⟨mem_image.mpr ⟨f T,mem_univ _,rfl⟩,?_⟩
    by_cases hh : χ (∑ i ∈ T, z i) = 0
    · simpa only [f,if_pos hh] using hh
    · have hp : χ (∑ i ∈ T, z i) = 1 := (parity_cases _).resolve_left hh
      simp only [f,if_neg hh,sum_insert (hnot T hT),map_add,ha,hp]
      decide
  have hh := card_le_card hsub
  rw [hB] at hh
  have hK : 1 ≤ K := by have := a.isLt; omega
  have he : 2^K = 2*2^(K-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK]
    rw [pow_succ]; omega
  omega

omit hmin in
theorem reflect_cube (x : G) (hx : x ∈ cube K z) :
    (∑ i,z i)-x ∈ cube K z := by
  classical
  obtain ⟨S,_,rfl⟩ := mem_image.mp hx
  apply mem_image.mpr
  refine ⟨Sᶜ,mem_univ _,?_⟩
  apply eq_sub_iff_add_eq.mpr
  simpa [add_comm] using sum_add_sum_compl S z

theorem parity_reflection_count (χ : G →+ ZMod 2) (a : Fin K)
    (ha : χ (z a) = 1) (r s : ℕ) (hrs : r+s ≤ K)
    (D E : Finset G) (hD : D ⊆ outside K z r) (hE : E ⊆ outside K z s)
    (hDp : ∀ x ∈ D, χ x = 0)
    (hEp : ∀ x ∈ E, χ x = χ (∑ i,z i)) :
    2^K + 2*(D.card+E.card) ≤ Fintype.card G := by
  classical
  let C := (cube K z).filter (fun x => χ x = 0)
  let f : G → G := fun x => (∑ i,z i)-x
  let R := E.image f
  have hhalf : 2^K ≤ 2*C.card := even_cube_half K z hmin χ a ha
  have hi : Function.Injective f := fun x y he => by simpa [f] using he
  have hCR : Disjoint C R := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    have hh := reflect_cube K z (f e) (mem_filter.mp hx).1
    have hee : (∑ i,z i)-f e = e := by simp [f]
    rw [hee] at hh
    exact (mem_sdiff.mp (hE he)).2 hh
  have hCD : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hd
    exact (mem_sdiff.mp (hD hd)).2 (mem_filter.mp hx).1
  have hDR : Disjoint D R :=
    (outside_reflected_disjoint K z hmin r s hrs).mono hD (image_subset_image hE)
  have hp : ∀ x ∈ (C ∪ D) ∪ R, χ x = 0 := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp hx).2
      · exact hDp x hx
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      simp [f,map_sub,hEp e he]
  have hh := twice_even_card_le χ (z a) ha ((C ∪ D) ∪ R) hp
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hCR,hDR⟩),
    card_union_of_disjoint hCD,card_image_of_injective _ hi] at hh
  omega


variable [IsAddCyclic G]

noncomputable def topDoubles : Finset G :=
  (univ.filter (fun a : Fin K => 2 • z a ≠ 0 ∧ ∀ b, 2 • z a ≠ z b)).image
    (fun a => 2 • z a)

theorem topDoubles_outside : topDoubles K z ⊆ outside K z 2 := by
  classical
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨hb0,hbt⟩ := (mem_filter.mp hb).2
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · refine ⟨fun i => 2*ind {b} i, ?_, ?_⟩
    · simp [← mul_sum,sum_ind]
    · simp [mul_smul,← smul_sum,sum_ind_smul]
  · intro hh
    obtain ⟨S,_,hS⟩ := mem_image.mp hh
    exact MinimumCubeDoubleCount.top_outside K z hmin b hb0 hbt S hS.symm

omit hmin in
theorem topDoubles_even (χ : G →+ ZMod 2) :
    ∀ x ∈ topDoubles K z, χ x = 0 := by
  classical
  intro x hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hx
  exact parity_double χ _

theorem even_total_growth (hK : 4 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hs : χ (∑ i,z i) = 0) :
    2^K + 4*(K-m) ≤ Fintype.card G := by
  obtain ⟨a,ha⟩ := hp
  have hh := parity_reflection_count K z hmin χ a ha 2 2 (by omega)
    (topDoubles K z) (topDoubles K z) (topDoubles_outside K z hmin)
    (topDoubles_outside K z hmin) (topDoubles_even K z χ)
    (by simpa only [hs] using topDoubles_even K z χ)
  have hd : K ≤ (topDoubles K z).card + m :=
    MinimumCubeDoubleCount.top_image_count K z hmin m ht
  omega

theorem translated_doubles_growth (hK : 5 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (a : Fin K) (ha : χ (z a) = 1)
    (hs : χ (∑ i,z i) = 1)
    (he : ∀ b, (2 • z b ≠ 0 ∧ ∀ c, 2 • z b ≠ z c) →
      2 • z b + z a ∈ outside K z 3) :
    2^K + 4*(K-m) ≤ Fintype.card G := by
  classical
  let E := (topDoubles K z).image (fun x => x + z a)
  have hE : E ⊆ outside K z 3 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact he b (mem_filter.mp hb).2
  have hEp : ∀ x ∈ E, χ x = χ (∑ i,z i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simp only [map_add,topDoubles_even K z χ y hy,zero_add,ha,hs]
  have hi : Function.Injective (fun x : G => x + z a) := fun _ _ h => add_right_cancel h
  have hEc : E.card = (topDoubles K z).card := card_image_of_injective _ hi
  have hh := parity_reflection_count K z hmin χ a ha 2 3 (by omega)
    (topDoubles K z) E (topDoubles_outside K z hmin) hE (topDoubles_even K z χ) hEp
  have hd : K ≤ (topDoubles K z).card + m :=
    MinimumCubeDoubleCount.top_image_count K z hmin m ht
  omega

theorem unique_odd_growth (hK : 5 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (a : Fin K) (ha : χ (z a) = 1)
    (hu : ∀ b, χ (z b) = 1 → b = a) :
    2^K + 4*(K-m) ≤ Fintype.card G := by
  have hs : χ (∑ i,z i) = 1 := by
    rw [map_sum]
    rw [sum_eq_single a]
    · exact ha
    · intro b _ hba
      exact (parity_cases _).resolve_right (fun hb => hba (hu b hb))
    · simp
  exact translated_doubles_growth K z hmin hK m ht χ a ha hs
    (fun b hb => (unique_odd_cubic_escape K z hmin χ a b ha hu hb).1)

theorem odd_involution_growth (hK : 5 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (a : Fin K) (ha : χ (z a) = 1)
    (ha0 : 2 • z a = 0) :
    2^K + 4*(K-m) ≤ Fintype.card G := by
  rcases parity_cases (χ (∑ i,z i)) with hs | hs
  · exact even_total_growth K z hmin (by omega) m ht χ ⟨a,ha⟩ hs
  · exact translated_doubles_growth K z hmin hK m ht χ a ha hs
      (fun b hb => (odd_involution_cubic_escape K z hmin χ a b ha0 ha hb).1)


theorem parity_growth (hK : 5 ≤ K) (m : ℕ)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hcase : χ (∑ i,z i) = 0 ∨
      (∃ a, χ (z a) = 1 ∧ ∀ b, χ (z b) = 1 → b = a) ∨
      (∃ a, χ (z a) = 1 ∧ 2 • z a = 0)) :
    2^K + 4*(K-m) ≤ Fintype.card G := by
  rcases hcase with hs | ⟨a,ha,hu⟩ | ⟨a,ha,ha0⟩
  · exact even_total_growth K z hmin (by omega) m ht χ hp hs
  · exact unique_odd_growth K z hmin hK m ht χ a ha hu
  · exact odd_involution_growth K z hmin hK m ht χ a ha ha0

end MinimumCubeParityCount
namespace MinimumCubeSmallParity

theorem cube_card {G : Type*} [AddCommGroup G] [Fintype G]
    (K : ℕ) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1) :
    (cube K z).card = 2^K := by
  classical
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  simp [cube, card_image_of_injective _ hc]

theorem cube_mem_iff {G : Type*} [AddCommGroup G] [Fintype G]
    (K : ℕ) (z : Fin K → G) (x : G) :
    x ∈ cube K z ↔ ∃ S : Finset (Fin K), (∑ i ∈ S, z i) = x := by
  classical
  simp [cube]

theorem count_of_double_injective {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 4 ≤ K) (hm : m ≤ K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
      (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i = 1)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (hd : Function.Injective (fun x : G => 2 • x)) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by
  classical
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hzi := CyclicCubeDoubling.atom_injective z hc
  let T := univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)
  let B := univ.image (fun a : Fin K => 2 • z a)
  have hT : T.card < m := ht
  have hi : Function.Injective (fun a : Fin K => 2 • z a) := fun a b he => hzi (hd he)
  have hB : B.card = K := by simp [B, card_image_of_injective _ hi]
  have hsub : B ⊆ outside K z 2 ∪ T.image z := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    by_cases hh : ∃ c, 2 • z a = z c
    · obtain ⟨c,he⟩ := hh
      exact mem_union_right _ (mem_image.mpr ⟨c, by simp [T]; exact ⟨a,he⟩,he.symm⟩)
    · push Not at hh
      apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨?_, ?_⟩
      · apply mem_filter.mpr ⟨mem_univ _, ?_⟩
        refine ⟨fun i => 2 * ind {a} i, ?_, ?_⟩
        · simp [← mul_sum, sum_ind]
        · simp [mul_smul, ← smul_sum, sum_ind_smul]
      · intro he
        obtain ⟨S,_,hS⟩ := mem_image.mp he
        have ha0 : 2 • z a ≠ 0 := by
          intro he
          exact CyclicCubeDoubling.atom_ne_zero z hc a (hd (by simpa using he))
        exact MinimumCubeDoubleCount.top_outside K z hmin a ha0 hh S hS.symm
  have hcover := card_le_card hsub
  have hU := card_union_le (outside K z 2) (T.image z)
  have hI : (T.image z).card ≤ T.card := card_image_le
  have href := cube_plus_two_outside K z hmin 2 2 (by omega)
  omega

end MinimumCubeSmallParity

/-! Parity exclusions for the small two-cycle quotient. The final moduli
40 and 41 are not excluded by the bound in this file. -/
set_option autoImplicit false
open Finset DoublingEscape MinimumCubeReflection MinimumCubeCubicParity MinimumCubeParityCount
open scoped Classical
namespace MinimumCubeFiveParity

theorem odd_cubic_count {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (K m : ℕ) (hK : 5 ≤ K) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i,k i) ≤ K →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (univ.filter (fun c : Fin K => ∃ a, 2 • z a = z c)).card < m)
    (χ : G →+ ZMod 2) (hp : ∃ a, χ (z a) = 1)
    (hs : χ (∑ i,z i) = 1) (hx : ∃ x ∈ outside K z 3, χ x = 1) :
    2^K + 2*(K-m+1) ≤ Fintype.card G := by
  classical
  obtain ⟨a,ha⟩ := hp
  obtain ⟨x,hx,hxp⟩ := hx
  have hE : {x} ⊆ outside K z 3 := singleton_subset_iff.mpr hx
  have hEp : ∀ y ∈ ({x} : Finset G), χ y = χ (∑ i,z i) := by
    intro y hy
    have hyx := mem_singleton.mp hy
    simpa only [hyx,hs] using hxp
  have hh := parity_reflection_count K z hmin χ a ha 2 3 (by omega)
    (topDoubles K z) {x} (topDoubles_outside K z hmin) hE (topDoubles_even K z χ) hEp
  have hd : K ≤ (topDoubles K z).card + m :=
    MinimumCubeDoubleCount.top_image_count K z hmin m ht
  simp only [card_singleton] at hh
  omega

theorem nontrivial_of_large_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (K : ℕ) (z : Fin K → G)
    (hmin : ∀ k : Fin K → ℕ, (∑ i,k i) ≤ K →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (χ : G →+ ZMod 2) (hker : (univ.filter (fun x : G => χ x = 0)).card < 2^K) :
    ∃ a, χ (z a) = 1 := by
  classical
  by_contra hn
  have hz (a : Fin K) : χ (z a) = 0 :=
    (parity_cases _).resolve_right (fun ha => hn ⟨a,ha⟩)
  have hsub : cube K z ⊆ univ.filter (fun x => χ x = 0) := by
    intro x hx
    obtain ⟨S,rfl⟩ := (MinimumCubeSmallParity.cube_mem_iff K z x).mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_sum]
    exact sum_eq_zero (fun i _ => hz i)
  have hh := card_le_card hsub
  rw [MinimumCubeSmallParity.cube_card K z hmin] at hh
  omega

def parity38 : ZMod 38 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 38) (ZMod 2)).toAddMonoidHom

def parity40 : ZMod 40 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 40) (ZMod 2)).toAddMonoidHom

theorem double_order_38 (x : ZMod 38) (hx : 2 • x ≠ 0) :
    2 < addOrderOf (2 • x) := by
  have hc : ∀ y : ZMod 38, 2 • y ≠ 0 →
      2 < 38 / Nat.gcd 38 (2 • y).val := by decide +kernel
  have ho : addOrderOf (2 • x) = 38 / Nat.gcd 38 (2 • x).val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (2 • x)]
    exact ZMod.addOrderOf_coe _ (by decide)
  rw [ho]
  exact hc x hx

theorem not_minimum_rigid_five_mod_38 (z : Fin 5 → ZMod 38)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    False := by
  have hp := nontrivial_of_large_cube 5 z hmin parity38 (by decide +kernel)
  rcases parity_cases (parity38 (∑ i,z i)) with hs | hs
  · have hh := even_total_growth 5 z hmin (by omega) 2 (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) parity38 hp hs
    norm_num at hh
  · have hx := MinimumCubeParityUnrestricted.odd_cubic_escape 5 z hmin 2 (by omega)
      (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) parity38 hp (fun b hb => double_order_38 (z b) hb.1)
    have hh := odd_cubic_count 5 2 (by omega) z hmin (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) parity38 hp hs hx
    norm_num at hh

theorem not_minimum_rigid_five_mod_39 (z : Fin 5 → ZMod 39)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    False := by
  have hd : Function.Injective (fun x : ZMod 39 => 2 • x) := by decide +kernel
  have hh := MinimumCubeSmallParity.count_of_double_injective 5 2 (by omega) (by omega)
    z hmin (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) hd
  norm_num at hh

theorem five_quotient_bound (q : ℕ) (hq : 0 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    40 ≤ q := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hh := MinimumCubeDoubleCount.cube_plus_reflected_doubles 5 z hmin (by omega) 2 (by convert ht using 1; congr 1; ext c; simp only [mem_filter])
  have hlo : 38 ≤ q := by simpa using hh
  by_contra hn
  have hc : q=38 ∨ q=39 := by omega
  rcases hc with rfl | rfl
  · exact not_minimum_rigid_five_mod_38 z hmin ht
  · exact not_minimum_rigid_five_mod_39 z hmin ht


theorem parity_sum_card {G : Type*} [AddCommGroup G] (K : ℕ)
    (z : Fin K → G) (χ : G →+ ZMod 2) :
    χ (∑ i,z i) = ((univ.filter (fun i : Fin K => χ (z i) = 1)).card : ZMod 2) := by
  classical
  rw [map_sum]
  calc
    (∑ i,χ (z i)) = ∑ i ∈ univ.filter (fun i : Fin K => χ (z i) = 1), (1 : ZMod 2) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      rcases parity_cases (χ (z i)) with h | h <;> simp [h]
    _ = _ := by simp

theorem double_order_odd_40 (x : ZMod 40) (hx : parity40 x = 1) :
    1 < addOrderOf (2 • x) := by
  have hc : ∀ y : ZMod 40, parity40 y = 1 →
      1 < 40 / Nat.gcd 40 (2 • y).val := by decide +kernel
  have ho : addOrderOf (2 • x) = 40 / Nat.gcd 40 (2 • x).val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (2 • x)]
    exact ZMod.addOrderOf_coe _ (by decide)
  rw [ho]
  exact hc x hx

theorem forty_has_three_odd_atoms (z : Fin 5 → ZMod 40)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    (univ.filter (fun i : Fin 5 => parity40 (z i) = 1)).card = 3 := by
  classical
  have hp := nontrivial_of_large_cube 5 z hmin parity40
    (by change (univ.filter (fun x : ZMod 40 => parity40 x = 0)).card < 32; decide +kernel)
  have hs : parity40 (∑ i,z i) = 1 := by
    apply (parity_cases _).resolve_left
    intro hh
    have hh' := even_total_growth 5 z hmin (by omega) 2 (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) parity40 hp hh
    norm_num at hh'
  let I := univ.filter (fun i : Fin 5 => parity40 (z i) = 1)
  have hsum : (I.card : ZMod 2) = 1 := (parity_sum_card 5 z parity40).symm.trans hs
  have hcard : I.card ≤ 5 := by simpa using card_le_univ I
  have hone : I.card ≠ 1 := by
    intro hh
    obtain ⟨a,haI⟩ := card_eq_one.mp hh
    have ha : parity40 (z a) = 1 := by
      have hh : a ∈ I := by rw [haI]; simp
      exact (mem_filter.mp hh).2
    have hu : ∀ b, parity40 (z b) = 1 → b=a := by
      intro b hb
      have hh : b ∈ I := mem_filter.mpr ⟨mem_univ _,hb⟩
      simpa [haI] using hh
    have hh := unique_odd_growth 5 z hmin (by omega) 2 (by convert ht using 1; congr 1; ext c; simp only [mem_filter]) parity40 a ha hu
    norm_num at hh
  have hf : I.card ≠ 5 := by
    intro hh
    have hI : I = univ := I.eq_univ_of_card (by simpa using hh)
    have hall : ∀ b, parity40 (z b) = 1 := by
      intro b
      have hh : b ∈ I := by rw [hI]; simp
      exact (mem_filter.mp hh).2
    have ht1 : (univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 1 := by
      have he : univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨a,ha⟩ := (mem_filter.mp hc).2
        have he := congrArg parity40 ha
        simp only [parity_double,hall] at he
        exact zero_ne_one he
      simp only [he,card_empty]
      omega
    have hx := MinimumCubeParityUnrestricted.odd_cubic_escape 5 z hmin 1 (by omega)
      (by convert ht1 using 1; congr 1; ext c; simp only [mem_filter]) parity40 hp (fun b _ => double_order_odd_40 (z b) (hall b))
    have hh' := odd_cubic_count 5 1 (by omega) z hmin (by convert ht1 using 1; congr 1; ext c; simp only [mem_filter]) parity40 hp hs hx
    norm_num at hh'
  change I.card = 3
  have hcases : I.card=0 ∨ I.card=2 ∨ I.card=3 ∨ I.card=4 := by omega
  rcases hcases with hh | hh | hh | hh
  · norm_num [hh] at hsum
  · rw [hh] at hsum
    exact False.elim ((by decide : (2 : ZMod 2) ≠ 1) hsum)
  · exact hh
  · rw [hh] at hsum
    exact False.elim ((by decide : (4 : ZMod 2) ≠ 1) hsum)

end MinimumCubeFiveParity


/-! Sound necessary conditions for finite searches of minimum-rigid cubes.
All certificate evaluation is intended to take place in Lean's kernel. -/
set_option autoImplicit false
open Finset DoublingEscape
namespace MinimumCubeFinite

theorem mask_testBit (l : List ℕ) (i : ℕ) : (mask l).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    change ((2^a) ||| mask l).testBit i = decide (i ∈ a :: l)
    rw [Nat.testBit_or,ih]
    simp [Nat.testBit_two_pow,eq_comm]

theorem mask_eq_sum (l : List ℕ) (hl : l.Nodup) : mask l = (l.map (fun a => 2^a)).sum := by
  have hp : (mask l).bitIndices.Perm l := by
    apply (List.perm_ext_iff_of_nodup Nat.bitIndices_nodup hl).mpr
    intro i
    simp [Nat.mem_bitIndices,mask_testBit]
  calc
    mask l = ((mask l).bitIndices.map (fun a => 2^a)).sum := (Nat.sum_map_two_pow_bitIndices _).symm
    _ = _ := (hp.map _).sum_eq

def cubeList {ι G : Type*} [AddCommGroup G] (z : ι → G) : List ι → List G
  | [] => [0]
  | a :: l => let c := cubeList z l; c ++ c.map (fun x => z a+x)

theorem mem_cubeList {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (z : ι → G) (l : List ι) (hl : l.Nodup) (x : G) (hx : x ∈ cubeList z l) :
    ∃ S : Finset ι, S ⊆ l.toFinset ∧ (∑ i ∈ S,z i) = x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x=0 := by simpa [cubeList] using hx
    exact ⟨∅,by simp,hx0.symm⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨S,hS,he⟩ := ih hl x hx
      exact ⟨S,fun i hi => by simpa using Or.inr (hS hi),he⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      obtain ⟨S,hS,he⟩ := ih hl v hv
      have haS : a ∉ S := fun h => ha (List.mem_toFinset.mp (hS h))
      refine ⟨insert a S,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · simpa using Or.inr (hS hi)
      · rw [sum_insert haS,he]

theorem cubeList_nodup {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (z : ι → G) (hc : Function.Injective (fun S : Finset ι => ∑ i ∈ S,z i))
    (l : List ι) (hl : l.Nodup) : (cubeList z l).Nodup := by
  induction l with
  | nil => simp [cubeList]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have hi : Function.Injective (fun x : G => z a+x) := fun _ _ h => add_left_cancel h
    refine List.nodup_append.mpr ⟨ih hl,(ih hl).map hi,?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hy
    obtain ⟨S,hS,hSx⟩ := mem_cubeList z l hl x hx
    obtain ⟨T,hT,hTv⟩ := mem_cubeList z l hl v hv
    have haT : a ∉ T := fun h => ha (List.mem_toFinset.mp (hT h))
    have heq : S = insert a T := hc (by dsimp; rw [sum_insert haT,hTv,he,hSx])
    have ham : a ∈ S := by rw [heq]; simp
    exact ha (List.mem_toFinset.mp (hS ham))

theorem cubeNat_cast {ι : Type*} (q : ℕ) [NeZero q] (z : ι → ZMod q) (l : List ι) :
    (cubeNat q (l.map (fun i => (z i).val))).map (fun x : ℕ => (x : ZMod q)) = cubeList z l := by
  induction l with
  | nil => simp [cubeNat,cubeList]
  | cons a l ih =>
    simp only [List.map_cons,cubeNat,cubeList,List.map_append,List.map_map]
    rw [ih]
    congr 1
    rw [← ih,List.map_map]
    apply List.map_congr_left
    intro b _
    simp [Function.comp_def,Nat.cast_add,ZMod.natCast_mod]

theorem cubeNat_nodup {ι : Type*} [DecidableEq ι] (q : ℕ) [NeZero q] (z : ι → ZMod q)
    (hc : Function.Injective (fun S : Finset ι => ∑ i ∈ S,z i))
    (l : List ι) (hl : l.Nodup) : (cubeNat q (l.map (fun i => (z i).val))).Nodup := by
  have hh := cubeList_nodup z hc l hl
  rw [← cubeNat_cast q z l] at hh
  exact hh.of_map _


variable (K q : ℕ) [NeZero q] (z : Fin K → ZMod q)
variable (hmin : ∀ k : Fin K → ℕ, (∑ i, k i) ≤ K →
  (∑ i, k i • z i) = ∑ i, z i → ∀ i, k i=1)

include hmin in
theorem double_in_cube (l : List (Fin K)) (hl : l.Nodup) (a : Fin K)
    (hm : 2 • z a ∈ cubeList z l) :
    2 • z a = 0 ∨ ∃ b ∈ l, 2 • z a = z b := by
  classical
  obtain ⟨S,hS,he⟩ := mem_cubeList z l hl _ hm
  have hs : S.card ≤ 1 := by
    by_contra hn
    let k := fun i => 2 * ind {a} i
    have hw : (∑ i, k i) ≤ S.card := by simp [k,← mul_sum,sum_ind]; omega
    have hv : (∑ i, k i • z i) = ∑ i ∈ S,z i := by
      simpa only [k,mul_smul,← smul_sum,sum_ind_smul,sum_singleton] using he.symm
    have hh := MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin) S k hw hv a
    by_cases ha : a ∈ S <;> simp [k,ind,ha] at hh
  rcases S.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
  · left; simpa using he.symm
  · have hSb : S = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb)
      (by simpa using hs)).symm
    exact Or.inr ⟨b,List.mem_toFinset.mp (hS hb),by simpa [hSb] using he.symm⟩

theorem double_val (a : Fin K) : (2 • z a).val = (2*(z a).val)%q := by
  rw [two_nsmul,ZMod.val_add,two_mul]

include hmin in
theorem topGood_of_minimum (l : List (Fin K)) (hl : l.Nodup) :
    topGood q (l.map (fun i => (z i).val)) = true := by
  classical
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  simp only [topGood,Bool.and_eq_true]
  refine ⟨by simpa only [beq_iff_eq] using (mask_eq_sum _ (cubeNat_nodup q z hc l hl)).symm,?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  by_cases hm : (2*(z a).val)%q ∈ cubeNat q (l.map (fun i => (z i).val))
  · have hv : 2 • z a ∈ cubeList z l := by
      rw [← cubeNat_cast q z l]
      exact List.mem_map.mpr ⟨_,hm,by simp [ZMod.natCast_mod,Nat.cast_mul,two_nsmul,two_mul]⟩
    rcases double_in_cube K q z hmin l hl a hv with h0 | ⟨b,hb,he⟩
    · have hh : (2*(z a).val)%q=0 := by rw [← double_val K q z a,h0]; simp
      simp [hh]
    · have hh : (2*(z a).val)%q ∈ l.map (fun i => (z i).val) :=
        List.mem_map.mpr ⟨b,hb,by rw [← double_val K q z a,he]⟩
      simp [hh]
  · simp [hm]


theorem targets_le (l : List (Fin K)) (hl : l.Nodup) :
    targets q (l.map (fun i => (z i).val)) ≤
      (univ.filter (fun b : Fin K => ∃ a, 2 • z a=z b)).card := by
  classical
  let p : Fin K → Bool := fun b => (l.map (fun i => (z i).val)).any
    (fun a => (2*a)%q == (z b).val)
  have he : targets q (l.map (fun i => (z i).val)) = (l.filter p).length := by
    simp only [targets,List.filter_map,List.length_map,p,Function.comp_def]
  rw [he,← List.toFinset_card_of_nodup (hl.filter p)]
  apply card_le_card
  intro b hb
  obtain ⟨hb,hp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have hh : (2 • z a).val = (z b).val := by
    rw [double_val K q z a]
    exact beq_iff_eq.mp he
  exact mem_filter.mpr ⟨mem_univ _,a,ZMod.val_injective q hh⟩

include hmin in
theorem two_three_ne_full (hK : 5 ≤ K) (a b : Fin K) :
    2 • z a + 3 • z b ≠ ∑ i,z i := by
  classical
  intro he
  let k := fun i => 2 * ind {a} i + 3 * ind {b} i
  have hw : (∑ i,k i) ≤ K := by simp [k,sum_add_distrib,← mul_sum,sum_ind]; omega
  have hv : (∑ i,k i • z i) = ∑ i,z i := by
    simpa only [k,add_smul,sum_add_distrib,mul_smul,← smul_sum,sum_ind_smul,sum_singleton] using he
  have hh := hmin k hw hv a
  simp [k,ind] at hh
  omega


include hmin in
theorem no23_of_minimum (hK : 5 ≤ K) (l : List (Fin K)) (hl : l.Nodup)
    (hfull : l.toFinset = univ) : no23 q (l.map (fun i => (z i).val)) = true := by
  classical
  have hsum : ((l.map (fun i => (z i).val)).sum : ZMod q) = ∑ i,z i := by
    rw [Nat.cast_list_sum,List.map_map]
    simp only [Function.comp_def,ZMod.natCast_zmod_val]
    rw [← List.sum_toFinset z hl,hfull]
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb
  apply bne_iff_ne.mpr
  intro he
  have heq := congrArg (fun x : ℕ => (x : ZMod q)) he
  have hv : 2 • z a + 3 • z b = ∑ i,z i := by
    simpa [ZMod.natCast_mod,hsum] using heq
  exact two_three_ne_full K q z hmin hK a b hv

end MinimumCubeFinite

set_option autoImplicit false
open Finset
namespace MinimumCubeNormalize

theorem minimum_map {ι G H : Type*} [Fintype ι] [AddCommGroup G] [AddCommGroup H]
    (z : ι → G) (e : G ≃+ H)
    (hmin : ∀ k : ι → ℕ, (∑ i,k i) ≤ Fintype.card ι →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1) :
    ∀ k : ι → ℕ, (∑ i,k i) ≤ Fintype.card ι →
      (∑ i,k i • e (z i)) = ∑ i,e (z i) → ∀ i,k i=1 := by
  intro k hk he
  apply hmin k hk
  apply e.injective
  simpa using he

theorem target_card_map {ι G H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (z : ι → G) (e : G ≃+ H) :
    (univ.filter (fun b => ∃ a, 2 • e (z a) = e (z b))).card =
      (univ.filter (fun b => ∃ a, 2 • z a = z b)).card := by
  classical
  congr 1
  ext b
  simp only [mem_filter,mem_univ,true_and,← map_nsmul,e.injective.eq_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonunit_odd_triple :
    ∀ x : ZMod 40, MinimumCubeFiveParity.parity40 x=1 → ¬ x.val.Coprime 40 →
    ∀ y : ZMod 40, MinimumCubeFiveParity.parity40 y=1 → ¬ y.val.Coprime 40 →
    ∀ z : ZMod 40, MinimumCubeFiveParity.parity40 z=1 → ¬ z.val.Coprime 40 →
    x≠y → x≠z → y≠z → x+y=0 ∨ x+z=0 ∨ y+z=0 := by decide +kernel

theorem forty_has_unit (z : Fin 5 → ZMod 40)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a, 2 • z a=z b)).card < 2) :
    ∃ a, IsUnit (z a) := by
  classical
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hz := CyclicCubeDoubling.atom_injective z hc
  have hodd := MinimumCubeFiveParity.forty_has_three_odd_atoms z hmin
    (by convert ht using 1)
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp (show 2 <
      (univ.filter (fun i => MinimumCubeFiveParity.parity40 (z i)=1)).card by omega)
  by_contra hn
  push Not at hn
  have hn' (i : Fin 5) : ¬ (z i).val.Coprime 40 := by
    intro hh
    have hu := (ZMod.isUnit_iff_coprime (z i).val 40).mpr hh
    exact hn i (by simpa using hu)
  have hp (i j : Fin 5) (hij : i≠j) : z i+z j≠0 := by
    intro he
    have hh : ({i,j} : Finset (Fin 5))=∅ := hc (by simpa [hij] using he)
    simp at hh
  have hh := nonunit_odd_triple (z a) (mem_filter.mp ha).2 (hn' a)
    (z b) (mem_filter.mp hb).2 (hn' b) (z c) (mem_filter.mp hc').2 (hn' c)
    (fun h => hab (hz h)) (fun h => hac (hz h)) (fun h => hbc (hz h))
  rcases hh with hh | hh | hh
  · exact hp a b hab hh
  · exact hp a c hac hh
  · exact hp b c hbc hh


theorem unit_to_one {R : Type*} [Semiring R] (x : R) (hx : IsUnit x) :
    ∃ e : R ≃+ R, e x=1 := by
  obtain ⟨u,rfl⟩ := hx
  let e : R ≃+ R := { u⁻¹.mulLeft with map_add' := by intro x y; exact mul_add _ _ _ }
  exact ⟨e,by change (↑u⁻¹ : R)*↑u=1; simp⟩

theorem sorted_values (q : ℕ) [NeZero q] (hq : 1 < q) (z : Fin 5 → ZMod q)
    (hc : Function.Injective (fun S : Finset (Fin 5) => ∑ i ∈ S,z i))
    (hone : ∃ a,z a=1) :
    ∃ p : Equiv.Perm (Fin 5), StrictMono (fun i => (z (p i)).val) ∧ (z (p 0)).val=1 := by
  let f : Fin 5 → ℕ := fun i => (z i).val
  let p := Tuple.sort f
  have hm : Monotone (fun i => (z (p i)).val) := Tuple.monotone_sort f
  have hi : Function.Injective (fun i => (z (p i)).val) :=
    (ZMod.val_injective q).comp ((CyclicCubeDoubling.atom_injective z hc).comp p.injective)
  refine ⟨p,hm.strictMono_of_injective hi,?_⟩
  obtain ⟨a,ha⟩ := hone
  have hle := hm (Fin.zero_le (p.symm a))
  have hval1 : (1 : ZMod q).val=1 := by
    rw [← Nat.cast_one, ZMod.val_natCast,Nat.mod_eq_of_lt hq]
  have hv : (z (p 0)).val ≤ 1 := by
    simpa [ha,hval1] using hle
  have hn : (z (p 0)).val ≠ 0 := by
    intro hh
    exact CyclicCubeDoubling.atom_ne_zero z hc (p 0) ((ZMod.val_eq_zero _).mp hh)
  omega

theorem odd_values_count (z : Fin 5 → ZMod 40)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2)
    (l : List (Fin 5)) (hl : l.Nodup) (hfull : l.toFinset=univ) :
    ((l.map (fun i => (z i).val)).filter (fun x => x%2==1)).length=3 := by
  classical
  have hp : ∀ x : ZMod 40, (x.val%2==1) = decide (MinimumCubeFiveParity.parity40 x=1) := by
    decide +kernel
  simp only [List.filter_map,List.length_map,Function.comp_def,hp]
  rw [← List.toFinset_card_of_nodup (hl.filter _),List.toFinset_filter,hfull]
  simpa only [decide_eq_true_eq] using MinimumCubeFiveParity.forty_has_three_odd_atoms z hmin
    (by convert ht using 1)

end MinimumCubeNormalize
namespace MinimumCubeFinite
theorem platform_cert40_all (b : ℕ) (hb : b < 40) : cert 40 b=true := by
  by_cases h8 : b<8
  · exact MinModulusMission.minimum_cube_certificate_40_low b (Nat.zero_le _) h8
  by_cases h16 : b<16
  · exact MinModulusMission.minimum_cube_certificate_40_middle b (by omega) h16
  exact MinModulusMission.minimum_cube_certificate_40_high b (by omega) hb
theorem platform_cert41_all (b : ℕ) (hb : b < 41) : cert 41 b=true := by
  by_cases h8 : b<8
  · exact MinModulusMission.minimum_cube_certificate_41_low b (Nat.zero_le _) h8
  by_cases h16 : b<16
  · exact MinModulusMission.minimum_cube_certificate_41_middle b (by omega) h16
  exact MinModulusMission.minimum_cube_certificate_41_high b (by omega) hb
end MinimumCubeFinite

set_option autoImplicit false
open Finset MinimumCubeFinite MinimumCubeNormalize
namespace MinimumCubeFiveCertificate

theorem normalized_impossible (q : ℕ) [NeZero q] (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2)
    (p : Equiv.Perm (Fin 5)) (hord : StrictMono (fun i => (z (p i)).val))
    (hone : (z (p 0)).val=1)
    (hpar : q=40 → (([p 0,p 1,p 2,p 3,p 4].map (fun i => (z i).val)).filter
      (fun x => x%2==1)).length=3)
    (hcert : ∀ b < q,cert q b=true) : False := by
  classical
  let b := (z (p 1)).val
  let c := (z (p 2)).val
  let d := (z (p 3)).val
  let e := (z (p 4)).val
  have hb : 1<b := by simpa [hone,b] using hord (show (0:Fin 5)<1 by decide)
  have hc : b<c := hord (by decide)
  have hd : c<d := hord (by decide)
  have he : d<e := hord (by decide)
  have h2 : [p 0,p 1].Nodup := by simp [p.injective.eq_iff]
  have h3 : [p 0,p 1,p 2].Nodup := by simp [p.injective.eq_iff]
  have h4 : [p 0,p 1,p 2,p 3].Nodup := by simp [p.injective.eq_iff]
  have h5 : [p 0,p 1,p 2,p 3,p 4].Nodup := by simp [p.injective.eq_iff]
  have hfull : [p 0,p 1,p 2,p 3,p 4].toFinset=univ := by
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    fin_cases j <;> simp
  have ht2 : targets q [1,b]<2 := lt_of_le_of_lt
    (by simpa [hone,b] using targets_le 5 q z _ h2) ht
  have ht3 : targets q [1,b,c]<2 := lt_of_le_of_lt
    (by simpa [hone,b,c] using targets_le 5 q z _ h3) ht
  have ht4 : targets q [1,b,c,d]<2 := lt_of_le_of_lt
    (by simpa [hone,b,c,d] using targets_le 5 q z _ h4) ht
  have ht5 : targets q [1,b,c,d,e]<2 := lt_of_le_of_lt
    (by simpa [hone,b,c,d,e] using targets_le 5 q z _ h5) ht
  have hp2 : topGood q [1,b]=true := by simpa [hone,b] using topGood_of_minimum 5 q z hmin _ h2
  have hp3 : topGood q [1,b,c]=true := by simpa [hone,b,c] using topGood_of_minimum 5 q z hmin _ h3
  have hp4 : topGood q [1,b,c,d]=true := by simpa [hone,b,c,d] using topGood_of_minimum 5 q z hmin _ h4
  have hp5 : topGood q [1,b,c,d,e]=true := by simpa [hone,b,c,d,e] using topGood_of_minimum 5 q z hmin _ h5
  have hr : no23 q [1,b,c,d,e]=true := by
    simpa [hone,b,c,d,e] using (no23_of_minimum 5 q z hmin (by omega) _ h5 hfull)
  have ho : q≠40 ∨ ([1,b,c,d,e].filter (fun x => x%2==1)).length=3 := by
    by_cases hq : q=40
    · exact Or.inr (by simpa [hone,b,c,d,e] using hpar hq)
    · exact Or.inl hq
  have hh := hcert b (ZMod.val_lt _)
  simp only [cert,hb,ht2,hp2,decide_true,Bool.true_and,Bool.not_true,Bool.false_or] at hh
  have hh := List.all_eq_true.mp hh c (List.mem_range.mpr (ZMod.val_lt _))
  simp only [hc,ht3,hp3,decide_true,Bool.true_and,Bool.not_true,Bool.false_or] at hh
  have hh := List.all_eq_true.mp hh d (List.mem_range.mpr (ZMod.val_lt _))
  simp only [hd,ht4,hp4,decide_true,Bool.true_and,Bool.not_true,Bool.false_or] at hh
  have hh := List.all_eq_true.mp hh e (List.mem_range.mpr (ZMod.val_lt _))
  have hguard : (q != 40 || ([1,b,c,d,e].filter (fun x => x%2==1)).length==3)=true := by
    simpa only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] using ho
  have hfalse : (false : Bool)=true := by
    simpa only [he,ht5,decide_true,hguard,hp5,hr,Bool.true_and,Bool.not_true] using hh
  cases hfalse


theorem unit_impossible (q : ℕ) [NeZero q] (hq : 1 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2)
    (hunit : ∃ a,IsUnit (z a)) (hcert : ∀ b < q,cert q b=true) : False := by
  classical
  obtain ⟨a,ha⟩ := hunit
  obtain ⟨e,he⟩ := unit_to_one (z a) ha
  let w := fun i => e (z i)
  have hw : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • w i) = ∑ i,w i → ∀ i,k i=1 := minimum_map z e (by simpa using hmin)
  have hwt : (univ.filter (fun b => ∃ a,2 • w a=w b)).card < 2 := by
    have hh : univ.filter (fun b => ∃ a,2 • w a=w b) =
        univ.filter (fun b => ∃ a,2 • z a=z b) := by
      ext b
      simp only [mem_filter,mem_univ,true_and,w,← map_nsmul,e.injective.eq_iff]
    rw [hh]
    exact ht
  have hc := MinimumCubeEscape.cube_injective w
    (MinimumCubeEscape.rigidity_of_full_sum w (by simpa using hw))
  obtain ⟨p,hp,hp0⟩ := sorted_values q hq w hc ⟨a,he⟩
  apply normalized_impossible q w hw hwt p hp hp0 _ hcert
  intro heq
  subst q
  have hl : [p 0,p 1,p 2,p 3,p 4].Nodup := by simp [p.injective.eq_iff]
  have hf : [p 0,p 1,p 2,p 3,p 4].toFinset=univ := by
    ext i
    obtain ⟨j,rfl⟩ := p.surjective i
    fin_cases j <;> simp
  exact odd_values_count w hw hwt _ hl hf

theorem not_mod_40 (z : Fin 5 → ZMod 40)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2) : False := by
  exact unit_impossible 40 (by omega) z hmin ht (forty_has_unit z hmin ht) platform_cert40_all

theorem not_mod_41 (z : Fin 5 → ZMod 41)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2) : False := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hc := MinimumCubeEscape.cube_injective z
    (MinimumCubeEscape.rigidity_of_full_sum z (by simpa using hmin))
  have hu : IsUnit (z 0) := isUnit_iff_ne_zero.mpr (CyclicCubeDoubling.atom_ne_zero z hc 0)
  exact unit_impossible 41 (by omega) z hmin ht ⟨0,hu⟩ platform_cert41_all

theorem five_quotient_bound (q : ℕ) (hq : 0 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i=1)
    (ht : (univ.filter (fun b => ∃ a,2 • z a=z b)).card < 2) : 42 ≤ q := by
  have hb := MinimumCubeFiveParity.five_quotient_bound q hq z hmin ht
  by_contra hn
  have hh : q=40 ∨ q=41 := by omega
  rcases hh with rfl | rfl
  · exact not_mod_40 z hmin ht
  · exact not_mod_41 z hmin ht

end MinimumCubeFiveCertificate

theorem solution  (q : ℕ) (hq : 0 < q) (z : Fin 5 → ZMod q)
    (hmin : ∀ k : Fin 5 → ℕ, (∑ i,k i) ≤ 5 →
      (∑ i,k i • z i) = ∑ i,z i → ∀ i,k i = 1)
    (ht : (Finset.univ.filter (fun c : Fin 5 => ∃ a, 2 • z a = z c)).card < 2) :
    42 ≤ q  := by
  exact MinimumCubeFiveCertificate.five_quotient_bound q hq z hmin ht

#print axioms solution
