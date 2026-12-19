-- Prove2me | solution 1 for Aird2026.rem_even_proj
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:15:31.289493+00:00
-- url     : https://prove2.me/submissions/b8c8fc9d-265c-48dc-9f01-da17ca6a4a8e

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

open Aird2026

open Matrix
open scoped MatrixGroups

private lemma grank_eq (G : Type) [Group G] [Finite G] : grank G = Group.rank G := by
  obtain ⟨s, hs, ht⟩ := Group.rank_spec G
  have h : Group.rank G ∈ {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤} :=
    ⟨s, hs, ht⟩
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) h) (le_csInf ⟨_, h⟩ ?_)
  rintro _ ⟨t, rfl, htop⟩
  exact Group.rank_le htop

private def Bounds (G : Type) [Group G] [Finite G] (r : ℕ) : Prop :=
  Group.rank G ≤ r ∧ ∃ (H : Type) (_ : CommGroup H) (_ : Finite H) (f : G →* H),
    Function.Surjective f ∧ (∀ h : H, h ^ 2 = 1) ∧ Nat.card H = 2 ^ r

private lemma lower {G H : Type} [Group G] [Finite G] [CommGroup H] [Finite H]
    {r : ℕ} (f : G →* H) (hf : Function.Surjective f) (he : ∀ h : H, h ^ 2 = 1)
    (hc : Nat.card H = 2 ^ r) : r ≤ Group.rank G := by
  refine le_trans ?_ (Group.rank_le_of_surjective f hf)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← hc]
  exact Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' H he)

private lemma cyclicBound (G : Type) [CommGroup G] [Finite G] (hc : IsCyclic G)
    (he : 2 ∣ Nat.card G) : Bounds G 1 := by
  classical
  constructor
  · obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have ht : Subgroup.closure (↑({x} : Finset G) : Set G) = ⊤ := by
      simpa [Subgroup.zpowers_eq_closure] using hx
    simpa using Group.rank_le ht
  · let K := (powMonoidHom 2 : G →* G).range
    refine ⟨G ⧸ K, inferInstance, inferInstance, QuotientGroup.mk' K,
      QuotientGroup.mk'_surjective K, ?_, ?_⟩
    · intro h
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K h
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr ⟨x, rfl⟩
    · change K.index = _
      rw [IsCyclic.index_powMonoidHom_range, Nat.gcd_eq_right he, pow_one]

private lemma twoBound (k : ℕ) : Bounds (ZMod (2 ^ (k + 3)))ˣ 2 := by
  classical
  let G := (ZMod (2 ^ (k + 3)))ˣ
  constructor
  · let x : G := ZMod.unitOfCoprime 5 (Nat.gcd_pow_right_of_gcd_eq_one rfl)
    have hx : orderOf x = 2 ^ (k + 1) := by
      rw [← orderOf_units]
      exact ZMod.orderOf_five (k + 1)
    have hi : (Subgroup.zpowers x).index = 2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (Subgroup.zpowers x) from Nat.card_pos)
      rw [Subgroup.card_mul_index, Nat.card_zpowers, hx, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ]
    obtain ⟨y, hy⟩ := Subgroup.index_dvd_two_iff.mp (dvd_of_eq hi)
    let s : Finset G := {x, y}
    let K := Subgroup.closure (s : Set G)
    have hxK : Subgroup.zpowers x ≤ K := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp [s]))
    have hyK : y ∈ K := Subgroup.subset_closure (by simp [s])
    have ht : K = ⊤ := by
      apply top_unique
      intro b _
      rcases hy b with h | h
      · exact (K.mul_mem_cancel_right hyK).mp (hxK h)
      · exact hxK h
    exact (Group.rank_le (S := s) ht).trans (Finset.card_le_two)
  · have hd : 8 ∣ 2 ^ (k + 3) := Nat.pow_dvd_pow 2 (show 3 ≤ k + 3 by omega)
    refine ⟨(ZMod 8)ˣ, inferInstance, inferInstance, ZMod.unitsMap hd,
      ZMod.unitsMap_surjective hd, ?_, ?_⟩
    · decide
    · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide

private lemma combine {G A B : Type} [Group G] [Group A] [Group B] [Finite G] [Finite A] [Finite B]
    {r s : ℕ} (e : G ≃* A × B) (ha : Bounds A r) (hb : Bounds B s) : Bounds G (r + s) := by
  classical
  obtain ⟨ar, H, hH, fH, f, hf, h2, hc⟩ := ha
  obtain ⟨br, J, hJ, fJ, g, hg, j2, jc⟩ := hb
  constructor
  · rw [Group.rank_congr e]
    obtain ⟨u, hu, hu'⟩ := Group.rank_spec A
    obtain ⟨v, hv, hv'⟩ := Group.rank_spec B
    let i := MonoidHom.inl A B
    let j := MonoidHom.inr A B
    let w := u.image i ∪ v.image j
    let K := Subgroup.closure (w : Set (A × B))
    have hi : ⊤ ≤ K.comap i := by
      rw [← hu']
      rw [Subgroup.closure_le]
      intro a ha
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem i ha))
    have hj : ⊤ ≤ K.comap j := by
      rw [← hv']
      rw [Subgroup.closure_le]
      intro b hb
      exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem j hb))
    have ht : K = ⊤ := by
      apply top_unique
      rintro ⟨a,b⟩ _
      have h : (a,1) * (1,b) ∈ K := K.mul_mem (hi (show a ∈ ⊤ from trivial)) (hj (show b ∈ ⊤ from trivial))
      simpa using h
    exact (Group.rank_le (S := w) ht).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (hu.le.trans ar))
        (Finset.card_image_le.trans (hv.le.trans br))))
  · refine ⟨H × J, inferInstance, inferInstance, (f.prodMap g).comp e.toMonoidHom,
      ?_, fun z => Prod.ext (h2 z.1) (j2 z.2), by rw [Nat.card_prod, hc, jc, pow_add]⟩
    rintro ⟨a,b⟩
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hg b
    exact ⟨e.symm (x,y), by simp⟩

private lemma unitQuotient (m : ℕ) (hm : 1 < m) :
    letI : NeZero m := ⟨by omega⟩
    ∃ d, Bounds (ZMod m)ˣ d := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | coprime a b ha hb hab ia ib =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨r, ar⟩ := ia ha
    obtain ⟨s, bs⟩ := ib hb
    exact ⟨r + s, combine ((Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans .prodUnits)
      ar bs⟩
  | prime_pow p k hp hk =>
    have : NeZero p := ⟨hp.ne_zero⟩
    by_cases h : p = 2
    · subst p
      match k with
      | 0 => omega
      | 1 =>
        have : Subsingleton (ZMod (2 ^ 1))ˣ := ⟨by decide⟩
        exact ⟨0, (Group.rank_eq_zero _).le, (ZMod (2^1))ˣ, inferInstance, inferInstance,
          MonoidHom.id (ZMod (2^1))ˣ, Function.surjective_id, fun _ => Subsingleton.elim _ _, by simp⟩
      | 2 =>
        refine ⟨1, cyclicBound _ ZMod.isCyclic_units_four ?_⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
      | k + 3 => exact ⟨2, twoBound k⟩
    · have h2 : ¬2 ∣ p ^ k := by
        intro hd
        exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm
      refine ⟨1, cyclicBound _ (ZMod.isCyclic_units_of_prime_pow p hp h k) ?_⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ← even_iff_two_dvd]
      exact Nat.totient_even (by omega)

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (he : Even n) :
    projUnitRank n m = unitRank m := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨r, hu, H, hH, fH, f, hf, he2, hc⟩ := unitQuotient m hm
  rw [projUnitRank, unitRank, grank_eq, grank_eq]
  have hk : powSubgroup n m ≤ f.ker := by
    rintro _ ⟨u,rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul, he2, one_pow]
  refine le_antisymm (Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective (powSubgroup n m)))
    (hu.trans (lower (QuotientGroup.lift _ f hk) ?_ he2 hc))
  intro y
  obtain ⟨u, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' _ u, rfl⟩
