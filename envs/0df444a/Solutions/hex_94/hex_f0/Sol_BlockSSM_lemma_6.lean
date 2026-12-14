-- Prove2me | solution 1 for BlockSSM.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:01:03.592262+00:00
-- url     : https://prove2.me/submissions/014bc792-9542-441f-8136-148dbb4f8e5e

import Mathlib
import Definitions.hex_f0.hex_09.Def_BlockSSM_Tracker_Tracks
import Definitions.hex_4c.hex_c8.Def_BlockSSM_Tracker_IsLeastRankIdempotent
import Definitions.hex_89.hex_00.Def_BlockSSM_Tracker_corner

universe u

open BlockSSM
open AffineSubspace

namespace P2M_94f01e31

variable {G : Type u} [Group G] {b : ℕ∞} (T : Tracker G b)

/-! ### Word maps as affine maps (reused from Lemma 5) -/

noncomputable def wordMapAffine (s : List G) : State T.n →ᵃ[ℂ] State T.n :=
  s.foldl (fun acc g => (T.stepAffine g).comp acc) (AffineMap.id ℂ (State T.n))

theorem foldl_affine_apply (s : List G) (acc : State T.n →ᵃ[ℂ] State T.n) (h : State T.n) :
    (s.foldl (fun acc g => (T.stepAffine g).comp acc) acc) h
      = s.foldl (fun x g => T.step g x) (acc h) := by
  induction s generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, AffineMap.comp_apply, T.stepAffine_apply]

theorem wordMapAffine_apply (s : List G) (h : State T.n) :
    wordMapAffine T s h = T.wordMap s h := by
  rw [wordMapAffine, foldl_affine_apply]; rfl

theorem wordMap_mem_reach (s : List G) {r : State T.n} (hr : r ∈ T.reach) :
    T.wordMap s r ∈ T.reach := by
  obtain ⟨t, rfl⟩ := hr
  refine ⟨t ++ s, ?_⟩
  show T.wordMap (t ++ s) T.h₀ = T.wordMap s (T.wordMap t T.h₀)
  simp only [Tracker.wordMap, List.foldl_append]

theorem h0_mem_reach : T.h₀ ∈ T.reach := ⟨[], rfl⟩
theorem h0_mem_hull : T.h₀ ∈ T.hull := subset_affineSpan ℂ T.reach (h0_mem_reach T)

theorem wordRes_eq_of_eqOn_reach (s s' : List G)
    (h : ∀ r ∈ T.reach, T.wordMap s r = T.wordMap s' r) :
    T.wordRes s = T.wordRes s' := by
  have hEq : Set.EqOn (wordMapAffine T s) (wordMapAffine T s') T.reach := by
    intro r hr
    rw [wordMapAffine_apply, wordMapAffine_apply]
    exact h r hr
  have hspan : Set.EqOn (wordMapAffine T s) (wordMapAffine T s') (affineSpan ℂ T.reach) :=
    AffineMap.eqOn_affineSpan hEq
  funext x
  apply Subtype.ext
  show T.wordMap s x.1 = T.wordMap s' x.1
  rw [← wordMapAffine_apply, ← wordMapAffine_apply]
  exact hspan x.2

theorem mem_reach_of_mem (x : Function.End T.hull) (hx : x ∈ T.transMonoid) (r : State T.n)
    (hr : r ∈ T.reach) :
    ((x ⟨r, subset_affineSpan ℂ T.reach hr⟩ : T.hull) : State T.n) ∈ T.reach := by
  obtain ⟨s, rfl⟩ := hx
  exact wordMap_mem_reach T s hr

theorem finite_transMonoid (hf : T.IsFiniteState) : Finite T.transMonoid := by
  haveI : Finite T.reach := hf.to_subtype
  refine Finite.of_injective
    (β := T.reach → T.reach)
    (fun x r => ⟨((x.1 ⟨r.1, subset_affineSpan ℂ T.reach r.2⟩ : T.hull) : State T.n),
        mem_reach_of_mem T x.1 x.2 r.1 r.2⟩) ?_
  intro x y hxy
  apply Subtype.ext
  obtain ⟨s, hs⟩ := x.2
  obtain ⟨s', hs'⟩ := y.2
  rw [← hs, ← hs']
  apply wordRes_eq_of_eqOn_reach
  intro r hr
  have h1 := congrArg Subtype.val (congrFun hxy ⟨r, hr⟩)
  dsimp only at h1
  rw [← hs, ← hs'] at h1
  exact h1

/-! ### Image sets and affine rank -/

def imgSet (F : Function.End T.hull) : Set (State T.n) :=
  Set.range (fun x : T.hull => ((F x : T.hull) : State T.n))

noncomputable def imgAff (s : List G) : AffineSubspace ℂ (State T.n) :=
  T.hull.map (wordMapAffine T s)

theorem imgSet_eq_coe (s : List G) :
    imgSet T (T.wordRes s) = (↑(imgAff T s) : Set (State T.n)) := by
  rw [imgAff, AffineSubspace.coe_map]
  ext v
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.1, x.2, by rw [wordMapAffine_apply]; exact hx⟩
  · rintro ⟨p, hp, hx⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [wordMapAffine_apply] at hx; exact hx

theorem affineRank_eq (s : List G) :
    T.affineRank (T.wordRes s) = Module.finrank ℂ (imgAff T s).direction := by
  show Module.finrank ℂ (vectorSpan ℂ (imgSet T (T.wordRes s))) = _
  rw [imgSet_eq_coe, ← direction_affineSpan, affineSpan_coe]

theorem imgAff_nonempty (s : List G) : (↑(imgAff T s) : Set (State T.n)).Nonempty :=
  ⟨wordMapAffine T s T.h₀, AffineSubspace.mem_map_of_mem _ (h0_mem_hull T)⟩

theorem img_squeeze (A B : Function.End T.hull) (hA : A ∈ T.transMonoid) (hB : B ∈ T.transMonoid)
    (hsub : imgSet T A ⊆ imgSet T B) (hrank : T.affineRank A = T.affineRank B)
    [FiniteDimensional ℂ (State T.n)] :
    imgSet T A = imgSet T B := by
  obtain ⟨sA, rfl⟩ := hA
  obtain ⟨sB, rfl⟩ := hB
  rw [imgSet_eq_coe, imgSet_eq_coe] at hsub ⊢
  have hle : imgAff T sA ≤ imgAff T sB := SetLike.coe_subset_coe.mp hsub
  have hdir_le : (imgAff T sA).direction ≤ (imgAff T sB).direction := direction_le hle
  have hfr : Module.finrank ℂ (imgAff T sA).direction = Module.finrank ℂ (imgAff T sB).direction := by
    rw [← affineRank_eq, ← affineRank_eq, hrank]
  have hdir : (imgAff T sA).direction = (imgAff T sB).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le hfr
  have := eq_of_direction_eq_of_nonempty_of_le hdir (imgAff_nonempty T sA) hle
  rw [this]

theorem rank_mono (A B : Function.End T.hull) [FiniteDimensional ℂ (State T.n)]
    (hsub : imgSet T A ⊆ imgSet T B) : T.affineRank A ≤ T.affineRank B := by
  show Module.finrank ℂ (vectorSpan ℂ (imgSet T A)) ≤ Module.finrank ℂ (vectorSpan ℂ (imgSet T B))
  exact Submodule.finrank_mono (vectorSpan_mono ℂ hsub)

/-! ### Idempotent power in a finite monoid -/

theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (F : M) :
    ∃ k, 1 ≤ k ∧ IsIdempotentElem (F ^ k) := by
  obtain ⟨i, j, hij, hfe⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) hfe.symm (by omega)
  have hab : F ^ (i + 1) = F ^ (j + 1) := hfe
  obtain ⟨p, hp, hpeq⟩ : ∃ p, 1 ≤ p ∧ j + 1 = (i + 1) + p := ⟨j - i, by omega, by omega⟩
  have hab2 : F ^ (i + 1) = F ^ ((i + 1) + p) := by rw [← hpeq]; exact hab
  have hstep : ∀ m, (i + 1) ≤ m → F ^ (m + p) = F ^ m := by
    intro m hm
    have hsplit : m + p = (m - (i + 1)) + ((i + 1) + p) := by omega
    have hsplit2 : m = (m - (i + 1)) + (i + 1) := by omega
    rw [hsplit, pow_add, ← hab2, ← pow_add, ← hsplit2]
  have hperiod : ∀ t m, (i + 1) ≤ m → F ^ (m + t * p) = F ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ n ih =>
      intro m hm
      have e : m + (n + 1) * p = (m + n * p) + p := by ring
      rw [e, hstep _ (by have := ih m hm; omega), ih m hm]
  refine ⟨(i + 1) * p, ?_, ?_⟩
  · nlinarith [hp]
  · show F ^ ((i + 1) * p) * F ^ ((i + 1) * p) = F ^ ((i + 1) * p)
    rw [← pow_add]
    have ha_le : (i + 1) ≤ (i + 1) * p := by nlinarith [hp]
    rw [hperiod (i + 1) ((i + 1) * p) ha_le]

/-! ### Corner multiplication -/

theorem corner_mul (E : T.transMonoid) (hEE : E * E = E) (X Y : T.transMonoid) :
    (E * X * E) * (E * Y * E) = E * (X * E * Y) * E := by
  simp only [mul_assoc]
  rw [← mul_assoc E E, hEE]

end P2M_94f01e31

theorem solution {G : Type u} [Group G] [Finite G] {b : ℕ∞} (T : Tracker G b) (ht : T.Tracks)
    (hf : T.IsFiniteState) :
    (∃ E, T.IsLeastRankIdempotent E) ∧
    ∀ E, T.IsLeastRankIdempotent E →
      E ∈ T.corner E ∧
      (∀ F ∈ T.corner E, ∀ F' ∈ T.corner E, F * F' ∈ T.corner E) ∧
      (∀ F ∈ T.corner E, E * F = F ∧ F * E = F) ∧
      (∀ F ∈ T.corner E, ∃ F' ∈ T.corner E, F * F' = E ∧ F' * F = E) ∧
      (∀ F ∈ T.corner E, Set.MapsTo F.1 (Set.range E.1) (Set.range E.1)) ∧
      (∀ F ∈ T.corner E, ∀ F' ∈ T.corner E, (∀ x ∈ Set.range E.1, F.1 x = F'.1 x) → F = F') ∧
      (∀ p : T.transMonoid →* G, (∀ s : List G, p (T.wordElt s) = wordProd s) →
        ∀ g : G, ∃ F ∈ T.corner E, p F = g) := by
  haveI hfin : Finite T.transMonoid := P2M_94f01e31.finite_transMonoid T hf
  refine ⟨?_, ?_⟩
  · -- EXISTENCE of a least-rank idempotent
    haveI : Nonempty {E : T.transMonoid // IsIdempotentElem E} := ⟨⟨1, mul_one 1⟩⟩
    obtain ⟨⟨E, hEidem⟩, hmin⟩ := Finite.exists_min
      (fun E : {E : T.transMonoid // IsIdempotentElem E} => T.affineRank E.1.1)
    exact ⟨E, hEidem, fun F hF => hmin ⟨F, hF⟩⟩
  · -- PROPERTIES of any least-rank idempotent E
    intro E hELeast
    obtain ⟨hE, hmin⟩ := hELeast
    have hEE : E * E = E := hE
    have hE1 : E.1 * E.1 = E.1 := by rw [← Submonoid.coe_mul, hEE]
    have hidemz : ∀ z, E.1 (E.1 z) = E.1 z := by
      intro z
      show (E.1 * E.1) z = E.1 z
      rw [hE1]
    have corner_self : E ∈ T.corner E := ⟨1, by rw [mul_one]; exact hEE.symm⟩
    have corner_fix : ∀ (U : T.transMonoid) (z : T.hull),
        (E * U * E).1 z = (E * U * E).1 (E.1 z) := by
      intro U z
      show E.1 (U.1 (E.1 z)) = E.1 (U.1 (E.1 (E.1 z)))
      rw [hidemz]
    have faithful : ∀ F ∈ T.corner E, ∀ F' ∈ T.corner E,
        (∀ x ∈ Set.range E.1, F.1 x = F'.1 x) → F = F' := by
      rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ hagree
      apply Subtype.ext
      funext z
      rw [corner_fix X z, corner_fix Y z]
      exact hagree (E.1 z) ⟨z, rfl⟩
    have corner_pow : ∀ (F : T.transMonoid), F ∈ T.corner E → ∀ n, F ^ (n + 1) ∈ T.corner E := by
      intro F hF n
      induction n with
      | zero => show F ^ 1 ∈ T.corner E; rw [pow_one]; exact hF
      | succ m ih =>
        obtain ⟨A, hA⟩ := ih
        obtain ⟨B, hB⟩ := hF
        exact ⟨A * E * B, by rw [pow_succ, hA, hB]; exact P2M_94f01e31.corner_mul T E hEE A B⟩
    have corner_imgSet_sub : ∀ (F : T.transMonoid), F ∈ T.corner E →
        P2M_94f01e31.imgSet T F.1 ⊆ P2M_94f01e31.imgSet T E.1 := by
      rintro _ ⟨Z, rfl⟩ v ⟨x, rfl⟩
      exact ⟨Z.1 (E.1 x), rfl⟩
    refine ⟨corner_self, ?_, ?_, ?_, ?_, faithful, ?_⟩
    · -- closure
      rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      exact ⟨X * E * Y, P2M_94f01e31.corner_mul T E hEE X Y⟩
    · -- E is a two-sided identity
      rintro _ ⟨X, rfl⟩
      constructor
      · rw [← mul_assoc, ← mul_assoc, hEE]
      · rw [mul_assoc, hEE]
    · -- inverses
      rintro _ ⟨W, rfl⟩
      obtain ⟨k, hk1, hidem⟩ := P2M_94f01e31.exists_idempotent_pow (E * W * E)
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hFcorner : E * W * E ∈ T.corner E := ⟨W, rfl⟩
      have hFkcorner : (E * W * E) ^ (m + 1) ∈ T.corner E := corner_pow _ hFcorner m
      have hsub : P2M_94f01e31.imgSet T ((E * W * E) ^ (m + 1)).1
          ⊆ P2M_94f01e31.imgSet T E.1 := corner_imgSet_sub _ hFkcorner
      have hrank_le : T.affineRank ((E * W * E) ^ (m + 1)).1 ≤ T.affineRank E.1 :=
        P2M_94f01e31.rank_mono T _ _ hsub
      have hrank_ge : T.affineRank E.1 ≤ T.affineRank ((E * W * E) ^ (m + 1)).1 :=
        hmin _ hidem
      have hrank_eq : T.affineRank ((E * W * E) ^ (m + 1)).1 = T.affineRank E.1 :=
        le_antisymm hrank_le hrank_ge
      have himg : P2M_94f01e31.imgSet T ((E * W * E) ^ (m + 1)).1 = P2M_94f01e31.imgSet T E.1 :=
        P2M_94f01e31.img_squeeze T _ _ ((E * W * E) ^ (m + 1)).2 E.2 hsub hrank_eq
      have hFk1 : ((E * W * E) ^ (m + 1)).1 * ((E * W * E) ^ (m + 1)).1
          = ((E * W * E) ^ (m + 1)).1 := by rw [← Submonoid.coe_mul, hidem]
      have hidemFk : ∀ w, ((E * W * E) ^ (m + 1)).1 (((E * W * E) ^ (m + 1)).1 w)
          = ((E * W * E) ^ (m + 1)).1 w := by
        intro w
        show (((E * W * E) ^ (m + 1)).1 * ((E * W * E) ^ (m + 1)).1) w
            = ((E * W * E) ^ (m + 1)).1 w
        rw [hFk1]
      have hfix : ∀ x ∈ Set.range E.1, ((E * W * E) ^ (m + 1)).1 x = x := by
        intro x hx
        obtain ⟨y, rfl⟩ := hx
        have hmem : ((E.1 y : T.hull) : State T.n)
            ∈ P2M_94f01e31.imgSet T ((E * W * E) ^ (m + 1)).1 := by
          rw [himg]; exact ⟨y, rfl⟩
        obtain ⟨w, hw⟩ := hmem
        have hwF : ((E * W * E) ^ (m + 1)).1 w = E.1 y := Subtype.ext hw
        calc ((E * W * E) ^ (m + 1)).1 (E.1 y)
            = ((E * W * E) ^ (m + 1)).1 (((E * W * E) ^ (m + 1)).1 w) := by rw [← hwF]
          _ = ((E * W * E) ^ (m + 1)).1 w := hidemFk w
          _ = E.1 y := hwF
      have hFkE : (E * W * E) ^ (m + 1) = E := by
        apply faithful _ hFkcorner E corner_self
        intro x hx
        rw [hfix x hx]
        obtain ⟨y, rfl⟩ := hx
        exact (hidemz y).symm
      have e1 : (E * W * E) * E = E * W * E := by rw [mul_assoc, hEE]
      have e2 : E * (E * W * E) = E * W * E := by rw [← mul_assoc, ← mul_assoc, hEE]
      have e3 : (E * W * E) * (E * W * E) ^ m = (E * W * E) ^ (m + 1) :=
        (pow_succ' (E * W * E) m).symm
      have e4 : (E * W * E) ^ m * (E * W * E) = (E * W * E) ^ (m + 1) :=
        (pow_succ (E * W * E) m).symm
      refine ⟨E * (E * W * E) ^ m * E, ⟨(E * W * E) ^ m, rfl⟩, ?_, ?_⟩
      · rw [← mul_assoc, ← mul_assoc, e1, e3, hFkE, hEE]
      · rw [mul_assoc, e2, mul_assoc, e4, hFkE, hEE]
    · -- MapsTo on E(V)
      rintro _ ⟨W, rfl⟩
      intro x _
      exact ⟨W.1 (E.1 x), rfl⟩
    · -- surjection onto G
      intro p hp
      have hidempE : p E * p E = p E := by rw [← map_mul, hEE]
      have hpE : p E = 1 := by
        have h2 : p E * p E = p E * 1 := by rw [mul_one]; exact hidempE
        exact mul_left_cancel h2
      intro g
      refine ⟨E * T.wordElt [g] * E, ⟨T.wordElt [g], rfl⟩, ?_⟩
      have hpg : p (T.wordElt [g]) = g := by rw [hp]; simp [wordProd]
      rw [map_mul, map_mul, hpE, hpg, one_mul, mul_one]
