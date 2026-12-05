-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etNbhd_kills_fibre_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:02.932616+00:00
-- url     : https://prove2.me/submissions/3e1274ce-4f59-4a74-acb6-ccde0a502d60

import Mathlib
import Definitions.hex_d6.hex_14.Def_WeilConjectures_PoincareDuality_AcycLocalMain
import Theorems.hex_f6.hex_35.Thm_WeilConjectures_PoincareDuality_AcycLocal_E2_prime_pos
import Theorems.hex_1a.hex_2e.Thm_WeilConjectures_PoincareDuality_AcycLocal_E2_prime_zero
import Theorems.hex_60.hex_8e.Thm_WeilConjectures_Etale_finite_H_const_fibre_smooth_affine_curve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etNbhd_kills_fibre_cohomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale

attribute [local instance] WeilConjectures.PoincareDuality.AcycLocal.finite_Lam

section KeyLemma

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of (Polynomial A)))
  (ha₁ : IsClosed ({a default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end KeyLemma

section Assembly

variable {A : Type} [CommRing A] {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  {Ω : Type} [Field Ω] (a : Spec (.of Ω) ⟶ X) (Λ : Ab.{1})

variable (f : X ⟶ Spec (.of A))

lemma fibMapComp_fac {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fibMapComp t f h' u ≫ fibMap t f u = fibMap t f (h' ≫ u) := by
  apply pullback.hom_ext
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    simp
  · simp only [fibMapComp, fibMap, pullback.map, Category.assoc]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

lemma fibMapComp_snd {U U'' : Scheme.{0}} (h' : U'' ⟶ U) (u : U ⟶ X) :
    fibMapComp t f h' u ≫ pullback.snd (u ≫ f) t = pullback.snd ((h' ≫ u) ≫ f) t := by
  simp only [fibMapComp, pullback.map]
  erw [pullback.lift_snd]
  simp

lemma kills_comp {v : ℕ} {U U'' : Scheme.{0}} (h' : U'' ⟶ U) {u : U ⟶ X}
    {x : SmallEtaleCohomology (fib t f) (const _ Λ) v} (hx : Kills t Λ f v u x) :
    Kills t Λ f v (h' ≫ u) x := by
  unfold Kills at *
  rw [← fibMapComp_fac, pullbackH_comp, hx, map_zero]

lemma killsConst_comp {U U'' : Scheme.{0}} (h' : U'' ⟶ U) {u : U ⟶ X}
    {x : SmallEtaleCohomology (fib t f) (const _ Λ) 0} (hx : KillsConst t Λ f u x) :
    KillsConst t Λ f (h' ≫ u) x := by
  obtain ⟨c₀, hc⟩ := hx
  refine ⟨c₀, ?_⟩
  rw [← fibMapComp_fac, pullbackH_comp, hc, ← pullbackH_comp, fibMapComp_snd]

lemma exists_kills {v : ℕ} (h : DiesLocally t f a Λ v)
    (x : SmallEtaleCohomology (fib t f) (const _ Λ) v) : ∃ N : EtNbhd a, Kills t Λ f v N.u x := by
  have key : ∀ g : X ⟶ Spec (.of A), g = (EtNbhd.id a).u ≫ f →
      ∀ y : SmallEtaleCohomology (fib t g) (const _ Λ) v,
        ∃ (U' : Scheme.{0}) (w : U' ⟶ X) (_ : AlgebraicGeometry.Etale w)
          (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = a), pullbackH (fibMap t g w) Λ v y = 0 := by
    rintro g rfl y
    exact h (EtNbhd.id a) y
  obtain ⟨U', w, hw, l', hl', hk⟩ := key f (by simp [EtNbhd.id]) x
  exact ⟨⟨U', w, hw, l', hl'⟩, hk⟩

lemma exists_killsConst (h : ConstLocally t f a Λ)
    (x : SmallEtaleCohomology (fib t f) (const _ Λ) 0) :
    ∃ N : EtNbhd a, KillsConst t Λ f N.u x := by
  have key : ∀ g : X ⟶ Spec (.of A), g = (EtNbhd.id a).u ≫ f →
      ∀ y : SmallEtaleCohomology (fib t g) (const _ Λ) 0,
        ∃ (U' : Scheme.{0}) (w : U' ⟶ X) (_ : AlgebraicGeometry.Etale w)
          (l' : Spec (.of Ω) ⟶ U') (_ : l' ≫ w = a)
          (c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ Λ) 0),
          pullbackH (fibMap t g w) Λ 0 y = pullbackH (pullback.snd (w ≫ g) t) Λ 0 c₀ := by
    rintro g rfl y
    exact h (EtNbhd.id a) y
  obtain ⟨U', w, hw, l', hl', c₀, hk⟩ := key f (by simp [EtNbhd.id]) x
  exact ⟨⟨U', w, hw, l', hl'⟩, c₀, hk⟩

theorem exists_nbhd_of_diesLocally (v : ℕ)
    (hfin : Finite (SmallEtaleCohomology (fib t f) (const _ Λ) v)) (h : DiesLocally t f a Λ v) :
    ∃ N : EtNbhd a, ∀ x, pullbackH (fibMap t f N.u) Λ v x = 0 := by
  classical
  have := Fintype.ofFinite (SmallEtaleCohomology (fib t f) (const _ Λ) v)
  suffices H : ∀ s : Finset (SmallEtaleCohomology (fib t f) (const _ Λ) v),
      ∃ N : EtNbhd a, ∀ x ∈ s, Kills t Λ f v N.u x by
    obtain ⟨N, hN⟩ := H Finset.univ
    exact ⟨N, fun x ↦ hN x (Finset.mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨EtNbhd.id a, by simp⟩
  | insert x s _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := exists_kills t a Λ f h x
    refine ⟨N.prod a N', fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · change Kills t Λ f v (pullback.fst N.u N'.u ≫ N.u) y
      rw [pullback.condition]
      exact kills_comp t Λ f _ hN'
    · exact kills_comp t Λ f _ (hN y hy)

theorem exists_nbhd_of_constLocally
    (hfin : Finite (SmallEtaleCohomology (fib t f) (const _ Λ) 0)) (h : ConstLocally t f a Λ) :
    ∃ N : EtNbhd a, ∀ x, ∃ c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ Λ) 0,
      pullbackH (fibMap t f N.u) Λ 0 x = pullbackH (pullback.snd (N.u ≫ f) t) Λ 0 c₀ := by
  classical
  have := Fintype.ofFinite (SmallEtaleCohomology (fib t f) (const _ Λ) 0)
  suffices H : ∀ s : Finset (SmallEtaleCohomology (fib t f) (const _ Λ) 0),
      ∃ N : EtNbhd a, ∀ x ∈ s, KillsConst t Λ f N.u x by
    obtain ⟨N, hN⟩ := H Finset.univ
    exact ⟨N, fun x ↦ hN x (Finset.mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨EtNbhd.id a, by simp⟩
  | insert x s _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := exists_killsConst t a Λ f h x
    refine ⟨N.prod a N', fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · change KillsConst t Λ f (pullback.fst N.u N'.u ≫ N.u) y
      rw [pullback.condition]
      exact killsConst_comp t Λ f _ hN'
    · exact killsConst_comp t Λ f _ (hN y hy)

end Assembly

section E2

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
  (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
  {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
  {X : Scheme.{0}} (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
  [QuasiCompact c] [QuasiSeparated c]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
  (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
  (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
  (hK : IsAlgOver (baseK t).hom)

include hA hℓ ha₁ ha₂ hK

end E2

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures WeilConjectures.Etale in

/-- An étale neighbourhood that kills fibre cohomology in positive degrees -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) {A : Type} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [IsNoetherianRing A]
    (hA : HasFiniteTypeModel A) (hℓ : IsUnit (ℓ : A))
    {K : Type} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (.of A))
    {X : Scheme.{0}} [IsAffine X] (c : X ⟶ Spec (.of (Polynomial A))) [AlgebraicGeometry.Etale c]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ X)
    (ha₁ : IsClosed ({(a ≫ c) default} : Set (Spec (.of (Polynomial A)))))
    (ha₂ : (a ≫ c ≫ piA1 A) default = IsLocalRing.closedPoint A)
    (hK : IsAlgOver (baseK t).hom) (S : Finset ℕ) (hS : ∀ v ∈ S, 0 < v) :
    ∃ N : EtNbhd a,
      (∀ v ∈ S, ∀ x, pullbackH (fibMap t (c ≫ piA1 A) N.u) (Lam.{0} ℓ ν) v x = 0) ∧
      ∀ x, ∃ c₀ : SmallEtaleCohomology (Spec (.of K)) (const _ (Lam.{0} ℓ ν)) 0,
        pullbackH (fibMap t (c ≫ piA1 A) N.u) (Lam.{0} ℓ ν) 0 x =
          pullbackH (pullback.snd (N.u ≫ c ≫ piA1 A) t) (Lam.{0} ℓ ν) 0 c₀ := by
  classical

  have hfin : ∀ v,
      Finite (SmallEtaleCohomology (fib t (c ≫ piA1 A)) (const _ (Lam.{0} ℓ ν)) v) := by
    intro v
    have := WeilConjectures.TraceFormula.Finiteness.smoothOfRelativeDimension_SpecMap_C A
    have : SmoothOfRelativeDimension 1 (c ≫ piA1 A) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (c ≫ piA1 A))
    have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} 1) :=
      smoothOfRelativeDimension_isStableUnderBaseChange 1
    have : SmoothOfRelativeDimension 1 (pullback.snd (c ≫ piA1 A) t) :=
      hbc.of_isPullback (IsPullback.of_hasPullback (c ≫ piA1 A) t) inferInstance
    have : IsAffine (fib t (c ≫ piA1 A)) := inferInstance
    have hℓK : (ℓ : K) ≠ 0 := by
      rw [← map_natCast (baseK t).hom]
      exact (hℓ.map (baseK t).hom).ne_zero
    have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    have hcard : ((Nat.card (ZMod (ℓ ^ (ν + 1))) : ℕ) : K) ≠ 0 := by
      rw [Nat.card_zmod]
      push_cast
      exact pow_ne_zero _ hℓK
    exact WeilConjectures.Etale.finite_H_const_fibre_smooth_affine_curve
      (pullback.snd (c ≫ piA1 A) t) (ZMod (ℓ ^ (ν + 1))) hcard v

  have hpos : ∀ v, 0 < v → ∃ N : EtNbhd a,
      ∀ x, pullbackH (fibMap t (c ≫ piA1 A) N.u) (Lam.{0} ℓ ν) v x = 0 := fun v hv =>
    exists_nbhd_of_diesLocally t a _ (c ≫ piA1 A) v (hfin v)
      (WeilConjectures.PoincareDuality.AcycLocal.E2_prime_pos ℓ ν hA hℓ t c a ha₁ ha₂ hK v hv)
  obtain ⟨N₀, hN₀⟩ := exists_nbhd_of_constLocally t a _ (c ≫ piA1 A) (hfin 0)
    (WeilConjectures.PoincareDuality.AcycLocal.E2_prime_zero ℓ ν hA hℓ t c a ha₁ ha₂ hK)

  induction S using Finset.induction_on with
  | empty => exact ⟨N₀, by simp, hN₀⟩
  | insert v S _ ih =>
    obtain ⟨N, hN, hN0⟩ := ih (fun w hw => hS w (Finset.mem_insert_of_mem hw))
    obtain ⟨N', hN'⟩ := hpos v (hS v (Finset.mem_insert_self v S))
    refine ⟨N.prod a N', fun w hw x => ?_, fun x => ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · change Kills t _ (c ≫ piA1 A) w (pullback.fst N.u N'.u ≫ N.u) x
        rw [pullback.condition]
        exact kills_comp t _ (c ≫ piA1 A) _ (hN' x)
      · exact kills_comp t _ (c ≫ piA1 A) _ (hN w hw x)
    · exact killsConst_comp t _ (c ≫ piA1 A) _ (hN0 x)
end

end
