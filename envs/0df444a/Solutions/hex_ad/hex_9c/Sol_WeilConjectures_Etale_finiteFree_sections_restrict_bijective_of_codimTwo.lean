-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFree_sections_restrict_bijective_of_codimTwo
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:06.232674+00:00
-- url     : https://prove2.me/submissions/0c9a6950-2afa-476c-bd62-58e0a7ccafe8

import Mathlib
import Theorems.hex_72.hex_52.Thm_WeilConjectures_Etale_spec_sections_restrict_bijective_of_codimTwo

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFree_sections_restrict_bijective_of_codimTwo`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace WeilConjectures.Etale.AL6210b

set_option backward.isDefEq.respectTransparency.types false

private abbrev Sec (R : Type u) [CommRing R] (U : Opens (PrimeSpectrum R)) : CommRingCat.{u} :=
  (Spec.structureSheaf R).obj.obj (op U)

private abbrev res (R : Type u) [CommRing R] {U V : Opens (PrimeSpectrum R)} (h : V ≤ U) :
    Sec R U →+* Sec R V :=
  ((Spec.structureSheaf R).obj.map (homOfLE h).op).hom

private theorem res_algebraMap (R : Type u) [CommRing R] {U V : Opens (PrimeSpectrum R)}
    (h : V ≤ U) (x : R) : res R h (algebraMap R (Sec R U) x) = algebraMap R (Sec R V) x :=
  congrArg (fun g ↦ g.hom x) (StructureSheaf.algebraMap_self_map R (op V) (op U) (homOfLE h).op)

private theorem res_res (R : Type u) [CommRing R] {U V W : Opens (PrimeSpectrum R)}
    (h : V ≤ U) (h' : W ≤ V) (s : Sec R U) : res R h' (res R h s) = res R (h'.trans h) s := by
  exact (congrArg (fun g ↦ (CommRingCat.Hom.hom g) s)
    ((Spec.structureSheaf R).obj.map_comp (homOfLE h).op (homOfLE h').op)).symm

private theorem isUnit_basicOpen (R : Type u) [CommRing R] (r : R) :
    IsUnit (algebraMap R (Sec R (PrimeSpectrum.basicOpen r)) r) := by
  have := StructureSheaf.IsLocalization.to_basicOpen R r
  exact IsLocalization.Away.algebraMap_isUnit r

private theorem isUnit_basicOpen_mul_left (R : Type u) [CommRing R] (r t : R) :
    IsUnit (algebraMap R (Sec R (PrimeSpectrum.basicOpen (r * t))) r) := by
  have h := isUnit_basicOpen R (r * t)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem isUnit_basicOpen_mul_right (R : Type u) [CommRing R] (r t : R) :
    IsUnit (algebraMap R (Sec R (PrimeSpectrum.basicOpen (r * t))) t) := by
  have h := isUnit_basicOpen R (r * t)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private theorem algebraMap_eq_iff (R : Type u) [CommRing R] (r x y : R) :
    algebraMap R (Sec R (PrimeSpectrum.basicOpen r)) x =
        algebraMap R (Sec R (PrimeSpectrum.basicOpen r)) y ↔
      ∃ N : ℕ, r ^ N * x = r ^ N * y := by
  have := StructureSheaf.IsLocalization.to_basicOpen R r
  rw [IsLocalization.eq_iff_exists (Submonoid.powers r)]
  constructor
  · rintro ⟨⟨_, N, rfl⟩, h⟩
    exact ⟨N, h⟩
  · rintro ⟨N, h⟩
    exact ⟨⟨r ^ N, N, rfl⟩, h⟩

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

private theorem repr_algebraMap_mul {ι : Type*} (b : Module.Basis ι A C) (a : A) (x : C)
    (k : ι) : b.repr (algebraMap A C a * x) k = a * b.repr x k := by
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem eq_zero_of_repr {ι : Type*} (b : Module.Basis ι A C) (x : C)
    (h : ∀ k, b.repr x k = 0) : x = 0 := by
  apply b.repr.injective
  ext k
  rw [h k, map_zero, Finsupp.coe_zero, Pi.zero_apply]

private theorem eq_zero_of_pow_mul_eq_zero [IsDomain A] {ι : Type*} (b : Module.Basis ι A C)
    {f : A} (hf : f ≠ 0) {m : ℕ} {x : C} (h : algebraMap A C f ^ m * x = 0) : x = 0 := by
  refine eq_zero_of_repr b x fun k ↦ ?_
  have hk : b.repr (algebraMap A C f ^ m * x) k = b.repr 0 k := congrArg (fun y ↦ b.repr y k) h
  rw [← map_pow, repr_algebraMap_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hk
  exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero m hf)

private theorem bot_mem [IsDomain A] (V : Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ V := by
  by_contra h
  have h2 := hV _ h
  rw [show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A).asIdeal = ⊥ from rfl, Ideal.height_bot] at h2
  exact absurd h2 (by decide)

private theorem basicOpen_le_comap (V : Opens (PrimeSpectrum A)) (f : A)
    (hf : PrimeSpectrum.basicOpen f ≤ V) :
    PrimeSpectrum.basicOpen (algebraMap A C f) ≤
      ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ (V : (Spec (.of A)).Opens) :
        Opens (PrimeSpectrum C)) := by
  intro x hx
  change PrimeSpectrum.comap (algebraMap A C) x ∈ V
  exact hf hx

private theorem algebraMap_bijective [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Module.Free A C] [Module.Finite A C] (V : Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    Function.Bijective (algebraMap C (Sec C
      ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ (V : (Spec (.of A)).Opens) :
        Opens (PrimeSpectrum C)))) := by
  classical
  set W : Opens (PrimeSpectrum C) :=
    (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ (V : (Spec (.of A)).Opens) with hWdef
  let b := Module.Free.chooseBasis A C

  let ι := {f : A // PrimeSpectrum.basicOpen f ≤ V}
  have hVcov : V ≤ ⨆ i : ι, PrimeSpectrum.basicOpen i.1 := by
    intro x hx
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfV⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hx
    exact Opens.mem_iSup.mpr ⟨⟨f, hfV⟩, hxf⟩
  have hDW : ∀ i : ι, PrimeSpectrum.basicOpen (algebraMap A C i.1) ≤ W :=
    fun i ↦ basicOpen_le_comap V i.1 i.2
  have hWcov : W ≤ ⨆ i : ι, PrimeSpectrum.basicOpen (algebraMap A C i.1) := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hVcov hx)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  constructor
  ·
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfV⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens (bot_mem V hV)
    have hf : f ≠ 0 := by
      intro h0
      apply hxf
      rw [h0]
      exact Ideal.zero_mem _
    have h1 := congrArg (res C (basicOpen_le_comap V f hfV)) hx
    rw [res_algebraMap, map_zero] at h1
    have := StructureSheaf.IsLocalization.to_basicOpen C (algebraMap A C f)
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A C f)) _ x).mp h1
    exact eq_zero_of_pow_mul_eq_zero b hf hm
  ·
    intro s
    have hsurj : ∀ i : ι, ∃ (c : C) (m : ℕ),
        res C (hDW i) s * algebraMap C _ (algebraMap A C i.1 ^ m) = algebraMap C _ c := by
      intro i
      have := StructureSheaf.IsLocalization.to_basicOpen C (algebraMap A C i.1)
      obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hc⟩ :=
        IsLocalization.surj (Submonoid.powers (algebraMap A C i.1)) (res C (hDW i) s)
      exact ⟨c, m, hc⟩
    choose c m hcm using hsurj

    let σ : ∀ k, ∀ i : ι, Sec A (PrimeSpectrum.basicOpen i.1) := fun k i ↦
      @IsLocalization.mk' A _ (Submonoid.powers i.1) _ _ _
        (StructureSheaf.IsLocalization.to_basicOpen A i.1) (b.repr (c i) k) ⟨i.1 ^ m i, m i, rfl⟩
    have hσ : ∀ k (i : ι), σ k i * algebraMap A _ (i.1 ^ m i) = algebraMap A _ (b.repr (c i) k) := by
      intro k i
      have := StructureSheaf.IsLocalization.to_basicOpen A i.1
      exact IsLocalization.mk'_spec _ _ _

    have hcross : ∀ i j : ι, ∃ N : ℕ,
        algebraMap A C (i.1 * j.1) ^ N * (algebraMap A C j.1 ^ m j * c i) =
          algebraMap A C (i.1 * j.1) ^ N * (algebraMap A C i.1 ^ m i * c j) := by
      intro i j
      rw [← algebraMap_eq_iff]
      have hle_i : PrimeSpectrum.basicOpen (algebraMap A C (i.1 * j.1)) ≤
          PrimeSpectrum.basicOpen (algebraMap A C i.1) := by
        rw [map_mul, PrimeSpectrum.basicOpen_mul]; exact inf_le_left
      have hle_j : PrimeSpectrum.basicOpen (algebraMap A C (i.1 * j.1)) ≤
          PrimeSpectrum.basicOpen (algebraMap A C j.1) := by
        rw [map_mul, PrimeSpectrum.basicOpen_mul]; exact inf_le_right
      have ei := congrArg (res C hle_i) (hcm i)
      have ej := congrArg (res C hle_j) (hcm j)
      rw [map_mul (res C hle_i), res_res, res_algebraMap, res_algebraMap] at ei
      rw [map_mul (res C hle_j), res_res, res_algebraMap, res_algebraMap] at ej
      have hs : res C (hle_i.trans (hDW i)) s = res C (hle_j.trans (hDW j)) s := rfl
      rw [hs] at ei
      rw [map_mul (algebraMap C (Sec C (PrimeSpectrum.basicOpen (algebraMap A C (i.1 * j.1))))),
        map_mul (algebraMap C (Sec C (PrimeSpectrum.basicOpen (algebraMap A C (i.1 * j.1))))),
        ← ei, ← ej]
      ring

    have hcompat : ∀ k, TopCat.Presheaf.IsCompatible (Spec.structureSheaf A).obj
        (fun i : ι ↦ PrimeSpectrum.basicOpen i.1) (σ k) := by
      intro k i j
      refine TopCat.Sheaf.eq_of_locally_eq' (Spec.structureSheaf A) (fun _ : Unit ↦
        PrimeSpectrum.basicOpen (i.1 * j.1)) _
        (fun _ ↦ homOfLE (PrimeSpectrum.basicOpen_mul i.1 j.1).le)
        (fun x hx ↦ Opens.mem_iSup.mpr ⟨(), by rwa [PrimeSpectrum.basicOpen_mul]⟩) _ _ ?_
      intro _
      change res A _ (res A _ (σ k i)) = res A _ (res A _ (σ k j))
      rw [res_res, res_res]
      have ui := isUnit_basicOpen_mul_left A i.1 j.1
      have uj := isUnit_basicOpen_mul_right A i.1 j.1
      have hi' : PrimeSpectrum.basicOpen (i.1 * j.1) ≤ PrimeSpectrum.basicOpen i.1 := by
        rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
      have hj' : PrimeSpectrum.basicOpen (i.1 * j.1) ≤ PrimeSpectrum.basicOpen j.1 := by
        rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
      have ei := congrArg (res A hi') (hσ k i)
      have ej := congrArg (res A hj') (hσ k j)
      rw [map_mul, res_algebraMap, res_algebraMap] at ei ej
      obtain ⟨N, hN⟩ := hcross i j
      have hcoord : (i.1 * j.1) ^ N * (j.1 ^ m j * b.repr (c i) k) =
          (i.1 * j.1) ^ N * (i.1 ^ m i * b.repr (c j) k) := by
        have : b.repr (algebraMap A C (i.1 * j.1) ^ N * (algebraMap A C j.1 ^ m j * c i)) k =
            b.repr (algebraMap A C (i.1 * j.1) ^ N * (algebraMap A C i.1 ^ m i * c j)) k :=
          congrArg (fun y ↦ b.repr y k) hN
        simp only [← map_pow, repr_algebraMap_mul] at this
        exact this
      have hloc : algebraMap A (Sec A (PrimeSpectrum.basicOpen (i.1 * j.1)))
            (j.1 ^ m j * b.repr (c i) k) =
          algebraMap A (Sec A (PrimeSpectrum.basicOpen (i.1 * j.1)))
            (i.1 ^ m i * b.repr (c j) k) :=
        (algebraMap_eq_iff A _ _ _).mpr ⟨N, hcoord⟩
      rw [map_mul, map_mul, ← ei, ← ej] at hloc
      have upi := ui.pow (m i)
      have upj := uj.pow (m j)
      rw [← map_pow] at upi upj
      have h' : (res A hi' (σ k i) - res A hj' (σ k j)) *
          (algebraMap A (Sec A (PrimeSpectrum.basicOpen (i.1 * j.1))) (i.1 ^ m i) *
            algebraMap A (Sec A (PrimeSpectrum.basicOpen (i.1 * j.1))) (j.1 ^ m j)) = 0 := by
        linear_combination hloc
      exact sub_eq_zero.mp ((upi.mul upj).mul_left_eq_zero.mp h')

    have hglue : ∀ k, ∃ a : A, ∀ i : ι, res A i.2 (algebraMap A (Sec A V) a) = σ k i := by
      intro k
      obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' (Spec.structureSheaf A)
        (fun i : ι ↦ PrimeSpectrum.basicOpen i.1) V (fun i ↦ homOfLE i.2) hVcov (σ k) (hcompat k)
      obtain ⟨a, ha⟩ := (spec_sections_restrict_bijective_of_codimTwo A V hV).2.2 g
      refine ⟨a, fun i ↦ ?_⟩
      have hag : algebraMap A (Sec A V) a = g :=
        (res_algebraMap A (le_top : V ≤ ⊤) a).symm.trans ha
      rw [hag]
      exact hg i
    choose a ha using hglue

    refine ⟨∑ k, a k • b k, ?_⟩
    refine TopCat.Sheaf.eq_of_locally_eq' (Spec.structureSheaf C)
      (fun i : ι ↦ PrimeSpectrum.basicOpen (algebraMap A C i.1)) W (fun i ↦ homOfLE (hDW i))
      hWcov _ _ ?_
    intro i
    change res C (hDW i) (algebraMap C _ _) = res C (hDW i) s
    rw [res_algebraMap]
    have hk : ∀ k, ∃ N : ℕ, i.1 ^ N * (i.1 ^ m i * a k) = i.1 ^ N * b.repr (c i) k := by
      intro k
      rw [← algebraMap_eq_iff, map_mul, ← res_algebraMap A i.2 (a k), ha k i, ← hσ k i, mul_comm]
    choose N hN using hk
    let M := Finset.univ.sup N
    have hM : ∀ k, i.1 ^ M * (i.1 ^ m i * a k) = i.1 ^ M * b.repr (c i) k := by
      intro k
      have hle : N k ≤ M := Finset.le_sup (Finset.mem_univ k)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_assoc, hN k]
    have hC : algebraMap A C i.1 ^ M * (algebraMap A C i.1 ^ m i * ∑ k, a k • b k) =
        algebraMap A C i.1 ^ M * c i := by
      apply b.repr.injective
      ext k
      simp only [← map_pow, repr_algebraMap_mul, Module.Basis.repr_sum_self]
      exact hM k
    have hT := (algebraMap_eq_iff C (algebraMap A C i.1) _ _).mpr ⟨M, hC⟩
    rw [map_mul, ← hcm i, mul_comm (res C (hDW i) s)] at hT
    have u := (isUnit_basicOpen C (algebraMap A C i.1)).pow (m i)
    rw [← map_pow] at u
    exact u.mul_right_inj.mp hT

/-- Hartogs for a finite free algebra -/
theorem _root_.solution
    (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Module.Free A C] [Module.Finite A C]
    (V : Opens (PrimeSpectrum A)) (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    Function.Bijective ((Spec (.of C)).presheaf.map (homOfLE (show
      (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ (V : (Spec (.of A)).Opens) ≤ ⊤
        from le_top)).op) := by
  have h1 := algebraMap_bijective (A := A) (C := C) V hV
  have h2 : Function.Bijective (algebraMap C (Sec C ⊤)) :=
    StructureSheaf.algebraMap_obj_top_bijective (R := C)
  have h3 : ⇑(algebraMap C (Sec C ((Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ
      (V : (Spec (.of A)).Opens)))) = res C le_top ∘ algebraMap C (Sec C ⊤) :=
    funext fun x ↦ (res_algebraMap C le_top x).symm
  rw [h3] at h1
  exact (Function.Bijective.of_comp_iff _ h2).mp h1

end WeilConjectures.Etale.AL6210b
end

end
