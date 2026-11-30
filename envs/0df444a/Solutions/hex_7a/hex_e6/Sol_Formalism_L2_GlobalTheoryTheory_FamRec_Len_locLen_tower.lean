-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.locLen_tower
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:26:15.308571+00:00
-- url     : https://prove2.me/submissions/a8a72e34-5742-4b34-8fef-c72077de571c

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len

theorem aux_exact_len {R : Type*} [CommRing R] (S : Submonoid R) {V : Type*} [AddCommGroup V] [Module R V]
    (A B C : Submodule R V) (hCB : C ≤ B) (hBA : B ≤ A) :
    Module.length (Localization S) (LocalizedModule S (A ⧸ C.comap A.subtype)) =
      Module.length (Localization S) (LocalizedModule S (B ⧸ C.comap B.subtype)) +
      Module.length (Localization S) (LocalizedModule S (A ⧸ B.comap A.subtype)) := by
  let f : (B ⧸ C.comap B.subtype) →ₗ[R] (A ⧸ C.comap A.subtype) :=
    Submodule.mapQ (C.comap B.subtype) (C.comap A.subtype) (Submodule.inclusion hBA) (fun x hx => hx)
  let g : (A ⧸ C.comap A.subtype) →ₗ[R] (A ⧸ B.comap A.subtype) :=
    Submodule.mapQ (C.comap A.subtype) (B.comap A.subtype) LinearMap.id (fun x hx => hCB hx)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H b =>
      have hx' : (Submodule.Quotient.mk (Submodule.inclusion hBA b) : A ⧸ C.comap A.subtype) = 0 := hx
      rw [Submodule.Quotient.mk_eq_zero] at hx' ⊢
      exact hx'
  have hg : Function.Surjective g := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H a => exact ⟨Submodule.Quotient.mk a, rfl⟩
  have hex : Function.Exact f g := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H a =>
      constructor
      · intro h
        have h' : (Submodule.Quotient.mk a : A ⧸ B.comap A.subtype) = 0 := h
        rw [Submodule.Quotient.mk_eq_zero] at h'
        exact ⟨Submodule.Quotient.mk ⟨(a : V), h'⟩, rfl⟩
      · rintro ⟨z, hz⟩
        rw [← hz]
        induction z using Submodule.Quotient.induction_on with
        | H b =>
          show (Submodule.Quotient.mk (Submodule.inclusion hBA b) : A ⧸ B.comap A.subtype) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact b.2
  exact Module.length_eq_add_of_exact (LocalizedModule.map S f) (LocalizedModule.map S g)
    (LocalizedModule.map_injective S f hf) (LocalizedModule.map_surjective S g hg)
    (LocalizedModule.map_exact S f g hex)

section
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]

theorem aux_zero (w : slopeLatticeData.FinPl K) (A B : Submodule (𝓞 K) V)
    (h : ∀ a ∈ A, ∃ s : 𝓞 K, s ∉ w.1 ∧ s • a ∈ B) : slopeLatticeData.lenAt w A B = 0 := by
  have := w.2.isPrime
  unfold slopeLatticeData.lenAt
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  induction m using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨s, hs, hsa⟩ := h a.1 a.2
    refine ⟨s, hs, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hsa

theorem aux_tower (w : slopeLatticeData.FinPl K) (A B C : Submodule (𝓞 K) V) (hCB : C ≤ B) (hBA : B ≤ A) :
    slopeLatticeData.lenAt w A C = slopeLatticeData.lenAt w B C + slopeLatticeData.lenAt w A B := by
  have := w.2.isPrime
  unfold slopeLatticeData.lenAt
  exact aux_exact_len w.1.primeCompl A B C hCB hBA

theorem aux_good_one (w : slopeLatticeData.FinPl K) : Good V w 1 0 := by
  refine ⟨by rw [Ideal.one_eq_top]; exact top_ne_bot, fun Y _ _ => ?_⟩
  rw [Nat.mul_zero, Nat.cast_zero]
  refine aux_zero w _ _ (fun a ha => ⟨1, ?_, ?_⟩)
  · have := w.2.isPrime
    exact fun h => this.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · simpa using ha

theorem aux_good_ne (w a : slopeLatticeData.FinPl K) (h : a ≠ w) : Good V w a.1 0 := by
  refine ⟨Ring.ne_bot_of_isMaximal_of_not_isField a.2 (RingOfIntegers.not_isField K), fun Y _ _ => ?_⟩
  rw [Nat.mul_zero, Nat.cast_zero]
  have hnle : ¬ a.1 ≤ w.1 := by
    intro hle
    apply h
    exact Subtype.ext (a.2.eq_of_le w.2.ne_top hle)
  obtain ⟨s, hsa, hsw⟩ := Set.not_subset.mp hnle
  exact aux_zero w _ _ (fun y hy => ⟨s, hsw, Submodule.smul_mem_smul hsa hy⟩)

theorem aux_good_mul (w : slopeLatticeData.FinPl K) {J J' : Ideal (𝓞 K)} {c c' : ℕ} (h : Good V w J c) (h' : Good V w J' c') :
    Good V w (J * J') (c + c') := by
  refine ⟨mul_ne_zero h.1 h'.1, fun Y hY hspan => ?_⟩
  have hfg : (J' • Y).FG := Submodule.FG.smul (IsNoetherian.noetherian J') hY
  have hsp : Submodule.span K ((J' • Y : Submodule (𝓞 K) V) : Set V) = ⊤ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h'.1
    have hxK : (algebraMap (𝓞 K) K x) ≠ 0 := fun e => hx0 (RingOfIntegers.coe_injective (by rw [map_zero]; exact e))
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    intro y hy
    have h1 : x • y ∈ J' • Y := Submodule.smul_mem_smul hx hy
    have h2 : (algebraMap (𝓞 K) K x)⁻¹ • (x • y) = y := by
      rw [← algebraMap_smul K x y, inv_smul_smul₀ hxK]
    rw [← h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  have e : (J * J') • Y = J • (J' • Y) := Submodule.mul_smul J J' Y
  rw [e, aux_tower w Y (J' • Y) (J • (J' • Y)) Submodule.smul_le_right Submodule.smul_le_right,
    h.2 _ hfg hsp, h'.2 _ hY hspan, Nat.mul_add, Nat.cast_add]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
theorem _root_.solution (w : Ideal R) [w.IsPrime] (A B C : Submodule R V) (hCB : C ≤ B) (hBA : B ≤ A) :
    slopeLatticeData.locLen w (A ⧸ C.comap A.subtype) =
      slopeLatticeData.locLen w (B ⧸ C.comap B.subtype) + slopeLatticeData.locLen w (A ⧸ B.comap A.subtype)  := by
  unfold slopeLatticeData.locLen
  first
    | exact aux_exact_len w.primeCompl A B C hCB hBA
    | (rw [aux_exact_len w.primeCompl A B C hCB hBA])

