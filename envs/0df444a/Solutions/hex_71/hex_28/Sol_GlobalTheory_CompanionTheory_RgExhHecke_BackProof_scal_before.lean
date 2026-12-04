-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.scal_before
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:01:30.079561+00:00
-- url     : https://prove2.me/submissions/7bc01b46-d1c4-461b-8336-87f9e81185bf

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_a0.hex_60.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_one
import Theorems.hex_b8.hex_9a.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_sub
import Theorems.hex_85.hex_c7.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_smul
import Theorems.hex_60.hex_b0.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_pow
import Theorems.hex_38.hex_18.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_qdet
import Theorems.hex_d4.hex_dc.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_kill
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_cn_def
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_eig
import Theorems.hex_d1.hex_97.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_om_scalar
import Theorems.hex_5b.hex_ae.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_central
import Theorems.hex_16.hex_33.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_commute_om_compLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {n : ℕ} {X : GMod n} {χ : Fin n → ℂ} {s : Fin n}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution (hQ : QdetTens) (hC : CayleyHam) (hV : NonVan) (hX : HasChar X χ)
    (hfree : ∀ r, χ r ≠ χ s + 1) (hS : ScalChar (step X (χ s)) (χ + Pi.single s 1)) : ScalChar X χ := by
  intro Y
  rw [sub_eq_zero.symm]
  set N := qdet X.E (Y + ((n : ℂ) - 1) / 2) - capP χ Y • (1 : Module.End ℂ X.V) with hN
  by_contra hne
  have hc := central X N _ _ hN
  have stab : ∀ a b, ∀ x ∈ LinearMap.range N, X.E a b x ∈ LinearMap.range N := by
    rintro a b _ ⟨y, rfl⟩
    exact ⟨X.E a b y, LinearMap.congr_fun (hc a b).eq y⟩
  set X' := X.sub (LinearMap.range N) stab with hX'
  have res : ∀ a b, IsRes (LinearMap.range N) (X.E a b) (X'.E a b) := fun a b _ => rfl
  have char' : HasChar X' χ := by
    obtain ⟨k, hk⟩ := hX
    refine ⟨k, fun Y' => LinearMap.ext fun z => Subtype.ext ?_⟩
    have r := ((isRes_qdet _ X'.E res (Y' + ((n : ℂ) - 1) / 2)).sub (isRes_one.smul (capP χ Y'))).pow k z
    rw [hk Y'] at r
    exact r
  have nt : Nontrivial X'.V := by
    refine (Submodule.nontrivial_iff_ne_bot).2 fun h0 => hne ?_
    exact LinearMap.range_eq_bot.1 h0
  have hv := hV n X' χ s char' nt hfree
  obtain ⟨f', hf', hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  let c : X'.V →ₗ[ℂ] X.V := (LinearMap.range N).subtype
  let J : (Fin n → X'.V) →ₗ[ℂ] (Fin n → X.V) := c.compLeft (Fin n)
  have hJinj : Function.Injective J := fun u v h => funext fun i => Subtype.ext (congrFun h i)
  have hJom : ∀ g, J (om X' g) = om X (J g) := by
    intro g
    funext b
    exact map_sum c (fun a => X'.E a b (g a)) univ
  have hJpow : ∀ (k : ℕ) g, J (((om X' - (χ s - cn n) • (1 : Module.End ℂ (Fin n → X'.V))) ^ k) g) =
      ((om X - (χ s - cn n) • (1 : Module.End ℂ (Fin n → X.V))) ^ k) (J g) := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      congr 1
      simp [hJom]
  have hfS : J f' ∈ stepSub X (χ s) := by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hf'
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
    have hk' : ((om X' - (χ s - cn n) • (1 : Module.End ℂ (Fin n → X'.V))) ^ k) f' = 0 := hk
    have := hJpow k f'
    rw [hk', map_zero] at this
    exact this.symm
  have hmem : ∀ i, ∃ y, N y = c (f' i) := fun i => (show LinearMap.range N from f' i).2
  choose y hy using hmem
  have hfy : J f' = N.compLeft (Fin n) y := by
    funext i
    exact (hy i).symm
  obtain ⟨K, hK⟩ := hC n X χ hX
  have hz := kill (om X) (N.compLeft (Fin n))
    ((List.ofFn fun t : Fin n => (Polynomial.X - C (χ t - cn n) : ℂ[X])).prod ^ K) ?_ ?_
    (commute_om_compLeft X N hc) (χ s - cn n) ?_ (J f') hfS y hfy
  · exact hf0 (hJinj (by simpa using hz))
  · refine pow_ne_zero _ (List.prod_ne_zero ?_)
    intro h0
    simp only [List.mem_ofFn] at h0
    obtain ⟨t, ht⟩ := h0
    exact X_sub_C_ne_zero _ ht
  · rw [map_pow, map_list_prod, List.map_ofFn]
    have e : ∀ t : Fin n, aeval (om X) (Polynomial.X - C (χ t - cn n)) =
        om X - (χ t - cn n) • (1 : Module.End ℂ (Fin n → X.V)) := by
      intro t
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Function.comp_def, e]
    exact hK
  · intro f hf
    funext i
    have := eig hQ hS f hf (om_scalar hQ hS hfree f hf) i Y
    rw [cn_def] at this
    simp [hN, this]
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
