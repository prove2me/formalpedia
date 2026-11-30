-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.cminor_tensE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:15.826244+00:00
-- url     : https://prove2.me/submissions/d1ca3b4f-a0e9-484d-ae14-6f5b174d3710

import Mathlib
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
import Definitions.hex_1c.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeRankOne
import Theorems.hex_a4.hex_c9.Thm_GlobalTheory_CompanionTheory_RgExhHecke_capEntry_tensE_apply
import Theorems.hex_86.hex_f6.Thm_GlobalTheory_CompanionTheory_RgExhHecke_cminor_zero
import Theorems.hex_31.hex_17.Thm_GlobalTheory_CompanionTheory_RgExhHecke_key_identity
import Theorems.hex_b1.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_cminor_succ_col


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL ReciprocityTheory.ChartRestriction.DS.Lap.Capelli CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgExhHecke
theorem _root_.solution (X : GMod n) (q : ℕ) : ∀ (R C : Fin (q + 1) → Fin n) (x : ℂ)
    (f : Fin n → X.V) (d : Fin n),
    cminor (tensE X) R C x f d = cminor X.E R C x (f d) +
      ∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if d = R i then
        ((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ))) •
          cminor X.E (R ∘ i.succAbove) (C ∘ j.succAbove) (x - 1) (f (C j)) else 0 := by
  induction q with
  | zero =>
    intro R C x f d
    rw [cminor_succ_col, cminor_succ_col X.E]
    simp [cminor_zero, capEntry_tensE_apply, Module.End.mul_apply, LinearMap.sum_apply]
  | succ q ih =>
    intro R C x f d
    have hL : cminor (tensE X) R C x f d =
        ∑ i : Fin (q + 2), ((-1 : ℂ) ^ (i : ℕ)) •
          (capEntry X.E x (R i) (C 0) (cminor (tensE X) (R ∘ i.succAbove) (C ∘ Fin.succ) (x - 1) f d) +
            if d = R i then cminor (tensE X) (R ∘ i.succAbove) (C ∘ Fin.succ) (x - 1) f (C 0) else 0) := by
      rw [cminor_succ_col]
      simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
        Module.End.mul_apply, capEntry_tensE_apply]
    have hR := key_identity X.E R C x f d
    have hsplit : ∀ i : Fin (q + 2), (∑ j : Fin (q + 2), if d = R i then
          ((-1 : ℂ) ^ ((i : ℕ) + (j : ℕ))) •
            cminor X.E (R ∘ i.succAbove) (C ∘ j.succAbove) (x - 1) (f (C j)) else 0) =
        ((-1 : ℂ) ^ (i : ℕ)) • (if d = R i then
          cminor X.E (R ∘ i.succAbove) (C ∘ Fin.succ) (x - 1) (f (C 0)) else 0) +
        ∑ l : Fin (q + 1), if d = R i then
          ((-1 : ℂ) ^ ((i : ℕ) + ((l.succ : Fin (q + 2)) : ℕ))) •
            cminor X.E (R ∘ i.succAbove) (C ∘ l.succ.succAbove) (x - 1) (f (C l.succ)) else 0 := by
      intro i
      rw [Fin.sum_univ_succ]
      by_cases h : d = R i
      · simp [h, Fin.succAbove_zero]
      · simp [h]
    rw [hL]
    simp only [hsplit, Finset.sum_add_distrib]
    rw [← hR, cminor_succ_col X.E R C x]
    have hit : ∀ (p : Prop) [Decidable p] (a b : X.V),
        (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
      intro p _ a b
      split_ifs <;> simp
    simp only [ih, hit, map_add, smul_add, Finset.sum_add_distrib, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply]
    simp only [dbl, Function.comp_apply]
    abel
end GlobalTheory.CompanionTheory.RgExhHecke
