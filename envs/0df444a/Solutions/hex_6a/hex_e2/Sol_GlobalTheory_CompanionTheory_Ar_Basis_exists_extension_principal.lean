-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.exists_extension_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:11:23.989296+00:00
-- url     : https://prove2.me/submissions/90671000-5f82-4f64-93c0-d635712cbd68

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
import Theorems.hex_61.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Basis_span_of_root
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_UnRep_exists_pow_eq_span_singleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {ι : Type} [Fintype ι] (L : Type) [Field L] [NumberField L]
    (J : ι → Ideal (𝓞 L)) (hJ : ∀ i, J i ≠ ⊥) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (y : ι → 𝓞 L'),
      ∀ i, y i ≠ 0 ∧ (J i).map (algebraMap (𝓞 L) (𝓞 L')) = Ideal.span {y i} := by
  classical
  choose h c hh hc using fun i => GlobalTheory.UnRep.exists_pow_eq_span_singleton L (J i) (hJ i)
  let q : ι → Polynomial L := fun i => Polynomial.X ^ h i - Polynomial.C (c i : L)
  let p : Polynomial L := ∏ i, q i
  have hq0 : ∀ i, q i ≠ 0 := fun i => Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (hh i)) _
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hq0 i
  haveI : FiniteDimensional ℚ p.SplittingField := FiniteDimensional.trans ℚ L p.SplittingField
  haveI : NumberField p.SplittingField := NumberField.mk
  have hroot : ∀ i, ∃ z : p.SplittingField, z ^ h i = algebraMap L p.SplittingField (c i : L) := by
    intro i
    have hdvd : (q i).map (algebraMap L p.SplittingField) ∣ p.map (algebraMap L p.SplittingField) :=
      Polynomial.map_dvd _ (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have hsp := (Polynomial.SplittingField.splits p).of_dvd
      (Polynomial.map_ne_zero hp0) hdvd
    have hdeg : (q i).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero (hh i))]
      exact_mod_cast hh i
    obtain ⟨z, hz⟩ := hsp.exists_eval_eq_zero (by rwa [Polynomial.degree_map])
    exact ⟨z, by simpa [q, sub_eq_zero] using hz⟩
  choose z hz using hroot
  choose y hy using fun i => span_of_root L p.SplittingField (J i) (hJ i) (h i) (hh i) (c i) (hc i)
    (z i) (hz i)
  exact ⟨p.SplittingField, inferInstance, inferInstance, inferInstance, y, hy⟩
end GlobalTheory.CompanionTheory.Ar.Basis
