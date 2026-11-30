-- Prove2me | solution 1 for GlobalTheory.LocDec.isIntegral_iff_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:12:51.81714+00:00
-- url     : https://prove2.me/submissions/2877ea64-d325-4a79-9377-3ec767ac912a

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocDec
open Polynomial
namespace GlobalTheory.LocDec
theorem _root_.solution (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    letI : NontriviallyNormedField (w.adicCompletion E) := Valued.toNontriviallyNormedField _ _
    letI : NormedField (Kbar w) := spectralNorm.normedField (w.adicCompletion E) (Kbar w)
    ∀ y : Kbar w, IsIntegral (w.adicCompletionIntegers E) y ↔ ‖y‖ ≤ 1 := by
  letI : NontriviallyNormedField (w.adicCompletion E) := Valued.toNontriviallyNormedField _ _
  letI : NormedField (Kbar w) := spectralNorm.normedField (w.adicCompletion E) (Kbar w)
  intro y
  let K := w.adicCompletion E
  let O := w.adicCompletionIntegers E
  have hO : ∀ x : K, ‖x‖ ≤ 1 ↔ x ∈ O := fun x => by
    rw [Valued.toNormedField.norm_le_one_iff]; rfl
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hn : ‖y‖ = spectralValue (minpoly K y) := rfl
  rw [hn, spectralValue_le_one_iff (minpoly.monic hy)]
  constructor
  · intro hi n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hi, Polynomial.coeff_map, hO]
    exact ((minpoly O y).coeff n).2
  · intro hc
    have hl : minpoly K y ∈ Polynomial.lifts (algebraMap O K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).1 (hc n)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hy)
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hq]
    exact minpoly.aeval K y
end GlobalTheory.LocDec
