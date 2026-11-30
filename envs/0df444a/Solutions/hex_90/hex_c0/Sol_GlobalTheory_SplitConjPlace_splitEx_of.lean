-- Prove2me | solution 1 for GlobalTheory.SplitConjPlace.splitEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:23.036737+00:00
-- url     : https://prove2.me/submissions/67ab7bd0-3dfe-447a-8cbd-d04abb517f0f

import Mathlib
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Theorems.hex_db.hex_8d.Thm_GlobalTheory_SplitConjPlace_cO_algebraMap
import Theorems.hex_9f.hex_d3.Thm_GlobalTheory_SplitConjPlace_mem_conjPlE
import Theorems.hex_52.hex_7c.Thm_GlobalTheory_SplitConjPlace_eq_or_eq_conjPlE
import Theorems.hex_24.hex_bf.Thm_GlobalTheory_SplitConjPlace_mem_conj_w
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
import Theorems.hex_b0.hex_31.Thm_ReciprocityTheory_Aut_adic_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open GlobalTheory GlobalTheory.SplitConjPlace
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
namespace GlobalTheory.SplitConjPlace
theorem _root_.solution (hstar : ∀ x : D.host.E, D.host.conj x = IsCMField.complexConj D.host.E x)
    (hsplit : ∀ v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)),
      (∃ w w' : PlE D.host, w ≠ w' ∧
        w.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E)) = v₀.asIdeal ∧
        w'.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E)) = v₀.asIdeal) →
      ∃ s : SplitPlace D.host.E, s.v = v₀) :
    SplitEx D := by
  intro v hv

  have hconj : ∀ w : PlE D.host, (∀ x, x ∈ v.asIdeal ↔ cO x ∈ w.asIdeal) → IsConjPl D.host v w := by
    intro w hw x y hxy
    have : y = cO x := by
      apply RingOfIntegers.ext
      rw [hxy, hstar, IsCMField.coe_ringOfIntegersComplexConj]
    rw [this]; exact hw x

  obtain ⟨x0, hx0, hx0'⟩ := hv
  have hc0 : cO x0 ∉ v.asIdeal := hx0' (cO x0) (by rw [hstar, IsCMField.coe_ringOfIntegersComplexConj])
  have hne : v ≠ conjPlE v := by
    intro h
    apply hc0
    have : x0 ∈ (conjPlE v).asIdeal := by rw [← h]; exact hx0
    exact this

  let v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) :=
    { asIdeal := v.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E))
      isPrime := Ideal.comap_isPrime _ _
      ne_bot := by
        obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
        exact Ideal.comap_ne_bot_of_integral_mem hy0 hy (Algebra.IsIntegral.isIntegral y) }
  have hover' : (conjPlE v).asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E)) =
      v₀.asIdeal := by
    ext a
    show cO (algebraMap _ _ a) ∈ v.asIdeal ↔ algebraMap _ _ a ∈ v.asIdeal
    rw [cO_algebraMap]
  obtain ⟨s, hs⟩ := hsplit v₀ ⟨v, conjPlE v, hne, rfl, hover'⟩
  have hsw : s.w.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E)) =
      v.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield D.host.E)) (𝓞 D.host.E)) := by
    rw [s.w_under, hs]

  obtain ⟨π, hπ⟩ := s.v.valuation_exists_uniformizer (maximalRealSubfield D.host.E)
  have hu : Formalism.AUTREP.IsUnif D.host.E s.v (algebraMap (maximalRealSubfield D.host.E) (s.v.adicCompletion _) π) := by
    unfold Formalism.AUTREP.IsUnif
    rw [adic_valued_algebraMap s.v π, hπ]
  rcases eq_or_eq_conjPlE v s.w hsw with h | h
  ·
    refine ⟨conjSP s, algebraMap (maximalRealSubfield D.host.E) (s.v.adicCompletion _) π, ?_, hu⟩
    apply hconj
    intro x
    rw [mem_conj_w, cO_cO, h]
  · refine ⟨s, algebraMap (maximalRealSubfield D.host.E) (s.v.adicCompletion _) π, ?_, hu⟩
    apply hconj
    intro x
    rw [h, mem_conjPlE, cO_cO]
end GlobalTheory.SplitConjPlace
