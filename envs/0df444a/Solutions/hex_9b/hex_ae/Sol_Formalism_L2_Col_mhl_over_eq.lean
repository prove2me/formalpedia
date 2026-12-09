-- Prove2me | solution 1 for Formalism.L2.Col.mhl_over_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:38:01.936157+00:00
-- url     : https://prove2.me/submissions/a05440c4-20cc-4955-b499-fd444ec8887a

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (hov : IsOver v Pb) :
    ∀ Q : Pl E, IsOver v Q → Q = Pb ∨ Q = conjPrime₂ Pb := by
  intro Q hQ
  by_contra hne
  push_neg at hne
  have h1 : ¬ Q.asIdeal ≤ Pb.asIdeal := fun h => hne.1 (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le Pb.isPrime.ne_top h))
  have h2 : ¬ Q.asIdeal ≤ (conjPrime₂ Pb).asIdeal := fun h =>
    hne.2 (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le (conjPrime₂ Pb).isPrime.ne_top h))
  obtain ⟨a, haQ, ha⟩ : ∃ a ∈ Q.asIdeal, a ∉ Pb.asIdeal ∧ a ∉ (conjPrime₂ Pb).asIdeal := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Q.asIdeal : Set (𝓞 E)) ⊆ (Pb.asIdeal : Set (𝓞 E)) ∪ ((conjPrime₂ Pb).asIdeal : Set (𝓞 E)) := by
      intro x hx
      by_cases h : x ∈ Pb.asIdeal
      · exact Or.inl h
      · exact Or.inr (hcon x hx h)
    rcases Ideal.subset_union.1 hsub with h | h
    · exact h1 h
    · exact h2 h

  have hfix : star (algebraMap (𝓞 E) E (a * cO E a)) = algebraMap (𝓞 E) E (a * cO E a) := by
    rw [map_mul, algebraMap_cO, star_mul', star_star, mul_comm]
  obtain ⟨f, hf⟩ := (hc.fixed _).1 hfix
  have hfint : IsIntegral ℤ f := by
    have h := RingOfIntegers.isIntegral_coe (a * cO E a)
    rw [← hf] at h
    exact (isIntegral_algebraMap_iff (algebraMap F E).injective).1 h
  let b : 𝓞 F := ⟨f, hfint⟩
  have hb : algebraMap (𝓞 F) (𝓞 E) b = a * cO E a := by
    apply RingOfIntegers.ext
    have e : ((a * cO E a : 𝓞 E) : E) = algebraMap F E f := hf.symm
    rw [e]
    rfl
  have hbQ : b ∈ v.asIdeal := by
    rw [hQ, Ideal.mem_comap, hb]
    exact Ideal.mul_mem_right _ _ haQ
  have hbP : a * cO E a ∈ Pb.asIdeal := by
    rw [← hb]
    rw [hov] at hbQ
    exact hbQ
  rcases Pb.isPrime.mem_or_mem hbP with h | h
  · exact ha.1 h
  · exact ha.2 ((mem_conjP Pb a).2 h)
end Formalism.L2.Col
