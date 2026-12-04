-- Prove2me | solution 1 for Formalism.L2.Col.InertOff.ne_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:49.350693+00:00
-- url     : https://prove2.me/submissions/1f81e4e4-ea49-4bec-a65f-6487670c9d53

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
namespace InertOff
theorem _root_.solution {S0 S1 : Set (HeightOneSpectrum (𝓞 E))} (P : InertOff S0) (Q : SplitOff S1) :
    P.1 ≠ Q.1 ∧ P.1 ≠ conjPrime₂ Q.1 := by
  have hcc : ∀ R : HeightOneSpectrum (𝓞 E), conjPrime₂ (conjPrime₂ R) = R := fun R => by
    apply HeightOneSpectrum.ext
    ext x
    show cO E (cO E x) ∈ R.asIdeal ↔ x ∈ R.asIdeal
    rw [cO_cO]
  have hceq : ∀ R : HeightOneSpectrum (𝓞 E), conjIdeal (K := E) R.asIdeal = (conjPrime₂ R).asIdeal := by
    intro R
    apply le_antisymm
    · refine (Ideal.span_le).2 ?_
      rintro r ⟨s, hs, hrs⟩
      have hr : r = cO E s := by
        apply IsFractionRing.injective (𝓞 E) E
        rw [hrs]
        rfl
      show cO E r ∈ R.asIdeal
      rw [hr, cO_cO]
      exact hs
    · intro a ha
      refine Ideal.subset_span ⟨cO E a, ha, ?_⟩
      show algebraMap (𝓞 E) E a = algebraMap (𝓞 E) E (cO E (cO E a))
      rw [cO_cO]
  have hQ : conjPrime₂ Q.1 ≠ Q.1 := fun h => Q.2.1 (by rw [hceq, h])
  constructor
  · intro e
    apply hQ
    rw [← e]
    exact P.2.1
  · intro e
    apply hQ
    calc conjPrime₂ Q.1 = P.1 := e.symm
      _ = conjPrime₂ P.1 := P.2.1.symm
      _ = conjPrime₂ (conjPrime₂ Q.1) := by rw [← e]
      _ = Q.1 := hcc _
end InertOff
end Formalism.L2.Col
