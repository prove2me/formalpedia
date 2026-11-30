-- Prove2me | solution 1 for GlobalTheory.PicDiv.injective_of_finite_not_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:41:14.808747+00:00
-- url     : https://prove2.me/submissions/3bcae2cb-bb91-4768-8b6f-91248e5ecde2

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Theorems.hex_5a.hex_5d.Thm_GroundTheory_Arith_Toric_fg_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
namespace GlobalTheory.PicDiv
theorem _root_.solution (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] (y : B) (hfin : (Polynomial.aeval (R := k) y).Finite) (hB : ¬ IsField B) :
    Function.Injective (Polynomial.aeval (R := k) y) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hint : IsIntegral k y := (isAlgebraic_iff_isIntegral).mp ⟨p, hp0, hp⟩
  have hdeg : (minpoly k y).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
    exact Polynomial.natDegree_eq_of_degree_eq_some this
  obtain ⟨r, hr⟩ := (minpoly.natDegree_eq_one_iff).mp hdeg
  letI : Algebra k[X] B := (Polynomial.aeval y).toRingHom.toAlgebra
  haveI : Module.Finite k[X] B := hfin
  have hsmul : ∀ (q : k[X]) (b : B), q • b = (q.eval r) • b := by
    intro q b
    rw [Algebra.smul_def, Algebra.smul_def]
    change Polynomial.aeval y q * b = _
    rw [← hr, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def]
    rfl
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k[X]) (M := B)
  have hk : Submodule.span k (s : Set B) = ⊤ := by
    have key : ∀ b ∈ Submodule.span k[X] (s : Set B), b ∈ Submodule.span k (s : Set B) := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x z _ _ hx hz => exact add_mem hx hz
      | smul q x _ hx => rw [hsmul]; exact Submodule.smul_mem _ _ hx
    rw [eq_top_iff]
    intro b _
    exact key b (by rw [hs]; trivial)
  haveI : Module.Finite k B := ⟨⟨s, hk⟩⟩
  exact hB ((Algebra.IsIntegral.isField_iff_isField (algebraMap k B).injective).mp (Field.toIsField k))
end GlobalTheory.PicDiv
