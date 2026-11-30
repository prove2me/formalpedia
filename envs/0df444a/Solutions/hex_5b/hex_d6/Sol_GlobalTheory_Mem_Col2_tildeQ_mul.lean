-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tildeQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:15:28.07214+00:00
-- url     : https://prove2.me/submissions/0d6325a4-05a0-4e3c-b1af-08772f190539

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {χ χ' : HChar H.E} (h : KDq H SQ ≤ (χ.1.comp (finPartI H.E)).ker)
    (h' : KDq H SQ ≤ (χ'.1.comp (finPartI H.E)).ker) : tildeQ H SQ (χ * χ') = tildeQ H SQ χ * tildeQ H SQ χ' := by
  have h'' : KDq H SQ ≤ ((χ * χ').1.comp (finPartI H.E)).ker := fun a ha => by
    have e : χ.1 (finPartI H.E a) = 1 := h ha
    have e' : χ'.1 (finPartI H.E a) = 1 := h' ha
    show χ.1 (finPartI H.E a) * χ'.1 (finPartI H.E a) = 1
    rw [e, e', one_mul]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mul_apply, tildeQ_mk H SQ h'', tildeQ_mk H SQ h, tildeQ_mk H SQ h']
  rfl
end GlobalTheory.Mem.Col2
