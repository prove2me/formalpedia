-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tildeQ_eq_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:38.958501+00:00
-- url     : https://prove2.me/submissions/3e61b453-56c7-4ae7-9601-8162a1ffce2d

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Theorems.hex_26.hex_0d.Thm_GlobalTheory_Mem_Chr_tildeD_mk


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
theorem _root_.solution {χ : HChar H.E} (h : KD H ≤ (χ.1.comp (finPartI H.E)).ker) :
    tildeQ H SQ χ = (tildeD H χ).comp (toDtT H SQ) := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [tildeQ_mk H SQ ((KDq_le_KD H SQ).trans h), MonoidHom.comp_apply, toDtT_mk, tildeD_mk H h]
end GlobalTheory.Mem.Col2
