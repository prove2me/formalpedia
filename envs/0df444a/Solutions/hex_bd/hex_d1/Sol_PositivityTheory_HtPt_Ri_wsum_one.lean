-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.wsum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:09:17.457147+00:00
-- url     : https://prove2.me/submissions/602b340d-03a7-4fc9-8226-d55f3c00953d

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_63.hex_73.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiRank
import Theorems.hex_93.hex_38.Thm_PositivityTheory_HtPt_Ri_wsum_mem
import Theorems.hex_0d.hex_c1.Thm_PositivityTheory_HtPt_Ri_wsum_eq
import Theorems.hex_a4.hex_dc.Thm_PositivityTheory_HtPt_Ri_mem_xIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F] [Fintype F] [DecidableEq F]
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (AA : HopfOrder (C := C) R F) (hM : FStable F AA.carrier) (χ : MulChar F R)
    {g : F → C} (hg : g ∈ AA.carrier) (h0 : wsum χ g 0 = 0) :
    ∃ r ∈ xIdeal AA.carrier χ, algebraMap R C r = wsum χ g 1 := by
  have hm := wsum_mem hM χ hg
  obtain ⟨r, hr⟩ := AA.le_int hm 1
  refine ⟨r, (mem_xIdeal _ _ _).2 ?_, hr⟩
  convert hm using 1
  funext a
  rw [wsum_eq χ g h0 a, hr, mul_comm]
end PositivityTheory.HtPt.Ri
