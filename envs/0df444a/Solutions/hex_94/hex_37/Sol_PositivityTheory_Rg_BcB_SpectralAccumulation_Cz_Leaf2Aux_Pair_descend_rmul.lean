-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.descend_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:22.697145+00:00
-- url     : https://prove2.me/submissions/8a0413e7-3917-4343-bdc2-c152a6927965

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
theorem _root_.solution {f : GA E N → ℂ} (hf : LeftInv (latticeGL E N) f) (x : GA E N) (q : Quot (latticeGL E N)) :
    descend (latticeGL E N) f (rmul (latticeGL E N) x q) = f (q.out * x) := by
  have hq : rmul (latticeGL E N) x q = mk (latticeGL E N) (q.out * x) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [hq, hf.descend_mk]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
