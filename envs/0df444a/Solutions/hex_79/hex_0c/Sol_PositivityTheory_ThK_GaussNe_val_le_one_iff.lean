-- Prove2me | solution 1 for PositivityTheory.ThK.GaussNe.val_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:07:38.467862+00:00
-- url     : https://prove2.me/submissions/757e6925-3e22-4e25-96e0-b78f3d5c5c24

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_70.hex_4c.Def_Development_WeilBound_ThetaLifts_WeilDomination_FacNeGauss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.GaussNe
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] PositivityTheory.ThK.GaussNe.locFieldPl
namespace PositivityTheory.ThK.GaussNe
theorem _root_.solution {F : Type} [Field F] [NumberField F] (v : Pl F) (x : Fv F v) :
    valuation (Fv F v) x ≤ 1 ↔ x ∈ v.adicCompletionIntegers F := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, ← map_one (valuation (Fv F v)),
    ← Valuation.Compatible.vle_iff_le]
  show Valued.v x ≤ Valued.v (1 : Fv F v) ↔ _
  rw [map_one]
end PositivityTheory.ThK.GaussNe
