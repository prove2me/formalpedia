-- Prove2me | solution 1 for GlobalTheory.FinPl.HeisExchange.sympl_resS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:25:55.361859+00:00
-- url     : https://prove2.me/submissions/bfdb3804-17ce-482f-b625-20750f9678a0

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionHeisenbergInvariant
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiUnfoldingHeisenbergExchange
import Theorems.hex_92.hex_8a.Thm_GlobalTheory_FinTranslate_symplOH_zero_left
import Theorems.hex_0e.hex_58.Thm_GlobalTheory_MixModel_OrthDec_symplOH_resS
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_MixModel_symplOH_zero_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.HeisExchange
open GlobalTheory.Unf.ContrHeis
variable {D : D7}
namespace GlobalTheory.FinPl.HeisExchange
theorem _root_.solution {T A L : HSp D} (o : OrthDec T A L) (S : HSp D) (c d : WO L S) :
    symplOH T S ((o.resS S).symm (0, c)) ((o.resS S).symm (0, d)) = symplOH L S c d := by
  rw [o.symplOH_resS, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, symplOH_zero_left, zero_add]
end GlobalTheory.FinPl.HeisExchange
