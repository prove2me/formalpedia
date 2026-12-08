-- Prove2me | solution 1 for GlobalTheory.CharsFromWeil.charUnram_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:38:22.935486+00:00
-- url     : https://prove2.me/submissions/f453c7f8-4d15-4e52-ad0f-b5e9c45a8c9e

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_75.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsGADet
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroAtZero
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationDeterminesCharUnramifiedSplitP
import Theorems.hex_86.hex_91.Thm_GlobalTheory_CharsFromWeil_eq_of_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CharsFromWeil
variable {D : D7}
namespace GlobalTheory.CharsFromWeil
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k) (χ χ' : (AE D)ˣ →* Circle)
    (hag : ∀ e, IsSplitIdem D e → ∀ u x : (AE D)ˣ, (x : AE D) = e * u + (1 - e) → χ x = χ' x)
    (h : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χ p.v) : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.CharUnramAt D χ' p.v := by
  intro x h1 h2 h3 h4
  rw [← eq_of_comp p χ χ' hag x h1 h2]
  exact h x h1 h2 h3 h4
end GlobalTheory.CharsFromWeil
