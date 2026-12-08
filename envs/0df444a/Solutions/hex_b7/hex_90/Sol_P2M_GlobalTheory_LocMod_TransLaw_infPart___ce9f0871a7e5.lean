-- Prove2me | solution 1 for P2M_GlobalTheory_LocMod_TransLaw_infPart___ce9f0871a7e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:04:04.000578+00:00
-- url     : https://prove2.me/submissions/ad8313e6-df8d-4591-97eb-3db1190eeea7

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_72.hex_1c.Thm_P2M_GlobalTheory_LocMod_TransLaw_e_mul___7754bb40c3be
import Theorems.hex_c5.hex_d7.Thm_GlobalTheory_LocMod_TransLaw_infPart_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution (x : k) : infPart D (p.ι x) = 0 := by
  rw [← e_mul_ι, map_mul, infPart_e, zero_mul]
end GlobalTheory.LocMod.TransLaw
