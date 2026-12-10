-- Prove2me | solution 1 for GlobalTheory.SeeSaw.cI_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:48:35.050123+00:00
-- url     : https://prove2.me/submissions/eccb1614-ac80-4233-ad8f-5ed396f03b34

import Mathlib
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BaseMatrixGlApply
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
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
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7} {u : D.what₂.Word}
variable {a : XPart D u}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  {o : OffX a k ι} {b : YPart a}
namespace GlobalTheory.SeeSaw
theorem _root_.solution (D : D7) {j : ℕ} (h : j + 1 + 1 ≤ D.R.m) :
    FractionalIdeal.spanSingleton _ D.host.xi0 * cI D j = D.host.AA * D.host.AAbar⁻¹ * cI D (j + 1 + 1) := by

  have h1 : (j + 1 + 1) / 2 = j / 2 + 1 := by omega
  have h2 : (D.R.m - j) / 2 = (D.R.m - (j + 1 + 1)) / 2 + 1 := by omega
  rw [cI, cI, h1, h2, pow_succ, pow_succ, ← FractionalIdeal.spanSingleton_mul_spanSingleton]
  ring
end GlobalTheory.SeeSaw
