-- Prove2me | solution 1 for GlobalTheory.HalfUnit.mem_conjI_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:00.492485+00:00
-- url     : https://prove2.me/submissions/230e4e6b-01d1-458f-82c5-92979694a09b

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_88.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseOnConjugateHalf
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_HalfUnit_cc_star
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
open GlobalTheory GlobalTheory.HalfUnit
theorem solution (D : D7) (P : Ideal (𝓞 D.host.E)) (s : 𝓞 D.host.E)
    (h : Formalism.L2.Col.cO D.host.E s ∈ P) : s ∈ conjI P := by
  exact Ideal.subset_span ⟨_, h, (cc_star D (s : D.host.E)).symm⟩
