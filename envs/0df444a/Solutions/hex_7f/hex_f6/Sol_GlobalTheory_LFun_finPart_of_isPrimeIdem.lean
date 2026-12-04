-- Prove2me | solution 1 for GlobalTheory.LFun.finPart_of_isPrimeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:14:24.261872+00:00
-- url     : https://prove2.me/submissions/b431aadf-d1d2-4fba-a7b8-6563987dfad8

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_LFun_compAt_ext
import Theorems.hex_73.hex_09.Thm_GlobalTheory_LFun_compAt_singleAt
import Theorems.hex_71.hex_ab.Thm_GlobalTheory_LFun_compAt_singleAt_ne
import Theorems.hex_5e.hex_33.Thm_GlobalTheory_LFun_comp_finAdEquiv
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
namespace GlobalTheory.LFun
theorem _root_.solution {e f : AE D} (h : IsPrimeIdem w e f) : finPart D e = singleAt D.host.F w 1 := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := GlobalTheory.IdemSupport.of_isPrimeIdem (comp_finAdEquiv D) h
  refine compAt_ext fun u => ?_
  by_cases e : u = w
  · subst e; rw [compAt_singleAt]; exact h1
  · rw [compAt_singleAt_ne e]; exact h2 u e
end GlobalTheory.LFun
