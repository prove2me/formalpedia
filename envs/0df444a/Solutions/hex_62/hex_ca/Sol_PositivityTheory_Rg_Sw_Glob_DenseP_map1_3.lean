-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.Glob.DenseP.map1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:55:21.327486+00:00
-- url     : https://prove2.me/submissions/1b7c5b07-f21c-4958-9149-48ffa7d281ba

import Definitions.hex_6d.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseB
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_d4.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseC
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
open Formalism.IndefR.Eqv (psiT psiT_inclR)
variable {D : D7} {n : ℕ}
theorem solution (τ : D.what₂.Tau) : (1 : Matrix (Fin n) (Fin n) D.host.E).map (tauE D τ) = 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.host.E; try unfold map; try unfold tauE; first | rfl | omega | ring | norm_num | simp_all | grind)
