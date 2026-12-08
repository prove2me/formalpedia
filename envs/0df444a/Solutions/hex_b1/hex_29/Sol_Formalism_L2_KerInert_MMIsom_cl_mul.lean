-- Prove2me | solution 1 for Formalism.L2.KerInert.MMIsom.cl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:58:01.027789+00:00
-- url     : https://prove2.me/submissions/e5031ae9-d538-4e9e-a009-e75ceadfe3b5

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_e4.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ReBase
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Definitions.hex_bd.hex_0f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMIsom
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.L2.Ker
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (CmOK cmL matH stdH stdLat pow4 imgLat relIdx StdData Th alphaQ kernel4 tens4 blk4 IsIsom)
open Formalism.L2.KerInert.MMIsom
namespace Formalism.L2.KerInert.MMIsom
theorem _root_.solution {p : ℕ} [Fact p.Prime] {S : Set ℂ_[p]} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {a b : ℂ_[p]}
    (ha : a ∈ closure S) (hb : b ∈ closure S) : a * b ∈ closure S :=
  map_mem_closure₂ (f := fun x y : ℂ_[p] => x * y) continuous_mul ha hb hS
end Formalism.L2.KerInert.MMIsom
