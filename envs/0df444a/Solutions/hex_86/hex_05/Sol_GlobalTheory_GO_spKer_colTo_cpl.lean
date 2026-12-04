-- Prove2me | solution 1 for GlobalTheory.GO.spKer_colTo_cpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:48.68958+00:00
-- url     : https://prove2.me/submissions/dbfd5e41-d0a4-4bb9-baa4-9b74920caebf

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Theorems.hex_b7.hex_e4.Thm_GlobalTheory_GO_spKer_colTo_low
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
variable (F : ℕ → GFam K) (n m : ℕ) (C : MemOn (F (n + 1))) (T : MemOn (F m))
variable {F n m C T}
variable (kk : KerFam F) (k1 : ∀ al : (F n).β, ClsKer ((F n).mem al) C.gsd) (k2 : ClsKer C.gsd T.gsd)
variable {hS : ∀ i, (spFam F n m C T i).Ok}
namespace GlobalTheory.GO
theorem _root_.solution (hm : n < m) (hF : ∀ i, (F i).Ok) (φ : (F 0).Forms) (h : n + 1 = n + 1) :
    (spKer kk k1 k2).colTo hS (n + 1) (spIn n m C T 0 φ) (.cpl h) =
      ∑ al : (F n).β, (k1 al).op (hF n al) (kk.colTo hF n φ al) := by
  show (∑ b : (spFam F n m C T n).β, ((spKer kk k1 k2 n b (.cpl h)).opOf (hS n b) _) ∘ₗ (LinearMap.proj b)) _ = _
  rw [LinearMap.sum_apply]
  refine (Fintype.sum_equiv (SpIdx.lowEquiv (β := fun j => (F j).β) hm le_rfl) _ _ fun b => ?_).symm
  exact congrArg ((k1 b).opOf (hF n b) ((F n).mem b).outSec) (spKer_colTo_low kk k1 k2 hm hF φ n le_rfl b).symm
end GlobalTheory.GO
