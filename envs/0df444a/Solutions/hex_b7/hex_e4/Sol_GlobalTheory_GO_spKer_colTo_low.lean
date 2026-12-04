-- Prove2me | solution 1 for GlobalTheory.GO.spKer_colTo_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:43:48.982618+00:00
-- url     : https://prove2.me/submissions/f492c171-ddb5-4d40-939a-ae514cd87c9a

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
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
theorem _root_.solution (hm : n < m) (hF : ∀ i, (F i).Ok) (φ : (F 0).Forms) (i : ℕ) (hi : i ≤ n) (al : (F i).β) :
    (spKer kk k1 k2).colTo hS i (spIn n m C T 0 φ) (.mat al hi) = kk.colTo hF i φ al := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i ≤ n := by omega
    show (∑ b : (spFam F n m C T i).β, ((spKer kk k1 k2 i b (.mat al hi)).opOf (hS i b) _) ∘ₗ (LinearMap.proj b)) _ =
      (∑ b : (F i).β, ((kk i b al).opOf (hF i b) _) ∘ₗ (LinearMap.proj b)) _
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine (Fintype.sum_equiv (SpIdx.lowEquiv (β := fun j => (F j).β) hm hi') _ _ fun b => ?_).symm
    exact congrArg ((kk i b al).opOf (hF i b) ((F i).mem b).outSec) (ih hi' b).symm
end GlobalTheory.GO
