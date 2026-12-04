-- Prove2me | solution 1 for GlobalTheory.GO.spKer_colTo_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:26.511484+00:00
-- url     : https://prove2.me/submissions/b81de329-cbf2-49e2-8390-fb7530c63ea3

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Theorems.hex_84.hex_53.Thm_GlobalTheory_GO_SpIdx_eq_cpl
import Theorems.hex_86.hex_05.Thm_GlobalTheory_GO_spKer_colTo_cpl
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
theorem _root_.solution (hm : m = n + 2) (hF : ∀ i, (F i).Ok) (hC : C.gsd.Ok) (φ : (F 0).Forms) (h : m = m) :
    (spKer kk k1 k2).colTo hS m (spIn n m C T 0 φ) (.top h) =
      k2.op hC (∑ al : (F n).β, (k1 al).op (hF n al) (kk.colTo hF n φ al)) := by
  subst hm
  show (∑ b : (spFam F n (n + 2) C T (n + 1)).β, ((spKer kk k1 k2 (n + 1) b (.top h)).opOf (hS (n + 1) b) _) ∘ₗ (LinearMap.proj b)) _ = _
  rw [LinearMap.sum_apply, Fintype.sum_eq_single (SpIdx.cpl rfl) fun b hb => absurd (SpIdx.eq_cpl (by omega) rfl b) hb]
  exact congrArg (k2.op hC) (spKer_colTo_cpl kk k1 k2 (by omega) hF φ rfl)
end GlobalTheory.GO
