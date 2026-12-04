-- Prove2me | solution 1 for GlobalTheory.UnipFrame.unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:31.251946+00:00
-- url     : https://prove2.me/submissions/1096494e-8f03-4657-97dc-6eb3189c90bc

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
import Theorems.hex_fd.hex_c6.Thm_GlobalTheory_UnipFrame_preserves_form_symm
import Theorems.hex_a9.hex_4c.Thm_GlobalTheory_UnipFrame_preserves_form_e_e
import Theorems.hex_ff.hex_de.Thm_GlobalTheory_UnipFrame_preserves_form_dual_e
import Theorems.hex_8d.hex_a0.Thm_GlobalTheory_UnipFrame_P_W_e
import Theorems.hex_6a.hex_f1.Thm_GlobalTheory_UnipFrame_preserves_form_dual_dual
import Theorems.hex_52.hex_4d.Thm_GlobalTheory_UnipFrame_P_W_es
import Theorems.hex_99.hex_62.Thm_GlobalTheory_UnipFrame_unitaryFrameDual_preserves_herm_on_frameSpan
import Theorems.hex_e2.hex_5e.Thm_GlobalTheory_UnipFrame_preserves_form_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
  (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1
include hy2
namespace GlobalTheory.UnipFrame
theorem _root_.solution : IsUnitary H (nE Fr y hy1) := by

  have Be : ∀ (b : Fin r) u, H.h (nE Fr y hy1 u) (nE Fr y hy1 (Fr.f b.castSucc)) = H.h u (Fr.f b.castSucc) :=
    fun b => preserves_form_left Fr y hy1 hy2 _ (fun u hu => P_W_e Fr y hy1 hu b) (fun a => preserves_form_e_e Fr y hy1 a b)
      (fun a => preserves_form_dual_e Fr y hy1 a b)
  have Bs : ∀ b u, H.h (nE Fr y hy1 u) (nE Fr y hy1 (Fr.es b)) = H.h u (Fr.es b) :=
    fun b => preserves_form_left Fr y hy1 hy2 _ (fun u hu => P_W_es Fr y hy1 hu b)
      (fun a => preserves_form_symm Fr y hy1 (preserves_form_dual_e Fr y hy1 b a)) (fun a => preserves_form_dual_dual Fr y hy1 hy2 a b)
  have Bw : ∀ w, InW Fr w → ∀ u, H.h (nE Fr y hy1 u) (nE Fr y hy1 w) = H.h u w :=
    fun w hw => preserves_form_left Fr y hy1 hy2 _ (fun u hu => unitaryFrameDual_preserves_herm_on_frameSpan Fr y hy1 hu hw)
      (fun a => preserves_form_symm Fr y hy1 (P_W_e Fr y hy1 hw a)) (fun a => preserves_form_symm Fr y hy1 (P_W_es Fr y hy1 hw a))
  intro u v
  exact preserves_form_left Fr y hy1 hy2 v (fun w hw => preserves_form_symm Fr y hy1 (Bw w hw v))
    (fun a => preserves_form_symm Fr y hy1 (Be a v)) (fun a => preserves_form_symm Fr y hy1 (Bs a v)) u
end GlobalTheory.UnipFrame
