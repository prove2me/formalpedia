-- Prove2me | solution 1 for GlobalTheory.Prism.IsAinf.galHom_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:02:41.454891+00:00
-- url     : https://prove2.me/submissions/a33883a0-7e10-4c97-b024-4d8f93899bdf

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_0e.hex_be.Thm_GlobalTheory_Prism_IsAinf_eq_galHom
import Theorems.hex_8d.hex_a6.Thm_P2M_FrobeniusMulA_Bridge_RingBasics__A_mul_26e7061a6108
import Theorems.hex_a6.hex_d6.Thm_P2M_GlobalTheory_RingBasics__A_mul_c42070062ef6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
open GlobalTheory.Prism.IsAinf
variable {K : FinExt l} {P : Obj l ↥(OL K)} {e : P.A ≃+* Ainf l}
namespace GlobalTheory.Prism.IsAinf
theorem _root_.solution (H : IsAinf K P e) (g h : ↥(GK K)) :
    H.galHom (g * h) = (H.galHom g).comp (H.galHom h) :=
  (H.eq_galHom (g * h) _ fun a => by
    change e ((H.galHom g).f ((H.galHom h).f a)) = _
    rw [e_galHom, e_galHom, ← GlobalTheory.RingBasics.σA_mul]; rfl).symm
end GlobalTheory.Prism.IsAinf
