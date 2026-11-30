-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.dl_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:53:43.053177+00:00
-- url     : https://prove2.me/submissions/f8a18b64-58e5-402e-bac9-db2d6bdaefd4

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_SmGL_nabs_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk

set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {q : parab k (eOne m)} (hq : ∀ a, valuation k (((q : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1) :
    dl q = 1 := by
  rw [dl, deltaHalf_apply]
  refine Finset.prod_eq_one fun a _ => Units.ext ?_
  rw [val_absPow, Units.val_one]
  have hd : ((GeneralLinearGroup.det (leviProj k (eOne m) q a) : kˣ) : k) =
      ((q : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a := by
    simp only [GeneralLinearGroup.val_det_apply, det_unique]
    rfl
  rw [nabs_eq_one k (by rw [hd]; exact hq a)]
  simp
end DiscreteGroups.sglob.DzType
