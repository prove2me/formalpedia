-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Comp_tf_locG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:19:47.36742+00:00
-- url     : https://prove2.me/submissions/94cadb21-67b8-4004-bd83-b03defca7c39

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Theorems.hex_51.hex_74.Thm_PI_MassDataKppVolLemmas_Bridge_mat
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_59.hex_a1.Thm_PI_MassDataKppVolLemmas_Loc_locM_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)
variable (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (a : Af I.F) (ha : a * a = a) (z : I.Gf) :
    ((HA.mat (Af I.F) I.cm.sig I.J (tf I hb (locG I a z)) : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)) =
    locM (a ⊗ₜ[I.F] (1 : I.E)) ((HA.mat (Af I.F) I.cm.sig I.J (tf I hb z) : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)) := by
  rw [Bridge_mat, Bridge_mat, LocB_fmat I a ha]
  have := Loc_locM_map ((swapE I : I.E ⊗[I.F] Af I.F ≃ₐ[I.F] Af I.F ⊗[I.F] I.E) :
    I.E ⊗[I.F] Af I.F →+* Af I.F ⊗[I.F] I.E) (eOf I a) (I.fmat z)
  convert this using 2 <;> rfl
end PI.MassDataKppVolLemmas
