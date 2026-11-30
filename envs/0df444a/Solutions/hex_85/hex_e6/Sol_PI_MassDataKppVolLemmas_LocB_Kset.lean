-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocB_Kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:46:02.145222+00:00
-- url     : https://prove2.me/submissions/3d389b27-99a7-4f3c-beff-c25b545b54d9

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Theorems.hex_b9.hex_58.Thm_PI_MassDataKppVolLemmas_LocB_fmat
import Theorems.hex_cd.hex_57.Thm_PI_MassDataKppVolLemmas_LocB_ext
import Theorems.hex_1b.hex_79.Thm_PI_MassDataKppVolLemmas_LocB_fmat_mul
import Theorems.hex_36.hex_93.Thm_PI_MassDataKppVolLemmas_LocB_fmat_one
import Theorems.hex_97.hex_3e.Thm_PI_MassDataKppVolLemmas_LocB_locG_mul
import Theorems.hex_63.hex_23.Thm_PI_MassDataKppVolLemmas_LocB_smul_mem
import Theorems.hex_14.hex_37.Thm_PI_MassDataKppVolLemmas_LocB_locM_mulVec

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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open Formalism.MainNotions.S (AutInst)
open Formalism.L2.SG.HidaSetting
variable (I : AutInst)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (a : Af I.F) (ha : a * a = a) (hi : a ∈ Formalism.UG.intAd I.F) (x : I.Gf) (hx : x ∈ I.Kset) :
    locG I a x ∈ I.Kset := by
  have fwd : ∀ w : I.Gf, w ∈ I.Kset → ∀ y ∈ I.Lf, I.fmat (locG I a w) *ᵥ y ∈ I.Lf := by
    intro w hw y hy
    have hw' : ∀ y, y ∈ I.Lf ↔ I.fmat w *ᵥ y ∈ I.Lf := hw
    rw [LocB_fmat I a ha, LocB_locM_mulVec]
    exact I.Lf.add_mem hy (LocB_smul_mem I _ a hi (I.Lf.sub_mem ((hw' y).mp hy) hy))
  have hxinv : x⁻¹ ∈ I.Kset := by
    show ((x⁻¹ : I.Gf) : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∈ Formalism.UG.stabGL I.Lf
    exact (Formalism.UG.stabGL I.Lf).inv_mem hx
  have hl1 : locG I a 1 = 1 := LocB_ext I _ _ (by
    rw [LocB_fmat I a ha, LocB_fmat_one, Loc_locM_one])
  show ∀ y, y ∈ I.Lf ↔ I.fmat (locG I a x) *ᵥ y ∈ I.Lf
  intro y
  refine ⟨fwd x hx y, fun hy => ?_⟩
  have := fwd x⁻¹ hxinv _ hy
  rwa [Matrix.mulVec_mulVec, ← LocB_fmat_mul, ← LocB_locG_mul I a ha, inv_mul_cancel, hl1,
    LocB_fmat_one, Matrix.one_mulVec] at this
end PI.MassDataKppVolLemmas
