-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.corr_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:43.763627+00:00
-- url     : https://prove2.me/submissions/afd79e63-a33b-4932-b02a-326564e78e6e

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_a6.hex_b6.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution {A B A' B'} (h : CorrFI ι A B) (h' : CorrFI ι A' B') : CorrFI ι (A * A') (B * B') := by
  intro y
  constructor
  · intro hy
    refine FractionalIdeal.mul_induction_on (C := fun t => ι t ∈ B * B') hy ?_ ?_
    · intro a ha a' ha'
      show ι (a * a') ∈ B * B'
      rw [map_mul]
      exact FractionalIdeal.mul_mem_mul ((h a).1 ha) ((h' a').1 ha')
    · intro x x' hx hx'
      show ι (x + x') ∈ B * B'
      rw [map_add]
      exact FractionalIdeal.mem_coe.1 (add_mem (FractionalIdeal.mem_coe.2 hx) (FractionalIdeal.mem_coe.2 hx'))
  · intro hy
    have key : ι.symm (ι y) ∈ A * A' := by
      refine FractionalIdeal.mul_induction_on (C := fun t => ι.symm t ∈ A * A') hy ?_ ?_
      · intro b hb b' hb'
        show ι.symm (b * b') ∈ A * A'
        rw [map_mul]
        exact FractionalIdeal.mul_mem_mul ((corr_symm ι h b).2 hb) ((corr_symm ι h' b').2 hb')
      · intro x x' hx hx'
        show ι.symm (x + x') ∈ A * A'
        rw [map_add]
        exact FractionalIdeal.mem_coe.1 (add_mem (FractionalIdeal.mem_coe.2 hx) (FractionalIdeal.mem_coe.2 hx'))
    rwa [RingEquiv.symm_apply_apply] at key
end Formalism.L2.SG.Pf.LocVolPrim
