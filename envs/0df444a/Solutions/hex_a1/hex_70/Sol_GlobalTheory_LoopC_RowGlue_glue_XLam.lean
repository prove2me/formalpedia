-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.glue_XLam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:16:42.787364+00:00
-- url     : https://prove2.me/submissions/7a222387-c6c2-46ba-ac9d-7308b6fb1f90

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue
import Theorems.hex_a3.hex_02.Thm_GlobalTheory_LoopC_RowGlue_decomp
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_a6.hex_9b.Thm_GlobalTheory_LoopC_RowGlue_mem_X
import Theorems.hex_d5.hex_cf.Thm_GlobalTheory_LoopC_RowGlue_mem_sumS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
theorem solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    XLam (XS D F0 ⊔ L ⊔ YS D) (lf D F0) = XS D F0 := by
  have hX : XS D F0 = sumS (idA D) D.sp.hypE := by rw [← he]; rfl
  apply le_antisymm
  · intro v hv
    have h1 := hv.1
    rw [glue_eq he] at h1
    obtain ⟨h2, h3⟩ := (mem_X he v).1 hv.2
    have := decomp (hS D).hT D.sp.hypE D.sp.hypF v
    simp only [h2, h3, zero_smul, Finset.sum_const_zero, add_zero] at this
    rw [hX, mem_sumS]
    exact ⟨_, (((hypFrame D).mem_glue (fun w hw => (mem_Wb D w).1 (hL w hw)) v).1 h1).1, this⟩
  · refine le_inf (le_sup_of_le_left le_sup_left) (Submodule.span_le.2 ?_)
    rintro _ ⟨a, x, -, rfl⟩
    exact F0.X.smul_mem x (Submodule.subset_span ⟨a, rfl⟩)
