-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.TopU.cre_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:05:02.685489+00:00
-- url     : https://prove2.me/submissions/729b09ec-f446-4b24-91fa-7e882747aacd

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_58.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeight
import Theorems.hex_57.hex_e6.Thm_GlobalTheory_CompanionTheory_RgCOBlock_TopU_ann_app
import Theorems.hex_ed.hex_78.Thm_GlobalTheory_CompanionTheory_RgCOBlock_TopU_cre_app
import Theorems.hex_4f.hex_f8.Thm_GlobalTheory_CompanionTheory_RgCOBlock_TopU_sg_erase
import Theorems.hex_fd.hex_24.Thm_GlobalTheory_CompanionTheory_RgCOBlock_TopU_sg_sq
import Theorems.hex_83.hex_e7.Thm_CompanionTheory_D_LK_Car_sg_erase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.TopU
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgCOBlock.TopU
theorem _root_.solution (i : Pos n) (x : Cn n V) (B : Finset (Pos n)) :
    cre i (ann i x) B = if i ∈ B then x B else 0 := by
  rw [cre_app]
  split_ifs with h
  · rw [ann_app, if_neg (notMem_erase i B), insert_erase h, sg_erase, smul_smul, sg_sq, one_smul]
  · rfl
end GlobalTheory.CompanionTheory.RgCOBlock.TopU
