-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_lF_cre__1e628c4d5168
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:46.161203+00:00
-- url     : https://prove2.me/submissions/91d97517-ffcf-416c-be12-4a550e423d52

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Theorems.hex_93.hex_71.Thm_GlobalTheory_CompanionTheory_FarReg_BdProd_lF_cre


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (l : Pos n) :
    (lF E p q * cre l - cre l * lF E p q : Module.End ℂ (Cn n V)) = ∑ k : Pos n, adC p q l k • cre k := by
  rw [GlobalTheory.CompanionTheory.FarReg.BdProd.lF_cre]
  abel
end GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
