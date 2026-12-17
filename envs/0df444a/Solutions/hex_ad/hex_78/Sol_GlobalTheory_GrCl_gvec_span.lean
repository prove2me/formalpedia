-- Prove2me | solution 1 for GlobalTheory.GrCl.gvec_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:10:10.419574+00:00
-- url     : https://prove2.me/submissions/95391fe0-7d9f-445f-934c-783672e9c4e2

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreserved
import Theorems.hex_6d.hex_d7.Thm_GlobalTheory_GrCl_gvec_eq_add
import Theorems.hex_89.hex_95.Thm_GlobalTheory_GrCl_gvec_inv
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl
variable {S : Type} [CommRing S] {m a k b : ℕ}
variable {Q : Type} [AddCommGroup Q] [Module S Q]
namespace GlobalTheory.GrCl
theorem _root_.solution (c : Fin m → Q) (w : GPm m a b) (x : GVar m a k b → S) :
    Submodule.span S (Set.range (gvec c w x)) = Submodule.span S (Set.range c) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, gvec_eq_add]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, rfl⟩ := w.1.surjective j
    rw [SetLike.mem_coe, gvec_inv c w x l]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
end GlobalTheory.GrCl
