-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.ample.eventually_hdim_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:07:25.055947+00:00
-- url     : https://prove2.me/submissions/a558cd18-b580-4008-a664-9155dc74ac76

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Theorems.hex_c3.hex_53.Thm_GlobalTheory_ProjVar_Var_hdim_eq_zero_iff
import Theorems.hex_52.hex_27.Thm_GlobalTheory_Cartier_toPic_apply
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_45.hex_4e.Thm_GlobalTheory_IsAmpleLB_eventually_subsingleton_coh_twist
import Theorems.hex_21.hex_18.Thm_GlobalTheory_hdim_eq_zero_iff
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Y}
variable {Δ A B : Y.Dv} {L : LB Y.X}
namespace GlobalTheory.ProjVar.Var
namespace ample
theorem _root_.solution (h : Y.ample A) (Δ : Y.Dv) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 0 < i → Y.hdim i (Δ + n • A) = 0 :=
  (IsAmpleLB.eventually_subsingleton_coh_twist Y.algebraMap_Γ (Y.sheaf Δ) h).mono fun n hn i hi => by
    obtain ⟨e⟩ := nonempty_twist_twist_iso_of_cls_eq (structureModule Y.X) (isLB_toLB Δ)
      (isLB_lbPow (isLB_toLB A) n) (isLB_toLB (Δ + n • A))
      (by rw [cls_lbPow (isLB_toLB A), ← toPic_apply, ← toPic_apply, ← toPic_apply, map_add,
        map_nsmul])
    exact (Y.hdim_eq_zero_iff i _).2 ((cohOn.mapIso F ⊤ i e).toEquiv.subsingleton_congr.1 (hn i hi))
end ample
end GlobalTheory.ProjVar.Var
