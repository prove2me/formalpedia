-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_bases_exist_of_compatible_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:14:45.110681+00:00
-- url     : https://prove2.me/submissions/965ad37d-7f52-49fb-b8e1-72779769577f

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Theorems.hex_3e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_clsCrd_lat
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_5b.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_bnd_mono
import Theorems.hex_ad.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_le_bnd
import Theorems.hex_8d.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_span
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_8a.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_le_bnd
import Theorems.hex_17.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_fg_of_le_bnd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) : BwLocBases D u Tt := by
  haveI : Fact (Nat.Prime (D.mem u).A.T) := ⟨(D.mem u).A.T_prime⟩
  intro i hi c
  have hL : Submodule.IsLattice D.host.E (clsCrd D u i hi c) := bwB_clsCrd_lat D u i hi c
  obtain ⟨_, hspL⟩ := id hL
  obtain ⟨d, hd, hle⟩ := LocB.dual_le_bnd (sigD D : D.host.E →+* D.host.E) (gramN D i hi)
    (bwB_gramN_det D i hi) _ hL
  obtain ⟨d1, hd1, hle1⟩ := LocB.exists_le_bnd _ hL
  have hsp : Submodule.span D.host.E ((Ld D u i hi c : Submodule _ _) : Set (Fin (D.R.N i) → D.host.E)) = ⊤ :=
    LocB.dual_span _ _ _ hL
  have hfg : (Ld D u i hi c).FG := by
    clear hle1 hd1 hsp hspL
    have h0 := LocB.fg_of_le_bnd hd hle
    unfold Ld dualL at *
    convert h0 using 3
  refine ⟨LocB.exists_isLocBasis (D.mem u).A.T _ (Ld D u i hi c) hfg hsp, fun v => ?_⟩
  have hle2 : Lk Tt.atT i hi v c ≤ LocB.bnd (d1 * d) := by
    refine sup_le (hle1.trans ?_) (Submodule.smul_le_right.trans (hle.trans (LocB.bnd_mono d d1)))
    rw [mul_comm]
    exact LocB.bnd_mono d1 d
  have hspK : Submodule.span D.host.E ((Lk Tt.atT i hi v c : Submodule _ _) :
      Set (Fin (D.R.N i) → D.host.E)) = ⊤ := by
    rw [eq_top_iff, ← hspL]
    exact Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)
  have hfgK : (Lk Tt.atT i hi v c).FG := LocB.fg_of_le_bnd (mul_ne_zero hd1 hd) hle2
  exact LocB.exists_isLocBasis (D.mem u).A.T _ (Lk Tt.atT i hi v c) hfgK hspK
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
