-- Prove2me | solution 1 for GlobalTheory.LevStab.globLat_compan_of_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:24:28.8047+00:00
-- url     : https://prove2.me/submissions/e0ba796a-57f9-4f44-92cc-9b178fb0855d

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
import Theorems.hex_74.hex_b5.Thm_GlobalTheory_LevStab_hatStab_lev
import Theorems.hex_a0.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_Br_isLat_dlN
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_Comp_glob_companion
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b9.hex_62.Thm_Formalism_MainNotions_G_KAat_latAd_stab
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds
import Theorems.hex_ac.hex_39.Thm_GlobalTheory_SDCompan_compan_eq
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_SDCompan_compan_zero
import Theorems.hex_c2.hex_a1.Thm_GlobalTheory_SDCompan_latAd_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab
namespace GlobalTheory.LevStab
theorem _root_.solution {D : D7} (i : ℕ) (hi : i ≤ D.R.m) {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
    (lev : StepLevel D.host.F D.host.E (sigD D) (gramN D i hi) T D.R.f bad) (a : 𝓞 D.host.E) (g) (hg : g ∈ lev.U) :
    Formalism.UG.CS.globLat g (compan (sp := D.sp) (gramN D i hi) a lev.Lb) = compan (sp := D.sp) (gramN D i hi) a lev.Lb := by
  have hLb : Formalism.L2.GlobalTheoryTheory.Comp.IsLat lev.Lb := ⟨lev.Lb_fin, lev.Lb_span⟩
  have hU : g ∈ UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) := ((lev.U_eq g).1 hg).1
  have hL : Formalism.UG.CS.globLat g lev.Lb = lev.Lb := by
    have h1 := latAd_stab 1 g lev.Lb (GlobalTheory.LevStab.hatStab_lev lev ⟨g, hg⟩)
    rw [one_mul, GlobalTheory.SDCompan.latAd_eq, GlobalTheory.SDCompan.latAd_eq] at h1
    rw [h1]
    exact Formalism.UG.P.global_lattice_one_holds _ _ _ _ lev.Lb_fin lev.Lb_span
  by_cases ha : a = 0
  · subst ha
    rw [GlobalTheory.SDCompan.compan_zero (sp := D.sp)]
    exact hL
  · have := Formalism.L2.GlobalTheoryTheory.Comp.glob_companion (sigD D) (gramN D i hi) (Formalism.L2.GlobalTheoryTheory.Br.isLat_dlN D i hi) hLb ha g hU
    rw [hL] at this
    rw [GlobalTheory.SDCompan.compan_eq (sp := D.sp)]
    exact this
end GlobalTheory.LevStab
