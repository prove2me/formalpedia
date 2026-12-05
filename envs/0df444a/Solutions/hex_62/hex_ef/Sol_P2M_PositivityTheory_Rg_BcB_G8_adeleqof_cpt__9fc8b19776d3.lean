-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:34.45085+00:00
-- url     : https://prove2.me/submissions/18d1764d-1beb-4e46-b2f5-09392594912c

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_3d.hex_fc.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_cW
import Theorems.hex_be.hex_97.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_pFin_ratGL
import Theorems.hex_b3.hex_32.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_pFin_thetaGL
import Theorems.hex_4f.hex_d1.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (hT : TranslAd) {u : GL (Fin n) E} (hu : IsTransl u) (d : GL (Fin n) E) (g : GA E n) (w : Pl E) :
    cpt' w u (twConj (thetaA E n) g (ratGL E n d)) = GeneralLinearGroup.map (pLoc E w) (thF E n
      ((GeneralLinearGroup.map (pFin E) g)⁻¹ * ratF E n (d * u⁻¹) * thF E n (GeneralLinearGroup.map (pFin E) g))) := by
  rw [cpt', adeleqof_map_cW, adeleqof_twist hT hu, adeleqof_pFin_thetaGL]
  simp only [map_mul, map_inv, adeleqof_pFin_thetaGL, adeleqof_pFin_ratGL]
