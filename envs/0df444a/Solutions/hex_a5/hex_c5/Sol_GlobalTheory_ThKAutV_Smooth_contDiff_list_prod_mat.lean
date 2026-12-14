-- Prove2me | solution 1 for GlobalTheory.ThKAutV.Smooth.contDiff_list_prod_mat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T21:08:07.251112+00:00
-- url     : https://prove2.me/submissions/d47d3cd2-92e5-430c-bb9f-35217f3c0dff

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransferStatement
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultLiftDividedPowersStatement
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCountStatement
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdeleStatement
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelicStatement
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuousStatement
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosureStatement
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugateStatement
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivative
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThKAutV GlobalTheory.ThKAutV.Smooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem solution {k N : ℕ} {ι : Type} (l : List ι) (f : ι → (Fin k → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (hf : ∀ i ∈ l, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ fun t => (l.map fun i => f i t).prod := by
  induction l with
  | nil => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin k → ℝ => (1 : Matrix (Fin N) (Fin N) ℂ)))
  | cons a l ih =>
    simp only [_root_.List.map_cons, _root_.List.prod_cons]
    exact (hf a _root_.List.mem_cons_self).mul (ih fun i hi => hf i (_root_.List.mem_cons_of_mem _ hi))
