-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.FvOff.ld_loc_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:43:01.369813+00:00
-- url     : https://prove2.me/submissions/20329278-f171-4f9b-be16-e9b64ff65e19

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_4e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjection
import Definitions.hex_c5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlace
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_clsCrd_lat
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_82.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_yloc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_ec.Thm_GlobalTheory_DualCompletion_dual_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.FvOff
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Mem.Col2.HAt.FvOff
theorem _root_.solution {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m} {cl : Type} {stab : cl → Type} [∀ c, Group (stab c)]
    {cc : cl → (D.mem u).C.cls i}
    (K : LevelChart D (D.mem u).A.T (badG D) i hi stab (fun c => clsCrd D u i hi (cc c)))
    (v : HeightOneSpectrum (𝓞 D.host.F)) (c : cl)
    (x : Fin (D.R.N i) → D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :
    x ∈ latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v) (Ld D u i hi (cc c)) ↔
      ((bc (prV (E := D.host.E) v) (K.y c).1)⁻¹).1 *ᵥ x ∈
        latS (F := D.host.F) (v.adicCompletion D.host.F) (intV D.host.E v)
          (Submodule.span (𝓞 D.host.E) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) K.lev.Lb)) := by
  refine GlobalTheory.DualCompletion.dual_move D.host.F D.host.E (sigD D) _ (gramN D i hi) v (clsCrd D u i hi (cc c)) K.lev.Lb
    (bc (prV (E := D.host.E) v) (K.y c).1) (bwB_gramN_det D i hi) (bwB_clsCrd_lat D u i hi (cc c))
    ⟨Module.Finite.iff_fg.1 K.lev.Lb_fin, K.lev.Lb_span⟩
    (Formalism.UG.P.afsplit_bc_mem _ _ _ _ (K.y c).2) (fun x => ?_) x
  rw [← map_inv]
  exact rlv_yloc v (K.y c).1 (K.y_lat c) x
end GlobalTheory.Mem.Col2.HAt.FvOff
