-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.Dil.move_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:15.821481+00:00
-- url     : https://prove2.me/submissions/aff87291-b39a-4449-94f2-4ebd2e0bfdc7

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_ed.hex_6d.Thm_GlobalTheory_Mem_Col2_HAt_Dil_exists_of_cls_eq
import Theorems.hex_90.hex_6d.Thm_GlobalTheory_Mem_Col2_HAt_Dil_lat_eq_of_move
import Theorems.hex_ec.hex_e1.Thm_GlobalTheory_Mem_Col2_HAt_Dil_dual_mem_loc
import Theorems.hex_41.hex_79.Thm_GlobalTheory_Mem_Col2_HAt_Dil_fT_move
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_clsCrd_lat
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b5.hex_25.Thm_GlobalTheory_Mem_Col2_HAt_FvOff_fT_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Mem.Col2.HAt.Dil
theorem _root_.solution (T : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ D.R.m)
    (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (c : (D.mem u).C.cls i) (k : ℤ)
    (hk : (k : (D.mem u).A.Fv v) = a)
    (δ : UPts (sigD D) (gramN D i (le_of_succ_m h2)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hδ : IsDia (T.ch i h1 h2 (chOf i c)).lev (T.atT.eV v).1 (T.atT.eV v).2 k δ) :
    ∃ γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i (le_of_succ_m h2)),
      AdC T i (le_of_succ_m h2) c ((D.fm u).dil i v a c) γ.1 (T.atT.eV v).1 ∧
      Formalism.L2.Forms.mulLat γ.1.1 (clsCrd D u i (le_of_succ_m h2) ((D.fm u).dil i v a c)) =
        clsCrd D u i (le_of_succ_m h2) c ∧
      ∀ (z : Formalism.L2.Forms.Ld D u i (le_of_succ_m h2) ((D.fm u).dil i v a c))
        (z' : Formalism.L2.Forms.Ld D u i (le_of_succ_m h2) c), z'.1 = γ.1.1 *ᵥ z.1 →
        (D.fm u).fv i v _ ((T.lvC i h1 h2).pr v _ z) =
          (a : (D.mem u).A.Fv v) * (D.fm u).fv i v c ((T.lvC i h1 h2).pr v c z') := by
  have hβ : chOf i ((D.fm u).dil i v a c) = chOf i c := (T.dilC i h1 h2).ch v a c
  obtain ⟨γ, κ, he⟩ := exists_of_cls_eq (T.ch i h1 h2 (chOf i c)).lev ((T.ch i h1 h2 (chOf i c)).y ⟨c, rfl⟩)
    ((T.ch i h1 h2 (chOf i c)).y ⟨_, hβ⟩) δ ((T.dilC i h1 h2).dil v a k hk (chOf i c) ⟨c, rfl⟩ δ hδ)
  refine ⟨γ, ⟨fun h => by omega, fun _ _ => ⟨hβ, κ.1, κ.2, δ.1, δ.2, hδ.1, he⟩⟩, ?_, ?_⟩
  · exact lat_eq_of_move (T.ch i h1 h2 (chOf i c)).lev _ _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_clsCrd_lat D u i _ c)
      (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_clsCrd_lat D u i _ _) _ _ δ ((T.ch i h1 h2 (chOf i c)).y_lat ⟨c, rfl⟩)
      ((T.ch i h1 h2 (chOf i c)).y_lat ⟨_, hβ⟩) _ _ k hδ γ.1 κ he
  · rintro z ⟨w, hw⟩ e
    obtain rfl : w = γ.1.1 *ᵥ z.1 := e
    have m1 := dual_mem_loc (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D i _) (T.ch i h1 h2 (chOf i c)).lev _
      (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_clsCrd_lat D u i _ _) _ ((T.ch i h1 h2 (chOf i c)).y_lat ⟨_, hβ⟩) (T.atT.eV v).1 z.1 z.2
    have m2 := dual_mem_loc (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D i _) (T.ch i h1 h2 (chOf i c)).lev _
      (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_clsCrd_lat D u i _ _) _ ((T.ch i h1 h2 (chOf i c)).y_lat ⟨c, rfl⟩) (T.atT.eV v).1 _ hw
    have e1 := T.fvC i h1 h2 v (chOf i c) ⟨_, hβ⟩ z m1
    have e2 := T.fvC i h1 h2 v (chOf i c) ⟨c, rfl⟩ ⟨_, hw⟩ m2
    have e3 := fT_move (T.ch i h1 h2 (chOf i c)).lev _ _ k _ _ δ hδ γ.1 κ he z.1 (T.fMeC i h1 h2 (chOf i c) v) m1 m2
    rw [← hk]
    exact e1.trans (e3.trans (congrArg (fun t => (k : (D.mem u).A.Fv v) * t) e2.symm))
end GlobalTheory.Mem.Col2.HAt.Dil
