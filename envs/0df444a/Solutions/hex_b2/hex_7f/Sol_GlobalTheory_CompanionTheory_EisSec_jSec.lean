-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.jSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:23.051488+00:00
-- url     : https://prove2.me/submissions/053ae4db-2636-4c37-ac2a-f1b23e20bdaf

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_9f.hex_ce.Thm_GlobalTheory_CompanionTheory_EisSec_tri_cont
import Theorems.hex_e2.hex_5b.Thm_GlobalTheory_CompanionTheory_EisSec_exists_cov
import Theorems.hex_7d.hex_07.Thm_GlobalTheory_CompanionTheory_EisSec_j_sec
import Theorems.hex_8f.hex_85.Thm_GlobalTheory_CompanionTheory_EisSec_sec_mem
import Theorems.hex_26.hex_3c.Thm_GlobalTheory_CompanionTheory_EisSec_cont_pm
import Theorems.hex_74.hex_3c.Thm_GlobalTheory_CompanionTheory_EisSec_cont_qm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_b7.hex_cc.Thm_GlobalTheory_ThK_Dbl_An_BC_mul
import Theorems.hex_7c.hex_5c.Thm_GlobalTheory_ThK_Dbl_An_Reg_congr
import Theorems.hex_87.hex_bf.Thm_GlobalTheory_ThK_Dbl_An_Reg_mul
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_ThK_Dbl_IsPar_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution : JSec := by
  intro F E R _ _ _ _ _ _ _ _ _ _ A ε ν r δ α ω ι _ _ i j hg hb hi hj
  choose s h1 h2 h3 h4 using fun p => exists_cov (ι := ι) (ε := ε) hg hb hi p
  have hjs : ∀ p, j (s p) = p := fun p => j_sec hg hb hi hj p (s p) (h1 p) (h3 p)
  refine ⟨s, ?_, hjs, fun p hp => sec_mem hg hb hi p hp (s p) (h3 p) (h4 p) (hjs p)⟩
  have cx : Continuous fun p : A.uQ ε (Set.univ : Set ι) => xs p i := (cont_pm _ _).mul (cont_qm _ _)
  have cx' : Continuous fun p : A.uQ ε (Set.univ : Set ι) => xs' p i := (cont_pm _ _).mul (cont_qm _ _)
  have cy : Continuous fun p : A.uQ ε (Set.univ : Set ι) => ys p i δ :=
    ((cont_pm _ _).mul (cont_qm _ _)).mul continuous_const
  have cy' : Continuous fun p : A.uQ ε (Set.univ : Set ι) => ys' p i δ := (cx'.mul cy).neg
  refine continuous_induced_rng.2 ?_
  show Continuous fun p => ((s p).1.1, (s p).1.2)
  refine Continuous.prodMk (Units.continuous_iff.2 ⟨?_, ?_⟩) (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · exact (cont_pm _ _).congr fun p => (h1 p).symm
  · exact (cont_qm _ _).congr fun p => (h2 p).symm
  · exact (tri_cont (hb.rcont.comp cx) (hb.rcont.comp cy)).congr fun p => (h3 p).symm
  · exact (tri_cont (hb.rcont.comp cx') (hb.rcont.comp cy')).congr fun p => (h4 p).symm
end GlobalTheory.CompanionTheory.EisSec
