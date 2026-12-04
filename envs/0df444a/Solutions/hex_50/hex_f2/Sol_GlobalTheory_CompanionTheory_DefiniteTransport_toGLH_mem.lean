-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DefiniteTransport.toGLH_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:26:39.955018+00:00
-- url     : https://prove2.me/submissions/538beae3-a460-4724-9940-9dfd501f2e4e

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_83.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryGroupCompactQuotient
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_herm_map
import Theorems.hex_7a.hex_22.Thm_GlobalTheory_CompanionTheory_DefiniteTransport_JR_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.DefU.ClassFin GlobalTheory.LFun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DefiniteTransport
theorem _root_.solution (H : Matrix (Fin n) (Fin n) E) (g : HH H) :
    toGLH H g ∈ UJ (conjFin (cc E)) (H.map (algebraMap E (Af E))) := by
  have hg : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AFr E) (sg E)) g.1.val * Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR (AFr E) H * g.1.val =
      Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR (AFr E) H := g.2
  have h := herm_map (AEq (E := E)) _ _ AEq_sig _ _ hg
  rw [JR_map] at h
  exact h
end GlobalTheory.CompanionTheory.DefiniteTransport
