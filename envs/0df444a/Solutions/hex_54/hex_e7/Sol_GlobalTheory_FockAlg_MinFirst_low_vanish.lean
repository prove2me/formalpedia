-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.low_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:26:23.498851+00:00
-- url     : https://prove2.me/submissions/ea383075-9a61-46f8-8878-50924a0ce70f

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_FockAlg_MinFirst_hw_map
import Theorems.hex_f6.hex_68.Thm_GlobalTheory_FockAlg_MinFirst_exists_hw_notMem
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_FockAlg_MinFirst_homog_fd
import Theorems.hex_4e.hex_5d.Thm_GlobalTheory_FockAlg_MinFirst_kStable_homog
import Theorems.hex_9d.hex_80.Thm_GlobalTheory_FockAlg_MinFirst_kLie1
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_FockAlg_MinFirst_wts1
import Theorems.hex_07.hex_88.Thm_GlobalTheory_FockAlg_MinFirst_exists_contr
import Theorems.hex_c7.hex_81.Thm_GlobalTheory_FockAlg_MinFirst_ker_stable1
import Theorems.hex_86.hex_d2.Thm_GlobalTheory_FockAlg_degW_le_of_homog_wtSub
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q r s : ℕ} {M1 : GKMod p q} {M2 : GKMod r s}
  {f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M1.V M2.V}
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution (hI : Intw M1 M2 f) {μ : Ix p q → ℚ}
    (hmin : ∀ ν w, IsHW M1.act ν w → degW (cPair r s) μ ≤ degW (cPair r s) ν) {d : ℕ}
    (hd : (d : ℚ) < degW (cPair r s) μ) : homog (Ix p q × Ix r s) d ≤ LinearMap.ker f := by
  by_contra h
  obtain ⟨ν, u, hu, hhw, hN⟩ := exists_hw_notMem kLie1 wts1 (homog_fd d) (kStable_homog d)
    (fun Z _ P hP => ker_stable1 hI Z hP) h
  obtain ⟨g, hg, h0, -⟩ := exists_contr hI hN
  have h1 := hmin ν (g u) ⟨h0, hw_map g (fun Z _ => hg Z) hhw.2⟩
  have h2 := (degW_le_of_homog_wtSub p q r s).1 d ν u hu hhw.1 hhw.2.1
  linarith
end GlobalTheory.FockAlg.MinFirst
