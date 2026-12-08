-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.Adp.sy_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:40:18.219305+00:00
-- url     : https://prove2.me/submissions/97ad14db-086b-4548-967b-a9fc6d46ec1e

import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Theorems.hex_5d.hex_e6.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_add_left
import Theorems.hex_57.hex_4e.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_add_right
import Theorems.hex_0a.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_antisymm
import Theorems.hex_8d.hex_18.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_diag
import Theorems.hex_5b.hex_97.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_frame
import Theorems.hex_4c.hex_db.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_4a.hex_10.Thm_GlobalTheory_ArchUniq_Coord_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_de.hex_6e.Thm_GlobalTheory_InertSelfDual_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
theorem _root_.solution (w w' : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    sy d w w' = sy d (xs d w * (yy d)ᵀ) w' - sy d (xs d w' * (yy d)ᵀ) w := by
  obtain ⟨Z, hZ⟩ := decomp d w
  obtain ⟨Z', hZ'⟩ := decomp d w'
  have a1 : sy d w w' = sy d (Z * (dg d)ᵀ) w' + sy d (xs d w * (yy d)ᵀ) w' := by
    conv_lhs => rw [hZ]
    rw [sy_add_left]
  have a2 : sy d (Z * (dg d)ᵀ) w' = sy d (Z * (dg d)ᵀ) (xs d w' * (yy d)ᵀ) := by
    conv_lhs => rw [hZ']
    rw [sy_add_right, sy_diag, zero_add]
  have a3 : sy d (xs d w' * (yy d)ᵀ) w = sy d (xs d w' * (yy d)ᵀ) (Z * (dg d)ᵀ) := by
    conv_lhs => rw [hZ]
    rw [sy_add_right, sy_frame, add_zero]
  rw [a1, a2, a3, sy_antisymm d (Z * (dg d)ᵀ)]
  ring
end PositivityTheory.SiegelWeilFormula.TBij.Adp
