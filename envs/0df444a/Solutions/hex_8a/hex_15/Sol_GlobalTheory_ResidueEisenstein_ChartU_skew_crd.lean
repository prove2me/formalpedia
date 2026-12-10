-- Prove2me | solution 1 for GlobalTheory.ResidueEisenstein.ChartU.skew_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:06.393663+00:00
-- url     : https://prove2.me/submissions/e7655670-41b4-4bad-a2eb-648172ab0338

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLaw
import Definitions.hex_40.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipoten
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
import Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
import Definitions.hex_61.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProduct
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_40.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSkewA
import Definitions.hex_2e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousChartIsotropicUnipotentRadical
import Theorems.hex_24.hex_e3.Thm_P2M_GlobalTheory_ResidueEisenstein_ChartU_cT_smul__998e801c3c32
import Theorems.hex_e7.hex_c9.Thm_GlobalTheory_ResidueEisenstein_ChartU_cT_mul_plus
import Theorems.hex_84.hex_cf.Thm_GlobalTheory_ResidueEisenstein_ChartU_sigR_half
import Theorems.hex_1a.hex_a2.Thm_GlobalTheory_ResidueEisenstein_ChartU_half_add_half
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_93.hex_30.Thm_Formalism_LogVandermondeBounds_StandardLattice_half_add_half
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_87.hex_e6.Thm_GlobalTheory_MixModel_half_add_half
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_e9.hex_18.Thm_P2M_GlobalTheory_SphEis_UnipCrd_cT_sub__111fa5813c8d
import Theorems.hex_8d.hex_cc.Thm_P2M_GlobalTheory_UnitarySplit_cT_smul__0f5a42997ef6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
open GlobalTheory.ResidueEisenstein.ModConj
noncomputable section
open GlobalTheory GlobalTheory.ResidueEisenstein GlobalTheory.ResidueEisenstein.ChartU
open GlobalTheory.SphEis GlobalTheory.SphEis.UnipCrd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {j m : ℕ} {C D : Matrix (Fin n) (Fin j) E} {Z : Matrix (Fin n) (Fin m) E}
  {J₀ : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.ResidueEisenstein.ChartU
theorem _root_.solution (hF : Fr σ J C D Z J₀) (b : Matrix (Fin j) (Fin m) (AF F ⊗[F] E)) (s : skewA σ j) :
    ((s : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) - inclR (F := F) (AF F) (2⁻¹ : E) • (b * plus σ J₀ b)) +
      cT (sigR (AF F) σ) ((s : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) - inclR (F := F) (AF F) (2⁻¹ : E) • (b * plus σ J₀ b)) +
      b * plus σ J₀ b = 0 := by
  have hs : (s : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) + cT (sigR (AF F) σ) s = 0 := mem_skewA.mp s.2
  rw [cT_sub', cT_smul', cT_mul_plus hF, sigR_half]
  have e : ∀ (S T X : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) (h : AF F ⊗[F] E),
      S - h • X + (T - h • X) + X = (S + T) - (h + h) • X + X := by
    intro S T X h; rw [add_smul]; abel
  rw [e, hs, half_add_half, one_smul]; abel
end GlobalTheory.ResidueEisenstein.ChartU
