-- Prove2me | solution 1 for GlobalTheory.ThKLevel.finPt_comm_kInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T05:00:47.121661+00:00
-- url     : https://prove2.me/submissions/5e3ef711-09d8-455c-8149-7faae09f9f0a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_23.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishingStatement
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_3c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalSymmetryStatement
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjectionStatement
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishing
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.ThKLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKLevel
theorem _root_.solution {d : ℕ} {W : Spc F E d} (τ : ∀ w : InfinitePlace F, EmbOver E w)
    {l k : UA σ W.J} (hl : l ∈ GlobalTheory.ThKAdm.FinPt σ W) (hk : k ∈ KInf σ W τ) : l * k = k * l := by
  have hA : ∀ u : AF F, u.2 = 0 → u • (mat l - 1) = 0 := hl
  have hB : ∀ u : AF F, evI F u = 0 → u • (mat k - 1) = 0 := hk.1
  let u₁ : AF F := (1, 0)
  let u₂ : AF F := (0, 1)
  have hsum : u₁ + u₂ = 1 := Prod.ext (add_zero 1) (zero_add 1)
  have h1 : u₁ • (mat l - 1) = 0 := hA u₁ rfl
  have h2 : u₂ • (mat k - 1) = 0 := hB u₂ (by show (InfiniteAdeleRing.ringEquiv_mixedSpace F) 0 = 0; exact map_zero _)
  have hA' : u₂ • (mat l - 1) = mat l - 1 := by
    calc u₂ • (mat l - 1) = u₁ • (mat l - 1) + u₂ • (mat l - 1) := by rw [h1, zero_add]
      _ = mat l - 1 := by rw [← add_smul, hsum, one_smul]
  have hAC : (mat l - 1) * (mat k - 1) = 0 := by
    rw [← hA', Matrix.smul_mul, ← Matrix.mul_smul, h2, Matrix.mul_zero]
  have hCA : (mat k - 1) * (mat l - 1) = 0 := by
    rw [← hA', Matrix.mul_smul, ← Matrix.smul_mul, h2, Matrix.zero_mul]
  have hm : mat l * mat k = mat k * mat l := by
    have e1 : mat l * mat k = (mat l - 1) * (mat k - 1) + (mat l - 1) + (mat k - 1) + 1 := by noncomm_ring
    have e2 : mat k * mat l = (mat k - 1) * (mat l - 1) + (mat l - 1) + (mat k - 1) + 1 := by noncomm_ring
    rw [e1, e2, hAC, hCA]
  exact Subtype.ext (Units.ext hm)
end GlobalTheory.ThKLevel
