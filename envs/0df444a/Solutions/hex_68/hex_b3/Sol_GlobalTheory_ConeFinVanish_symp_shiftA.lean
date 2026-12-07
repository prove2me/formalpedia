-- Prove2me | solution 1 for GlobalTheory.ConeFinVanish.symp_shiftA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:45.592118+00:00
-- url     : https://prove2.me/submissions/823ca794-d167-4f6b-aaf6-dcc73010fa34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_95.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianOfSkew
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
import Definitions.hex_4a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleIdentity
import Theorems.hex_1a.hex_7d.Thm_GlobalTheory_ConeFinVanish_hTens_vecMulVec
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2d.hex_47.Thm_GlobalTheory_LatVacArith_hTens_vecMulVec
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_92.hex_75.Thm_GlobalTheory_ThK_HypSplit_form_skew
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeFinVanish
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeFinVanish
theorem _root_.solution (hcm : IsCMExt F E σ) {n d n₁ d₁ : ℕ} {JX : Matrix (Fin n) (Fin n) E}
    {JW : Matrix (Fin d) (Fin d) E} (hW : ∀ i j, σ (JW j i) = -JW i j) (H : Plane E n n₁) (H' : Plane E d d₁)
    (h : form σ JX H.x H.y = 1) (h' : form σ JW H'.x H'.y = 1) (l : (AE F E)ˣ) (t : AE F E) :
    symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW) (shiftA H H' l)
      (t • Matrix.vecMulVec (incV F H.y) (incV F H'.x)) = Algebra.trace (AF F) (AE F E) (l.1 * cA σ t) := by
  have h2 : form σ JW H'.y H'.x = -1 := by
    have := GlobalTheory.ThK.HypSplit.form_skew hcm hW H'.y H'.x
    rw [h', map_one] at this
    exact (neg_eq_iff_eq_neg.1 this.symm)
  rw [symp, shiftA, hTens_vecMulVec, h, h2, map_one, map_neg, map_one]
  congr 1
  ring
end GlobalTheory.ConeFinVanish
