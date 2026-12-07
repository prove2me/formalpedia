-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.HgtMul.hgt_idemU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:04:28.725437+00:00
-- url     : https://prove2.me/submissions/3b461b01-0c41-4dd5-a10b-052e47bd1721

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterNormEulerFactorization
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Definitions.hex_c6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHeightFunctionInvariant
import Theorems.hex_9a.hex_10.Thm_GlobalTheory_ThK_Bot_HgtMul_det_idem
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_ThK_Bot_HgtMul_leviMat_lin
import Theorems.hex_4b.hex_4d.Thm_GlobalTheory_ThK_Bot_HgtMul_keepsDiag_lin
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_59.hex_ec.Thm_GlobalTheory_Doubling_IwasawaOf_hgtOf_mul
import Theorems.hex_46.hex_af.Thm_GlobalTheory_Doubling_keepsDiag_blkMat
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_bb.hex_b3.Thm_GlobalTheory_ThK_ConeEuler_val_idemUnit
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.val_aOf



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.HgtMul
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Bot.HgtMul
theorem _root_.solution {n : ℕ} {J : Matrix (Fin (n + n)) (Fin (n + n)) E} {K₂ : Subgroup (UA σ J)}
    (hI : IwasawaOf finSumFinEquiv (UG (cA σ) (incM F J)).subtype (absE F E) K₂) {ε : AF F} (hε : ε * ε = ε)
    (p : siegelOf finSumFinEquiv (UG (cA σ) (incM F J)).subtype) {k : UA σ J} (hk : idemU σ J ε hε k ∈ K₂) :
    hgtOf finSumFinEquiv (UG (cA σ) (incM F J)).subtype (absE F E) K₂ (idemU σ J ε hε ((p : UA σ J) * k)) =
      absE F E (idemUnit E ε hε (aOf finSumFinEquiv (UG (cA σ) (incM F J)).subtype p)) := by
  have h1 : KeepsDiag finSumFinEquiv (1 : Matrix (Fin (n + n)) (Fin (n + n)) (AE F E)) := by
    rw [← blkMat_one (finSumFinEquiv (m := n) (n := n))]; exact (keepsDiag_blkMat _).2 rfl
  have h2 : leviMat finSumFinEquiv (1 : Matrix (Fin (n + n)) (Fin (n + n)) (AE F E)) = 1 := by
    rw [← blkMat_one (finSumFinEquiv (m := n) (n := n))]; exact leviMat_blkMat _ _ _
  have hp : idemU σ J ε hε p ∈ siegelOf finSumFinEquiv (UG (cA σ) (incM F J)).subtype :=
    mem_siegelOf.2 (keepsDiag_lin ε (1 - ε) (mem_siegelOf.1 p.2) h1)
  rw [map_mul]
  refine (hI.hgtOf_mul ⟨_, hp⟩ hk).trans (congrArg _ (Units.ext ?_))
  rw [val_idemUnit, val_aOf, val_aOf, ← det_idem hε, ← h2, ← leviMat_lin]
  rfl
end GlobalTheory.ThK.Bot.HgtMul
