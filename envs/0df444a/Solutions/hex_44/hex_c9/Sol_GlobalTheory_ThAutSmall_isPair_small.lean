-- Prove2me | solution 1 for GlobalTheory.ThAutSmall.isPair_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:36:16.145567+00:00
-- url     : https://prove2.me/submissions/2b06226e-df10-4ff4-b5f1-25382e1cc489

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_a0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenSubgroupFixesPolynomialDatumStatement
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelContinuousStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_52.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelFiniteTypeStatement
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelCenterFiniteStatement
import Definitions.hex_9a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalCompactInvariantDual
import Theorems.hex_25.hex_15.Thm_GlobalTheory_ThAutSmall_isHecke_div
import Theorems.hex_9e.hex_3c.Thm_GlobalTheory_ThAutSmall_resEtaPow_div
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c9.hex_f7.Thm_GlobalTheory_KDecayProof_isHecke_div
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_KDecayProof_resEtaPow_div
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_ThKContSmall_isHecke_div
import Theorems.hex_9a.hex_41.Thm_GlobalTheory_ThKContSmall_resEtaPow_div
import Theorems.hex_5a.hex_6a.Thm_GlobalTheory_ThKRatInv_isHecke_div
import Theorems.hex_e9.hex_ec.Thm_GlobalTheory_ThKRatInv_resEtaPow_div
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_ThK_Check_isHecke_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThAutSmall
open GlobalTheory.WeilM GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThAutSmall
theorem _root_.solution {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (h : IsTriple B G X om om') :
    IsPair B G.M' X.α (X.α / X.β) om' G.q (a' - G.q) (a + a' - (G.p + G.q)) (G.p + G.q) :=
  ⟨h.base, h.geo.hV', h.geo.hW, h.geo.hM', h.chars.heckeα, isHecke_div h.chars.heckeα h.chars.heckeβ, h.chars.resα,
    resEtaPow_div h.chars.resα h.chars.resβ (add_comm _ _), h.weil'⟩
end GlobalTheory.ThAutSmall
