-- Prove2me | solution 1 for GlobalTheory.DefLift.Gen.nOp_add_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:33.532059+00:00
-- url     : https://prove2.me/submissions/65765ccd-c72b-45a3-aa90-8ca3e36f136c

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPointStatement
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCcrOperatorsThetaFunctions
import Definitions.hex_c2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfNormal
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivEqQuadComm
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Theorems.hex_30.hex_bf.Thm_GlobalTheory_DefLift_Gen_nOp_comm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b3.hex_f8.Thm_GlobalTheory_Mem_Lift_dH_add
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_Mem_Lift_dH_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.Gen
open Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped Real
namespace GlobalTheory.DefLift.Gen
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (hH : Hᴴ = H) (hd : H.det ≠ 0)
    (hX : Xᴴ * H + H * X = 0) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {ρ : (ι → ℂ) → B →L[ℂ] B}
    (hρ : IsHeis (fun x y => (star y ⬝ᵥ H *ᵥ x).im) ρ) (a : ℂ) {f : B} (hf : Sm ρ f) (hn : Sm ρ (nOp ρ H X f))
    (v : ι → ℂ) :
    nOp ρ H X (dH ρ v f) + a • dH ρ v f = dH ρ v (nOp ρ H X f + a • f) + dH ρ (X *ᵥ v) f := by
  have s2 : Sm ρ (a • f) := (smS _).smul_mem _ hf
  rw [← nOp_comm hH hd hX hρ hf, dH_add _ hn s2, dH_smul _ _ hf]
  abel
end GlobalTheory.DefLift.Gen
