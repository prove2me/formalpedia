-- Prove2me | solution 1 for GlobalTheory.LKCount.OrbKProd.oTerm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:35.437938+00:00
-- url     : https://prove2.me/submissions/929ef2ee-3adf-4f33-bd56-2eebababb34d

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Theorems.hex_f1.hex_d9.Thm_GlobalTheory_LKCount_OrbKProd_vol_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_BCT_OrbProd_map_conj_prod
import Theorems.hex_4b.hex_a8.Thm_GlobalTheory_BCT_OrbProd_prod_inf_prod
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.LKCount.OrbKProd
theorem _root_.solution {G' : Type} [Group G'] (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G')
    (δ : G) (δ' : G') (f : G → ℂ) (f' : G' → ℂ) (x : G) (x' : G') :
    oTerm (θ.prodMap θ') (K.prod K') ((twCent θ δ).prod (twCent θ' δ') ⊓ K.prod K') (δ, δ')
        (fun y => f y.1 * f' y.2) (x, x') =
      oTerm θ K (twCent θ δ ⊓ K) δ f x * oTerm θ' K' (twCent θ' δ' ⊓ K') δ' f' x' := by
  unfold oTerm
  rw [twCent_prod, map_conj_prod, prod_inf_prod, prod_inf_prod, vol_prod]
  push_cast
  rw [mul_inv, mul_mul_mul_comm]
  rfl
end GlobalTheory.LKCount.OrbKProd
