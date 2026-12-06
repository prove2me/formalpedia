-- Prove2me | solution 1 for P2M_GlobalTheory_LKCountComm_oTerm_prod__786d230012d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:11.321709+00:00
-- url     : https://prove2.me/submissions/e29f555c-0d90-4389-be6c-cb68d31e11fa

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_2c.Thm_GlobalTheory_BCT_OrbProd_map_conj_prod
import Theorems.hex_4b.hex_a8.Thm_GlobalTheory_BCT_OrbProd_prod_inf_prod
import Theorems.hex_a0.hex_dc.Thm_GlobalTheory_BCT_OrbProd_twCent_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_4f.hex_60.Thm_GlobalTheory_LKCountPoint_twCent_prod
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_LKCountPoint_vol_prod
import Theorems.hex_f1.hex_d9.Thm_GlobalTheory_LKCount_OrbKProd_vol_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount.OrbKProd
namespace GlobalTheory.LKCountComm
theorem _root_.solution {G' : Type} [Group G'] (θ : G →* G) (θ' : G' →* G') (K : Subgroup G) (K' : Subgroup G')
    (δ : G) (δ' : G') (f : G → ℂ) (f' : G' → ℂ) (x : G) (x' : G') :
    oTerm (θ.prodMap θ') (K.prod K') ((twCent θ δ).prod (twCent θ' δ') ⊓ K.prod K') (δ, δ')
        (fun y => f y.1 * f' y.2) (x, x') =
      oTerm θ K (twCent θ δ ⊓ K) δ f x * oTerm θ' K' (twCent θ' δ' ⊓ K') δ' f' x' := by
  unfold oTerm
  rw [GlobalTheory.BCT.OrbProd.twCent_prod, map_conj_prod, prod_inf_prod, prod_inf_prod, GlobalTheory.LKCount.OrbKProd.vol_prod]
  push_cast
  rw [mul_inv, mul_mul_mul_comm]
  rfl
end GlobalTheory.LKCountComm
