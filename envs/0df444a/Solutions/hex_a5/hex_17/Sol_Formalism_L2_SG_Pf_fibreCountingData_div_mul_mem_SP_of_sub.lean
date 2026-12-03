-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fibreCountingData.div_mul_mem_SP_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:09.102736+00:00
-- url     : https://prove2.me/submissions/be610797-364c-4b0d-b54d-5b0c7548b96a

import Mathlib
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_5a.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscriminantNormShapes
import Definitions.hex_e9.hex_82.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityEighth
import Definitions.hex_14.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMulMemSPOfSub
import Theorems.hex_2f.hex_e1.Thm_Formalism_L2_SG_Pf_fibreCountingData_div_mul_mem_SP_of_mem
import Theorems.hex_43.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_jK_mem_SP
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.fibreCountingData
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.G5
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
namespace Formalism.L2.SG.Pf.fibreCountingData
theorem _root_.solution {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {d d' : 𝓞 F} (hd : d ≠ 0)
    (hd' : d' ≠ 0) {z w : 𝓞 K} {k : ℕ} (hk : vF 𝔭 d + vF 𝔭 d' ≤ k)
    (h : z - w * (ι d * ι d') ∈ extP K 𝔭 ^ k) :
    haveI := h𝔭.isPrime; jK z / (jK (ι d) * jK (ι d')) ∈ HU.SP K 𝔭 := by
  have := h𝔭.isPrime
  have e : jK z / (jK (ι d) * jK (ι d')) =
      jK (z - w * (ι d * ι d')) / (jK (ι d) * jK (ι d')) + jK w := by
    rw [map_sub, map_mul, map_mul, sub_div,
      mul_div_cancel_right₀ _ (mul_ne_zero (jK_ι_ne_zero hd) (jK_ι_ne_zero hd'))]; ring
  rw [e]
  exact add_mem (div_mul_mem_SP_of_mem h𝔭 hd hd' hk h) (HU.jK_mem_SP w)
end Formalism.L2.SG.Pf.fibreCountingData
