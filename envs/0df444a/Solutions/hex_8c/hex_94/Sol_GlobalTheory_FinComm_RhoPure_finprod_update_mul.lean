-- Prove2me | solution 1 for GlobalTheory.FinComm.RhoPure.finprod_update_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:17.982482+00:00
-- url     : https://prove2.me/submissions/d1ab7496-cc34-4e06-a407-ef9930f439c0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_f5.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocal
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.RhoPure
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.FinComm.RhoPure
theorem _root_.solution {ι : Type} (g : ι → ℂ) (hg : (Function.mulSupport g).Finite) (v : ι) (c : ℂ) :
    ∏ᶠ u, Function.update g v (c * g v) u = c * ∏ᶠ u, g u := by
  have hg' : (Function.mulSupport (Function.update g v (c * g v))).Finite :=
    (hg.insert v).subset fun u hu => by
      by_cases h : u = v
      · exact Or.inl h
      · exact Or.inr (by rwa [Function.mem_mulSupport, Function.update_of_ne h] at hu)
  rw [← mul_finprod_cond_ne v hg', ← mul_finprod_cond_ne v hg, Function.update_self, mul_assoc]
  congr 2
  apply finprod_congr; intro u; apply finprod_congr; intro h; exact Function.update_of_ne h _ _
end GlobalTheory.FinComm.RhoPure
