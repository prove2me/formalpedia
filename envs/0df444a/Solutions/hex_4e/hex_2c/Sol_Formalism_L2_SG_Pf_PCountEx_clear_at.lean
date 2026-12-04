-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCountEx.clear_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:17:07.146887+00:00
-- url     : https://prove2.me/submissions/68557079-4ccd-416d-88de-96795655d821

import Mathlib
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_0f.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MulConjApply
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_57.Thm_Formalism_L2_SG_Pf_LocModel_LM_alg_mem_O
import Theorems.hex_e0.hex_c0.Thm_Formalism_L2_SG_Pf_PCountEx_alg_mem_O
import Theorems.hex_af.hex_cf.Thm_Formalism_L2_SG_Pf_PCountEx_clear_one
import Theorems.hex_c3.hex_cc.Thm_Formalism_L2_SG_Pf_PCountEx_iotaF_int_mem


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
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCountEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.PCountEx
theorem _root_.solution (p : PlF D) {ι : Type} [Fintype ι] (z : ι → (D.s.atP p).Ep) :
    ∃ c : 𝓞 D.host.F, c ≠ 0 ∧ ∀ k,
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (algebraMap (𝓞 D.host.F) D.host.F c)) * z k ∈
        (D.s.atP p).O := by
  have h := fun k => clear_one (fun q => D.s.atP q) p (z k)
  choose t ht0 htz using h
  refine ⟨∏ k, t k, Finset.prod_ne_zero_iff.2 fun k _ => ht0 k, fun k => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, map_mul, map_mul,
    mul_comm (algebraMap _ _ ((D.s.atP p).ιF (algebraMap _ _ (t k)))), mul_assoc]
  exact Subring.mul_mem _ (alg_mem_O (fun q => D.s.atP q) p (iotaF_int_mem (fun q => D.s.atP q) p _)) (htz k)
end Formalism.L2.SG.Pf.PCountEx
