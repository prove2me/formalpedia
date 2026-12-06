-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.idxRatio_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:21:34.453827+00:00
-- url     : https://prove2.me/submissions/0af19645-b250-49d3-b5f0-510336d97757

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_55.hex_95.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_unimod_of_norm
import Theorems.hex_4c.hex_b4.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_mem_KD
import Theorems.hex_a4.hex_3d.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_intLow_scale_of
import Theorems.hex_f2.hex_93.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_intUp_scale_of
import Theorems.hex_92.hex_05.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_KP_le_KD
import Theorems.hex_af.hex_e9.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_relIndex_ne_zero
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_20.hex_7a.Thm_Formalism_L2_SG_Pf_ProdEP2Core_cj_self
import Theorems.hex_98.hex_92.Thm_Formalism_L2_SG_Pf_ProdEP2Core_mem_cj
import Theorems.hex_b3.hex_0e.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_common_denom
import Theorems.hex_d6.hex_a6.Thm_Formalism_MainNotions_Gaps_CC_Idx_IdxHyp_relIndex_ne_zero
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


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
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (hRc : IsCompact ((M p).R : Set (D.s.atP p).Ep)) (S' : Subgroup (GG p))
    (hS : IsClosed (S' : Set (GG p))) (c : GG p) (hc1 : IsLoUni ((c.1 : GLp p) : MP p))
    (hc2 : IsUpUni ((c.2.unop : GLp p) : MP p)) (hcS : cj c S' = S') :
    IdxRatio (KP M p ⊓ S') (cj c (KP M p ⊓ S')) = 1 := by
  haveI := (D.s.atP p).lf
  obtain ⟨a, ha0, haR⟩ := common_denom (M p)
    (fun k : (Fin (D.R.rS + 1) × Fin (D.R.rS + 1)) ⊕ (Fin (D.R.rS + 1) × Fin (D.R.rS + 1)) =>
      Sum.elim (fun ij => ((c.1 : GLp p) : MP p) ij.1 ij.2) (fun ij => ((c.2.unop : GLp p) : MP p) ij.1 ij.2) k)
  have ha : (a : (D.s.atP p).Fp) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hcK : c ∈ KD M (a : (D.s.atP p).Fp) ha :=
    (mem_KD M ha).2 ⟨intLow_scale_of M ha a.2 hc1 fun i j => haR (Sum.inl (i, j)),
      intUp_scale_of M ha a.2 hc2 fun i j => haR (Sum.inr (i, j))⟩
  have hB : cj c (KD M (a : (D.s.atP p).Fp) ha ⊓ S') = KD M (a : (D.s.atP p).Fp) ha ⊓ S' := by
    ext g
    rw [mem_cj, Subgroup.mem_inf, Subgroup.mem_inf, ← mem_cj, ← mem_cj, cj_self hcK, hcS]
  exact unimod_of_norm _ _ c (inf_le_inf_right S' (KP_le_KD M ha a.2)) hB (relIndex_ne_zero M hRc ha S' hS)
end Formalism.L2.SG.Pf.ProdEP2Uni
