-- Prove2me | solution 1 for Formalism.L2.Pj.SecPt.lift_JHK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:59:45.015358+00:00
-- url     : https://prove2.me/submissions/48a3c939-c47b-4cf6-b3f8-c6d0c82a3079

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_1b.hex_d5.Thm_Formalism_L2_Pj_SecPt_lift_Jid
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
namespace Formalism.L2.Pj
namespace SecPt
theorem _root_.solution {u : WeightFamilies.Wt D j} {z : ↥(HK (xplus X E hM) la G.w u)}
    (hz : z ∈ Jid (xplus X E hM) la G.w • (⊤ : Submodule ↥(Frac0 (xplus X E hM) la G.w) ↥(HK (xplus X E hM) la G.w u))) :
    h.lift (z : Lw (xplus X E hM) la G.w) = 0 := by
  refine Submodule.smul_induction_on
    (p := fun z : ↥(HK (xplus X E hM) la G.w u) => h.lift (z : Lw (xplus X E hM) la G.w) = 0) hz ?_ ?_
  · intro r hr m _
    rw [Submodule.coe_smul, Algebra.smul_def, map_mul]
    have : h.lift (algebraMap ↥(Frac0 (xplus X E hM) la G.w) (Lw (xplus X E hM) la G.w) r) = 0 := h.lift_Jid hr
    rw [this, zero_mul]
  · intro x y hx hy
    rw [Submodule.coe_add, map_add, hx, hy, add_zero]
end SecPt
end Formalism.L2.Pj
