-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.prim1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:18.127018+00:00
-- url     : https://prove2.me/submissions/8a9e1ab0-0b83-44d1-aa52-056a1cea5b9f

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_dd.hex_18.Thm_Formalism_L2_SG_Pf_Cnt_R3_u4
import Theorems.hex_f4.hex_ae.Thm_Formalism_L2_SG_Pf_Cnt_R3_v4
import Theorems.hex_93.hex_53.Thm_Formalism_L2_SG_Pf_Cnt_R3_mem_BB_of
import Theorems.hex_ba.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_cases
import Theorems.hex_f5.hex_4a.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_z__ne_e672ff225d70
import Theorems.hex_12.hex_66.Thm_Formalism_L2_SG_Pf_Cnt_R3_coeff_of_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_87.Thm_Formalism_L2_SG_Pf_Cnt_R3_fvec_last
import Theorems.hex_60.hex_b3.Thm_Formalism_L2_SG_Pf_Cnt_R3_second_flag_x_le_pair_span
import Theorems.hex_15.hex_7e.Thm_Formalism_L2_SG_Pf_Cnt_R3_smulO
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
import Theorems.hex_23.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution (c : D.host.E) (hc : c • F'.fl.z ∈ Lsub Λ F') : ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
  obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 hc.1
  have hx' : x ∈ F'.fl.X := hx
  have hl' : c • F'.fl.z - x = l := by rw [← hlx]; abel
  have hzU : F'.fl.z ∈ UPair D F0 F' := by rw [← fvec_last]; exact f'_mem_U D F0 F' _
  have hlB : c • F'.fl.z - x ∈ BB D F0 F' := by
    refine mem_BB_of hw hB (hl' ▸ hl.1) ?_
    exact (UPair D F0 F').sub_mem ((UPair D F0 F').smul_mem c hzU) (second_flag_x_le_pair_span D F0 F' hx')
  refine coeff_of_span hw (z'_ne hw) ?_
  apply Formalism.L2.SG.Pf.mem_of_forall_prime
  intro P
  have e1 : ∀ s : 𝓞 D.host.E, s • (c • F'.fl.z - x) =
      (algebraMap (𝓞 D.host.E) D.host.E s * c) • F'.fl.z - s • x := by
    intro s; rw [smul_sub, smulO D s (c • _), smul_smul]
  have fin : ∀ s : 𝓞 D.host.E, (∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o =
      algebraMap (𝓞 D.host.E) D.host.E s * c) → s • c • F'.fl.z ∈ Submodule.span (𝓞 D.host.E) {F'.fl.z} := by
    rintro s ⟨o, ho⟩
    rw [smulO, smul_smul, ← ho, ← smulO]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  by_cases hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
  · obtain ⟨s, hs, hsv⟩ := (loc_cases hw hB hlB P).1 hg
    rw [e1] at hsv
    exact ⟨s, hs, fin s (u4 hw hsv (F'.fl.X.smul_of_tower_mem s hx'))⟩
  · obtain ⟨s, hs, hsv⟩ := (loc_cases hw hB hlB P).2 hg
    rw [e1] at hsv
    exact ⟨s, hs, fin s (v4 hw hsv (F'.fl.X.smul_of_tower_mem s hx'))⟩
end Formalism.L2.SG.Pf.Cnt.R3
