-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA.mem_hermitianStandardLattice_iff_pairing_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:45.018486+00:00
-- url     : https://prove2.me/submissions/f81e828a-31e1-49cd-a850-65c62bc13e1c

import Mathlib
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_84.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemHermitianStandardLatticeIffPairingIntegral
import Theorems.hex_ae.hex_b0.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_coef_span_e
import Theorems.hex_0e.hex_a3.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_coef_span_f
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_fe.hex_60.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_decomp
import Theorems.hex_7e.hex_3c.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_add
import Theorems.hex_de.hex_c5.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_of_inW
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
open Alg
variable {D : D7} (X : HidaSetting D)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
theorem _root_.solution (x : (VS D).V) : x ∈ (VS D).L0 ↔
    (∀ a, (VS D).hT (X.fY a) x ∈ aaD D a) ∧ (∀ a, (VS D).hT (X.eX a) x ∈ (aaD D a)⁻¹) ∧ pW X x ∈ X.Lb := by
  rw [X.Lam_split]
  constructor
  · intro hx
    obtain ⟨y, hy, f, hf, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨he1, he2, he3⟩ := coef_span_e X e he
    obtain ⟨hf1, hf2, hf3⟩ := coef_span_f X f hf
    have hwp := X.Lb_perp w hw
    have hwW : InW X w := fun c => hwp c
    refine ⟨fun a => ?_, fun a => ?_, ?_⟩
    · rw [map_add, map_add, (hwp a).2, hf1 a, add_zero, add_zero]
      exact he1 a
    · rw [map_add, map_add, (hwp a).1, he2 a, zero_add, zero_add]
      exact hf2 a
    · rw [pW_add, pW_add, he3, hf3, pW_of_inW X hwW, zero_add, add_zero]
      exact hw
  · rintro ⟨h1, h2, h3⟩
    rw [decomp X x, add_right_comm]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ h3) ?_
    · unfold latSpanS
      exact Submodule.sum_mem _ fun d _ => Submodule.subset_span ⟨d, _, h1 d, rfl⟩
    · unfold latSpanS
      exact Submodule.sum_mem _ fun d _ => Submodule.subset_span ⟨d, _, h2 d, rfl⟩
end Formalism.L2.SG.Pf.NcReal.JX.NOf.LatA
