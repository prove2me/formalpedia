-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.inv_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:27.840486+00:00
-- url     : https://prove2.me/submissions/f35e190e-9e7f-4641-bf4e-120231d8ccb3

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_dd.hex_1e.Thm_Formalism_L2_SG_Pf_TupOnto_good_pow
import Theorems.hex_57.hex_fc.Thm_Formalism_L2_SG_Pf_TupOnto_good_sum
import Theorems.hex_37.hex_38.Thm_Formalism_L2_SG_Pf_TupOnto_pow_upper
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  (aa : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
namespace Formalism.L2.SG.Pf.TupOnto
theorem _root_.solution {U : Matrix (Fin n) (Fin n) E} (hU0 : ∀ c b, b < c → U c b = 0) (hU1 : ∀ c, U c c = 1)
    (hg : ∀ c b, c < b → ∀ x ∈ (aa b : Submodule (𝓞 E) E), x * U c b ∈ (aa c : Submodule (𝓞 E) E)) :
    Good aa U⁻¹ := by
  set N := U - 1 with hNdef
  have hUN : U = 1 + N := by rw [hNdef]; abel
  have hN0 : ∀ c b, b ≤ c → N c b = 0 := by
    intro c b h
    rw [hNdef, Matrix.sub_apply]
    rcases h.lt_or_eq with h | h
    · rw [hU0 c b h, Matrix.one_apply_ne (ne_of_gt h), sub_zero]
    · subst h
      rw [hU1, Matrix.one_apply_eq, sub_self]
  have hNg : Good aa (-N) := by
    intro c b x hx
    rw [Matrix.neg_apply, mul_neg]
    refine Submodule.neg_mem _ ?_
    rcases lt_or_ge c b with h | h
    · have h' := hg c b h x hx
      rwa [hNdef, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt h), sub_zero]
    · rw [hN0 c b h, mul_zero]
      exact Submodule.zero_mem _
  have hNn : N ^ n = 0 := by
    ext c b
    rw [pow_upper hN0 n c b (by have := b.isLt; omega), Matrix.zero_apply]
  have hinv : (∑ k ∈ Finset.range n, (-N) ^ k) * U = 1 := by
    have h := geom_sum_mul (-N) n
    rw [neg_pow, hNn, mul_zero, zero_sub] at h
    rw [hUN]
    have e : (∑ k ∈ Finset.range n, (-N) ^ k) * (1 + N) =
        -((∑ k ∈ Finset.range n, (-N) ^ k) * (-N - 1)) := by noncomm_ring
    rw [e, h, neg_neg]
  rw [Matrix.inv_eq_left_inv hinv]
  exact good_sum aa (M := fun k => (-N) ^ k) (fun k => good_pow aa hNg k) _
end Formalism.L2.SG.Pf.TupOnto
