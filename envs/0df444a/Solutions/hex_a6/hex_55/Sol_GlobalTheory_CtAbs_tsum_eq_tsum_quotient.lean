-- Prove2me | solution 1 for GlobalTheory.CtAbs.tsum_eq_tsum_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:47.783992+00:00
-- url     : https://prove2.me/submissions/4aff9e88-9366-489c-95f0-a1f936785bb3

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.CtAbs
namespace GlobalTheory.CtAbs
theorem _root_.solution {H : Type} [Group H] (K : Subgroup H) (f : H → ENNReal) :
    ∑' h : H, f h = ∑' q : H ⧸ K, ∑' k : K, f (q.out * k) := by
  classical
  have hbij : Function.Bijective (fun p : (H ⧸ K) × K => p.1.out * (p.2 : H)) := by
    constructor
    · rintro ⟨q, k⟩ ⟨q', k'⟩ h
      simp only at h
      have h1 : ((q.out * (k : H) : H) : H ⧸ K) = q := by
        rw [QuotientGroup.mk_mul_of_mem _ k.2, QuotientGroup.out_eq']
      have h2 : ((q'.out * (k' : H) : H) : H ⧸ K) = q' := by
        rw [QuotientGroup.mk_mul_of_mem _ k'.2, QuotientGroup.out_eq']
      have hq : q = q' := by rw [← h1, ← h2, h]
      subst hq
      have : (k : H) = k' := mul_left_cancel h
      exact Prod.ext rfl (Subtype.ext this)
    · intro h
      refine ⟨((h : H ⧸ K), ⟨((h : H ⧸ K).out)⁻¹ * h,
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (h : H ⧸ K))⟩), ?_⟩
      simp
  rw [← (Equiv.ofBijective _ hbij).tsum_eq f]
  exact ENNReal.tsum_prod (f := fun (q : H ⧸ K) (k : K) => f (q.out * k))
end GlobalTheory.CtAbs
