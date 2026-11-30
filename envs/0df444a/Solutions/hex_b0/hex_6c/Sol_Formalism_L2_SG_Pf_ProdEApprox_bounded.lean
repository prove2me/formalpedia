-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:15:55.873717+00:00
-- url     : https://prove2.me/submissions/16219c9c-3a57-48c6-8e9d-af94b2135e80

import Mathlib
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
import Theorems.hex_5a.hex_3e.Thm_Formalism_L2_SG_Pf_ProdEApprox_alg_mem_O
import Theorems.hex_0c.hex_56.Thm_Formalism_L2_SG_Pf_ProdEApprox_bounded_Fp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_a3.Thm_P2M_PI_StrongApproxE_intSpan__da971772d7ff
import Theorems.hex_4e.hex_f7.Thm_PI_StrongApproxE_local_integral_of_substitution
import Theorems.hex_ec.hex_4d.Thm_PI_StrongApproxE_local_span_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
open Formalism.MainNotions.S.Loc PI.StrongApproxE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (L : LocAt F E sig p)
variable {L}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution (x : L.Ep) : ∃ s : L.Fp, s ≠ 0 ∧ s ∈ 𝒪[L.Fp] ∧ algebraMap L.Fp L.Ep s * x ∈ L.O := by
  classical
  obtain ⟨n, b, hbint, hbspan⟩ := intSpan' F E
  obtain ⟨α, hα⟩ := local_span_holds F E sig p L n b hbspan x
  choose s hs0 hsO hsa using fun i => bounded_Fp (L := L) (α i)
  have hbO : ∀ i, L.ιE (b i) ∈ L.O := by
    intro i
    have := local_integral_of_substitution F E sig p L 1 (b i) (by simp) (hbint i)
    simpa using this
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => hs0 i, Subring.prod_mem _ fun i _ => hsO i, ?_⟩
  rw [hα, Finset.mul_sum]
  refine L.O.sum_mem fun i _ => ?_
  have e : algebraMap L.Fp L.Ep (∏ j, s j) * (α i • L.ιE (b i)) =
      algebraMap L.Fp L.Ep ((∏ j ∈ Finset.univ.erase i, s j) * (s i * α i)) * L.ιE (b i) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    ring_nf
  rw [e]
  exact L.O.mul_mem (alg_mem_O (Subring.mul_mem _ (Subring.prod_mem _ fun j _ => hsO j) (hsa i))) (hbO i)
end Formalism.L2.SG.Pf.ProdEApprox
