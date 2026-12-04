-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.weylLatticeDescent_of_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:17:06.075858+00:00
-- url     : https://prove2.me/submissions/3f49bf29-7468-4537-97e7-c14433ef5461

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Theorems.hex_78.hex_f7.Thm_Formalism_L2_G_RelativeIndexFlags_Core_span_to_int
import Theorems.hex_13.hex_d4.Thm_Formalism_L2_G_RelativeIndexFlags_Core_int_to_span
import Theorems.hex_fa.hex_51.Thm_Formalism_L2_G_RelativeIndexFlags_Core_gl_map_det
import Theorems.hex_e8.hex_52.Thm_Formalism_L2_G_RelativeIndexFlags_Core_mem_htupW_iff
import Theorems.hex_d7.hex_cc.Thm_Formalism_L2_G_evC_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags.Core
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (hD : DescVal)
    (hodd : ∀ (m : ℕ) (lam : Fin (m + 1) → ℤ), Antitone lam → OddFact (K := ℂ) ℤ m lam) : WeylLatticeDescent := by
  intro p O Kf _ _ _ _ _ P Tau _ n LL _ h pos G embLL e R0 hfr hR0 lam hw M N L HL Q
  subst h
  unfold CoreAt
  rw [mem_htupW_iff P rfl pos N hD hfr e R0 hR0 L HL Q]
  constructor
  · intro hQ
    exact span_to_int P pos lam M N embLL hodd hw G R0 Q hQ
  · rintro ⟨Pp, hPp, hev⟩
    obtain ⟨Q', hQ', hev'⟩ := int_to_span P pos lam M N embLL hodd hw G R0 Pp hPp
    have h0 := Formalism.L2.G.evC_inj P rfl pos G (mcOf M embLL) (fun τ => gl_map_det embLL (M τ))
      (map embLL Q - map embLL Q') (by
        funext z
        rw [map_sub, Pi.sub_apply, hev z, hev' z, sub_self]
        rfl)
    have h1 : Q = Q' := map_injective embLL embLL.injective (sub_eq_zero.1 h0)
    rw [h1]; exact hQ'
end Formalism.L2.G.RelativeIndexFlags
