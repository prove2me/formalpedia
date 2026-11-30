-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_gm_Fmap_9d58a2e12f36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:29.826329+00:00
-- url     : https://prove2.me/submissions/5372f9ac-835c-4968-a7f4-79253b4d17e3

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_66.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_cf__fun_26366876cc20
import Theorems.hex_98.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (i : ℕ) (t : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i)
    (K : Cech.Idx (support x) i) : gm η M₀ n c i (Fmap η M₀ n c hG hB i t) K = t K := by
  rw [gm, Fmap_pos η M₀ n c hG hB i t (upI K) K.1.2.2]
  exact cf_ιfun η M₀ n c hG hB (downI (upI K) K.1.2.2).1 _
end GroundTheory.Heights₂.Heights.Kleiman
