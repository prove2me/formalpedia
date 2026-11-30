-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_G_bdry_343c7e9a6a18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:59.279021+00:00
-- url     : https://prove2.me/submissions/d391ca26-95d5-4aa0-997d-ca97de7ed310

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_76.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_gm_zero_778d49cf69e2
import Theorems.hex_bd.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Gm_d_99c186f14370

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
theorem _root_.solution (i : ℕ) (s : Cech.Cochain (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) i)
    (hs : s ∈ Cech.Cdeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀)) (degLoc (twGraded η M₀) c) i)
    (hb : s ∈ Cech.bdryDeg (locSys (MvPolynomial (Fin (r + 1)) S) N (TwM η M₀))
      (degLoc (twGraded η M₀) c) locResS i) :
    Gm η M₀ n c hG hB i s hs ∈ Cech.bdry (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K))
      ((G.twist (B.pow n)).twist (twistSys S x c)).res i := by
  cases i with
  | zero =>
    have h0 : s = 0 := by
      change s ∈ (⊥ : Submodule (MvPolynomial (Fin (r + 1)) S) _) at hb
      exact (Submodule.mem_bot _).mp hb
    subst h0
    have : Gm η M₀ n c hG hB 0 0 hs = 0 := funext fun K => Subtype.ext (gm_zero η M₀ n c 0 K)
    rw [this]
    exact Submodule.zero_mem _
  | succ i =>
    obtain ⟨s', hs', rfl⟩ := Submodule.mem_map.mp hb
    rw [Gm_d η M₀ n c hG hB i s' hs' hs]
    exact LinearMap.mem_range_self _ _
end GroundTheory.Heights₂.Heights.Kleiman
