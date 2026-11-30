-- Prove2me | solution 1 for LateralTheory.KummerTheory.RedKerPf.eGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:57.425726+00:00
-- url     : https://prove2.me/submissions/05d59771-d1bc-4495-b39a-e54c19a77710

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_ab.hex_f3.Def_Development_EtaleCohomology_KummerTheory_RedKerPf
import Theorems.hex_d0.hex_c3.Thm_LateralTheory_KummerTheory_RedKerPf_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedKerPf
open LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.RedKerPf
theorem _root_.solution (hT : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyGenerated)
    (Q e q : ℕ) [NeZero Q] (hQ : Q = e * q) (i : ℤ)
    (V : Scheme.{0}) [Nonempty V] (ζ : Prim Q Γ(V, ⊤)) (c : ℕ) :
    e • (c • genZ i ζ) = 0 ↔ q ∣ c := by
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exact absurd (by rw [hQ, h, zero_mul]) (NeZero.ne Q)
    · exact h
  rw [← mul_smul]
  constructor
  · intro h
    have := (hT Q i).2.2.1 V ζ (e * c) h
    rw [hQ] at this
    exact (Nat.mul_dvd_mul_iff_left he).1 this
  · rintro ⟨k, rfl⟩
    have : e * (q * k) = Q * k := by rw [hQ]; ring
    rw [this, mul_comm, mul_smul, kill, smul_zero]
end LateralTheory.KummerTheory.RedKerPf
