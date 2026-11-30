-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_exists_pow_mul_mem_ampleRing_ca2e319bb849
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T09:02:56.928555+00:00
-- url     : https://prove2.me/submissions/c81239b5-13af-4102-b3c7-e7dc37169748

import Mathlib
import Definitions.hex_7f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsJoin
import Definitions.hex_c5.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefPlusAmple
import Definitions.hex_cf.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleTwistGenerated
import Theorems.hex_9d.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_mem_chartRing_mul_pow_34215a6d5d99
import Theorems.hex_fd.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ampleChart_mul_65e82fd4e0bb
import Theorems.hex_99.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_ampleChart_of_mem_chartRing_4fd891325c2e
import Theorems.hex_70.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ampleChart_pow_ff3b4f7f14e7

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
open MvPolynomial
open scoped Pointwise
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution {L : SubSystem k x Ω} {hl b c : Ω} {J : Chart x}
    (hb : b ∈ ampleRing L 1 hl)
    (hbJ : ∀ I : Chart x, ∃ e : ℕ,
      b ^ e * (xProd I ^ J.1.card / xProd J ^ I.1.card) ∈ ampleChart L 1 hl I)
    (hc : c ∈ chartRing k x J) : ∃ E : ℕ, b ^ E * c ∈ ampleRing L 1 hl := by
  classical
  have hI : ∀ I : Chart x, ∃ E₀ : ℕ, ∀ E, E₀ ≤ E → b ^ E * c ∈ ampleChart L 1 hl I := by
    intro I
    obtain ⟨e, he⟩ := hbJ I
    obtain ⟨c', m, hc', hcc⟩ := exists_mem_chartRing_mul_pow I J hc
    have hbI : b ∈ ampleChart L 1 hl I := Set.mem_iInter.mp hb I
    refine ⟨e * m, fun E hE => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hE
    have h4 : b ^ (e * m + d) * c =
        b ^ d * (c' * (b ^ e * (xProd I ^ J.1.card / xProd J ^ I.1.card)) ^ m) := by
      rw [hcc]; ring
    rw [h4]
    exact ampleChart_mul (ampleChart_pow hbI d)
      (ampleChart_mul (mem_ampleChart_of_mem_chartRing hc') (ampleChart_pow he m))
  choose E₀ hE₀ using hI
  exact ⟨∑ I, E₀ I, Set.mem_iInter.mpr fun I =>
    hE₀ I _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ I))⟩
end GroundTheory.Heights₂.Heights.Kleiman
