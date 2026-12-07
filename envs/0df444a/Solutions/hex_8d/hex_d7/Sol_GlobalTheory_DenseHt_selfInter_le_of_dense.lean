-- Prove2me | solution 1 for GlobalTheory.DenseHt.selfInter_le_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:25.135701+00:00
-- url     : https://prove2.me/submissions/f12e42c0-2fbd-4699-bcd7-bd655192494c

import Mathlib
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_76.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBoundStatement
import Definitions.hex_57.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmall
import Theorems.hex_2f.hex_aa.Thm_GlobalTheory_DenseHt_nonzeroLocus_nonempty
import Theorems.hex_15.hex_47.Thm_GlobalTheory_DenseHt_exists_small_of_pos
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_03.hex_1c.Thm_GlobalTheory_Published_ArCalc_arShift
import Theorems.hex_17.hex_27.Thm_GlobalTheory_T_small_section_height_lower_bound
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open GlobalTheory GlobalTheory.DenseHt
namespace GlobalTheory.DenseHt
theorem _root_.solution : GlobalTheory.Published.VolGe → GlobalTheory.Published.ArCalc → ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ), IsArithVar p D → ∀ (L : HermLB p) (a e : ℝ), L.SemiPos D → NefFib L → L.IsSelfInter a → Dense {x : X | IsAlgPt x ∧ ∃ b, IsPtHt L x b ∧ b ≤ e} → a ≤ ((D : ℝ) + 1) * e * gdeg L D := by
  intro hV hC k _ X _ p D hp L a e hS hN ha hd
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc, hec⟩ : ∃ c : ℝ, ((D : ℝ) + 1) * c * gdeg L D < a ∧ e < c := by
    have hcont : Continuous fun c : ℝ => ((D : ℝ) + 1) * c * gdeg L D := by fun_prop
    have h1 : ∀ᶠ c in 𝓝[>] e, ((D : ℝ) + 1) * c * gdeg L D < a :=
      nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const hlt)
    exact (h1.and self_mem_nhdsWithin).exists
  have h1 := hC.arShift k X p D hp L a (-c) ha
  have h2 := hV k X p D hp (L.shift (fun _ => -c) fun _ => rfl) _ hN (hS.shift _ _) h1
  have h3 : 0 < arVol (L.shift (fun _ => -c) fun _ => rfl) D := by
    refine lt_of_lt_of_le ?_ h2
    exact_mod_cast (by linarith : 0 < a + ((D : ℝ) + 1) * (-c) * gdeg L D)
  obtain ⟨m, hm, s, hs, hs0⟩ := exists_small_of_pos _ D h3
  obtain ⟨x, hx, hx1, b, hb, hbe⟩ :=
    hd.inter_open_nonempty _ (Out.nonzeroLocus s).isOpen (nonzeroLocus_nonempty s hs0)
  have := GlobalTheory.T.small_section_height_lower_bound k X p D hp L m c b x s hm hs hx hx1 hb
  linarith
end GlobalTheory.DenseHt
