-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:34.476136+00:00
-- url     : https://prove2.me/submissions/87f35f0f-528c-43c2-96bc-cdda4743941e

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
import Theorems.hex_31.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_comap_map_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
open GroundTheory.Heights₂.Heights.Inter.CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.CentreOverW
theorem _root_.solution {A : Type*} [CommRing A] [IsNoetherianRing A] {Q Y W : Ideal A}
    [Q.IsPrime] [Y.IsPrime] {s : A} (hW : W ∈ (Q ⊔ Ideal.span {s}).minimalPrimes) (hQY : Q ≤ Y) (hYW : Y ≤ W) :
    Y = Q ∨ Y = W := by
  have := hW.1.1
  have hQW : Q ≤ W := le_sup_left.trans hW.1.2
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hH := Ideal.map_height_le_one_of_mem_minimalPrimes hW
  have : (Y.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hQY)
  have : (W.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hQW)
  have : (⊥ : Ideal (A ⧸ Q)).IsPrime := Ideal.isPrime_bot
  have hb : (⊥ : Ideal (A ⧸ Q)) < Y.map (Ideal.Quotient.mk Q) := by
    refine bot_lt_iff_ne_bot.mpr fun e => h1 ?_
    rw [← Ideal.comap_map_mk hQY, e, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hYW' : Y.map (Ideal.Quotient.mk Q) < W.map (Ideal.Quotient.mk Q) := by
    refine lt_of_le_of_ne (Ideal.map_mono hYW) fun e => h2 ?_
    rw [← Ideal.comap_map_mk hQY, e, Ideal.comap_map_mk hQW]
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime hb
  have e2 := (Ideal.height_add_one_le_of_lt_of_isPrime hYW').trans hH
  have e3 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add (le_add_self.trans e1) le_rfl).trans e2
  exact absurd e3 (by decide)
end GroundTheory.Heights₂.Heights.Inter.CentreOverW
