-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.brPROJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:27:43.754858+00:00
-- url     : https://prove2.me/submissions/86ec5205-7317-46f9-8f09-11056c050c37

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Theorems.hex_81.hex_1b.Thm_Formalism_MainNotions_PlaneGram_br_proj_iff
import Theorems.hex_b1.hex_fe.Thm_Formalism_MainNotions_PlaneGram_br_glAct_single
import Theorems.hex_5d.hex_6c.Thm_Formalism_MainNotions_PlaneGram_br_le_vBB_smul
import Theorems.hex_9b.hex_a5.Thm_Formalism_MainNotions_PlaneGram_br_v_inv
import Theorems.hex_0d.hex_24.Thm_Formalism_MainNotions_PlaneGram_br_exists_v
import Theorems.hex_7d.hex_1c.Thm_Formalism_MainNotions_PlaneGram_br_le_add_of_forall
import Theorems.hex_8f.hex_f6.Thm_Formalism_MainNotions_PlaneGram_br_exp_le
import Theorems.hex_60.hex_08.Thm_Formalism_MainNotions_PlaneGram_geQ_vBB_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (S0 : UniformizedDVR p O) [CharZero (KK O)] (h4 : Formalism.MainNotions.PlaneGramData.FockProjectorAtRing p O) :
    PROJ (KK O) (vQ p S0) p 1 := by
  classical
  intro hD L _ _ sg r _ d S th
  have hp : p.Prime := hD.prime
  obtain ⟨⟨π0, hπ0⟩, hall⟩ := h4 r L (⟨sg⟩ : Letters L) d (↑S : Set L) th
  refine ⟨⟨π0, (br_proj_iff sg S d th π0).mpr hπ0⟩, fun π hπ => ?_⟩
  obtain ⟨hcomm, hBB⟩ := hall π ((br_proj_iff sg S d th π).mp hπ)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hiS a F hF
    have hdis : Disjoint (↑S : Set L) ({i} : Set L) := by
      rw [Set.disjoint_singleton_right]; exact fun h => hiS (Finset.mem_coe.mp h)
    have := (hcomm {i} (Or.inr hdis)).1 a a F hF
    rw [br_glAct_single (⟨sg⟩ : Letters L) i hi, br_glAct_single (⟨sg⟩ : Letters L) i hi] at this
    exact this
  · intro S' hS' th' π' hπ' F hF
    have hS'' : (↑S : Set L) ⊆ (↑S' : Set L) ∨ Disjoint (↑S : Set L) (↑S' : Set L) := by
      rcases hS' with h | h
      · exact Or.inl (Finset.coe_subset.mpr h)
      · exact Or.inr (Finset.disjoint_coe.mpr h)
    exact (hcomm _ hS'').2 th' π' ((br_proj_iff sg S' d th' π').mp hπ') F hF
  · intro F hF
    refine br_le_add_of_forall _ _ _ fun t ht => ?_
    obtain ⟨c, hc⟩ := br_exists_v (vQ p S0) hD.vp ⌈-t⌉
    have hcF : c • F ∈ Pol (KK O) r d := Submodule.smul_mem _ _ hF
    have h1 := br_le_vBB_smul (vQ p S0) c _ hc t F ht
    have hN1 : -t ≤ (⌈-t⌉ : ℝ) := Int.le_ceil _
    have hN2 : (⌈-t⌉ : ℝ) < -t + 1 := Int.ceil_lt_add_one _
    have hin : InBB (O := O) p (c • F) := by
      have h2 : Formalism.MainNotions.PlaneGramData.geQ (Formalism.MainNotions.G.vBB (O := O) p (c • F)) 0 := by
        rw [geQ_vBB_iff hp S0]
        refine le_trans ?_ h1
        rw [WithTop.coe_le_coe]
        push_cast
        linarith
      unfold InBB
      generalize Formalism.MainNotions.G.vBB (O := O) p (c • F) = y at h2
      induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe q =>
        have := h2 q rfl
        have e0 : (0 : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) := rfl
        rw [e0, WithTop.coe_le_coe]
        exact_mod_cast this
    have h3 := hBB (c • F) hcF hin
    rw [geQ_vBB_iff hp S0, map_smul] at h3
    have h4' := br_le_vBB_smul (vQ p S0) c⁻¹ _ (br_v_inv _ c _ hc) _ _ h3
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [AddValuation.map_zero] at hc
      exact WithTop.coe_ne_top hc.symm
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h4'
    refine le_trans ?_ h4'
    rw [WithTop.coe_le_coe]
    have hdeg : degIn d (↑S : Set L) ≤ ∑ i, d i := by
      unfold degIn
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
    have hnum := br_exp_le hp.two_le (NeZero.one_le (n := r)) _ _ hdeg
    push_cast
    linarith
end Formalism.MainNotions.PlaneGram
