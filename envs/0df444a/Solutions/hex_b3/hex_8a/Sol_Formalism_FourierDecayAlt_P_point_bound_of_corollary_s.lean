-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.point_bound_of_corollary_s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:16:36.67009+00:00
-- url     : https://prove2.me/submissions/edfa82aa-dd33-4ca5-82a5-ec8707b6d84f

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Theorems.hex_60.hex_2e.Thm_Formalism_FourierDecayAlt_P_TBBx2_finite_words
import Theorems.hex_51.hex_5d.Thm_Formalism_FourierDecayAlt_P_TBBx2_Ew_nil
import Theorems.hex_03.hex_fc.Thm_Formalism_FourierDecayAlt_P_TBBx2_Ew_cut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Formalism.FourierDecayAlt Filter Topology
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : TBB.PtBoundOfCorS := by
  intro Wp Wq _ _ _ _ _ _ P p nn χ F Y Λ K N C₂ κ₀ hC₂ hκ hnn hCorS hV hLim γ hγ hG
  obtain ⟨ε₀, hε₀, hCS⟩ := hCorS
  have hc0 : 0 ≤ (C₂ * Λ ^ 2) ^ (P.r + 1) := pow_nonneg (mul_nonneg hC₂ (sq_nonneg _)) _
  have hSfin : ({w | TBB.AdmW P p.l0 Y w ∧ w.length ≤ N} : Set (List C.Letter)).Finite := by
    have hA : ((fun y => ((true, y) : C.Letter)) '' (Y : Set ℝ) ∪
        (fun y => ((false, y + 1) : C.Letter)) '' (Y : Set ℝ)).Finite :=
      (Y.finite_toSet.image _).union (Y.finite_toSet.image _)
    refine (Formalism.FourierDecayAlt.P.TBBx2.finite_words _ hA N).subset ?_
    rintro w ⟨⟨_, hw⟩, hlen⟩
    refine ⟨hlen, fun l hl => ?_⟩
    obtain ⟨y, hy, h | h⟩ := hw l hl
    · exact Or.inl ⟨y, hy, h.symm⟩
    · exact Or.inr ⟨y, hy, h.symm⟩
  have hδ : 0 < min ε₀ (TBB.Gp p γ) := lt_min hε₀ hG
  have hclaim : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w ∈ ({w | TBB.AdmW P p.l0 Y w ∧ w.length ≤ N} : Set (List C.Letter)), TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ ≤ (C₂ * Λ ^ 2) ^ (P.r + 1) * TBB.Ew p nn (D.cutF p.T.base χ F ε) 0 w [] := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε h1 h2
    have h1' : 0 < ε := h1
    have h2' : ε < min ε₀ (TBB.Gp p γ) := h2
    obtain ⟨w', hext, hle⟩ := hCS ε h1' (le_of_lt (lt_of_lt_of_le h2' (min_le_left _ _))) γ hγ
    refine ⟨w', And.intro (And.intro hext.1 ?_) hext.2.1, ?_⟩
    · obtain ⟨L, hL, -, hLl⟩ := hext.2.2
      rw [hL, List.append_nil]
      exact hLl
    · rw [Formalism.FourierDecayAlt.P.TBBx2.Ew_cut p nn χ F hV ε h1' γ hγ
        (le_of_lt (lt_of_lt_of_le h2' (min_le_right _ _)))] at hle
      rw [Formalism.FourierDecayAlt.P.TBBx2.Ew_nil p nn F (P.r + 1) γ] at hle
      exact hle
  have hfreq : ∃ w ∈ ({w | TBB.AdmW P p.l0 Y w ∧ w.length ≤ N} : Set (List C.Letter)), ∃ᶠ ε in 𝓝[>] (0 : ℝ), TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ ≤ (C₂ * Λ ^ 2) ^ (P.r + 1) * TBB.Ew p nn (D.cutF p.T.base χ F ε) 0 w [] := by
    by_contra hcon
    push_neg at hcon
    have hall := (Filter.eventually_all_finite hSfin).mpr hcon
    obtain ⟨ε, ⟨w, hw, hle⟩, hall'⟩ := (hclaim.and hall).exists
    first
      | exact absurd hle (not_le.mpr (hall' w hw))
      | exact hall' w hw hle
  obtain ⟨w, hw, hfw⟩ := hfreq
  have hlim := hLim w hw.1 hw.2
  rcases eq_or_lt_of_le hc0 with hc | hc
  · obtain ⟨ε, hε⟩ := hfw.exists
    rw [← hc, zero_mul] at hε
    rw [ENNReal.ofReal_of_nonpos hε]
    exact zero_le
  · have hcne : (C₂ * Λ ^ 2) ^ (P.r + 1) ≠ 0 := hc.ne'
    have h3 : ENNReal.ofReal (TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ / (C₂ * Λ ^ 2) ^ (P.r + 1)) ≤
        Filter.limsup (fun ε : ℝ => ENNReal.ofReal (TBB.Ew p nn (D.cutF p.T.base χ F ε) 0 w [])) (𝓝[>] 0) := by
      apply Filter.le_limsup_of_frequently_le'
      refine hfw.mono fun ε hε => ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hc]
      linarith
    calc ENNReal.ofReal (TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ) = ENNReal.ofReal ((C₂ * Λ ^ 2) ^ (P.r + 1)) * ENNReal.ofReal (TBB.Ew p (fun _ => 1) F (P.r + 1) [] γ / (C₂ * Λ ^ 2) ^ (P.r + 1)) := by
          rw [← ENNReal.ofReal_mul hc0]
          congr 1
          field_simp
      _ ≤ ENNReal.ofReal ((C₂ * Λ ^ 2) ^ (P.r + 1)) * (ENNReal.ofReal κ₀ * TBB.jN2 p F) := by
          gcongr
          exact h3.trans hlim
      _ = ENNReal.ofReal (κ₀ * (C₂ * Λ ^ 2) ^ (P.r + 1)) * TBB.jN2 p F := by
          rw [ENNReal.ofReal_mul hκ.le]
          ring
end Formalism.FourierDecayAlt.P
