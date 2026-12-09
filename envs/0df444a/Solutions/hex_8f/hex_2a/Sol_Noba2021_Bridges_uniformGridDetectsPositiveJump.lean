-- Prove2me | solution 1 for Noba2021.Bridges.uniformGridDetectsPositiveJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:14:23.824288+00:00
-- url     : https://prove2.me/submissions/ca294424-53d5-40d5-8265-b4974cb0557c

import Theorems.hex_4a.hex_51.Thm_Noba2021_Bridges_noUpwardJumpUniformLocalRise
import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution (f L : ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (L x))) (h0 : f 0≤L 0) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    (∃ s ∈ Ioc (0:ℝ) T, L s<f s) ↔
      ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
        1/((m:ℝ)+1)< f (((i:ℝ)+1)*δ n)-f ((i:ℝ)*δ n) := by
  dsimp only
  let δ (n : ℕ) := T/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hd0 (n : ℕ) : 0<δ n := by unfold δ; positivity
  constructor
  · rintro ⟨s,hs,hJ⟩
    let k (n : ℕ) := ⌈s/δ n⌉₊-1
    have H := Noba2021.Bridges.uniformTimeGridEndpointLimits T s hT hs
    have hL := (hl s).comp H.1
    have hR := (hr s).tendsto.comp H.2
    have hD := hR.sub hL
    have hM := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show 0<f s-L s from sub_pos.mpr hJ))
    obtain ⟨m,hm⟩ := hM.exists
    refine ⟨m,?_⟩
    apply Eventually.frequently
    filter_upwards [hD.eventually (lt_mem_nhds hm)] with n hn
    exact ⟨k n,(Noba2021.Bridges.uniformTimeGridCell T s hT hs n).1,hn⟩
  · rintro ⟨m,hm⟩
    by_contra hn
    have hNo (s : ℝ) (hs : s∈Icc (0:ℝ) T) : f s≤L s := by
      rcases eq_or_lt_of_le hs.1 with h|h
      · simpa only [← h] using h0
      · by_contra! hJ
        exact hn ⟨s,⟨h,hs.2⟩,hJ⟩
    obtain ⟨η,hη,hSmall⟩ := Noba2021.Bridges.noUpwardJumpUniformLocalRise f L T hr hl hNo
      (1/((m:ℝ)+1)) (by positivity)
    have hMesh := hδ.eventually (gt_mem_nhds hη)
    obtain ⟨n,hCase,hSize⟩ := (hm.and_eventually hMesh).exists
    obtain ⟨i,hi,hRise⟩ := hCase
    let s := (i:ℝ)*δ n
    let t := ((i:ℝ)+1)*δ n
    have hlen : t-s=δ n := by unfold s t; ring
    have hEnd : ((n:ℝ)+1)*δ n=T := by unfold δ; field_simp [show (n:ℝ)+1≠0 by positivity]
    have hComp : (i:ℝ)+1≤(n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (by omega : i≤n)
    have hst : s≤t := by linarith [hd0 n]
    have hS0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (hd0 n).le
    have hT1 : t ≤ T := (mul_le_mul_of_nonneg_right hComp (hd0 n).le).trans_eq hEnd
    have H := hSmall s t ⟨hS0,hst.trans hT1⟩ ⟨hS0.trans hst,hT1⟩ hst (by rwa [hlen])
    exact H.not_gt hRise
