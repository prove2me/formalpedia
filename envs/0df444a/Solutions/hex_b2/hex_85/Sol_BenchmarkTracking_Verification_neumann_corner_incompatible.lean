-- Prove2me | solution 1 for BenchmarkTracking.Verification.neumann_corner_incompatible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:56:12.175477+00:00
-- url     : https://prove2.me/submissions/d2cd55c6-b016-4004-9c27-01376a82ff95

import Mathlib
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis

open Set Filter Topology

namespace BenchmarkTracking.Verification.Corner

theorem uQ : UniqueDiffOn ℝ (Ici (0:ℝ) ×ˢ Ici (0:ℝ)) :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

theorem cl_int_Q {x : ℝ × ℝ} (hx : x ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) :
    x ∈ closure (interior (Ici (0:ℝ) ×ˢ Ici (0:ℝ))) := by
  rw [interior_prod_eq, interior_Ici, closure_prod_eq, closure_Ioi]
  exact hx

/-- the section `r' ↦ F(r', h)` has derivative `DF(r,h)(1,0)` within `[0,∞)` -/
theorem sec_r {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {r h : ℝ} (hh : 0 ≤ h)
    (hF : HasFDerivWithinAt F L (Ici 0 ×ˢ Ici 0) (r, h)) :
    HasDerivWithinAt (fun r' => F (r', h)) (L (1, 0)) (Ici 0) r := by
  have h1 : HasDerivWithinAt (fun r' : ℝ => (r', h)) ((1:ℝ), (0:ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ h)
  exact hF.comp_hasDerivWithinAt r h1 (fun x hx => mk_mem_prod hx (mem_Ici.mpr hh))

/-- the section `h' ↦ F(r, h')` has derivative `DF(r,h)(0,1)` within `[0,∞)` -/
theorem sec_h {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {r h : ℝ} (hr : 0 ≤ r)
    (hF : HasFDerivWithinAt F L (Ici 0 ×ˢ Ici 0) (r, h)) :
    HasDerivWithinAt (fun h' => F (r, h')) (L (0, 1)) (Ici 0) h := by
  have h1 : HasDerivWithinAt (fun h' : ℝ => (r, h')) ((0:ℝ), (1:ℝ)) (Ici 0) h :=
    (hasDerivWithinAt_const h _ r).prodMk (hasDerivWithinAt_id h _)
  exact hF.comp_hasDerivWithinAt h h1 (fun x hx => mk_mem_prod (mem_Ici.mpr hr) hx)

/-- the same for a function with values in continuous linear maps, evaluated at a fixed vector -/
theorem sec_r_clm {G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {L : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)} {r h : ℝ}
    (hh : 0 ≤ h) (hG : HasFDerivWithinAt G L (Ici 0 ×ˢ Ici 0) (r, h)) (v : ℝ × ℝ) :
    HasDerivWithinAt (fun r' => G (r', h) v) (L (1, 0) v) (Ici 0) r := by
  have h1 : HasDerivWithinAt (fun r' : ℝ => (r', h)) ((1:ℝ), (0:ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ h)
  have h2 := hG.comp_hasDerivWithinAt r h1 (fun x hx => mk_mem_prod hx (mem_Ici.mpr hh))
  have h3 := h2.clm_apply (hasDerivWithinAt_const r (Ici 0) v)
  simpa using h3

theorem sec_h_clm {G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {L : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)} {r h : ℝ}
    (hr : 0 ≤ r) (hG : HasFDerivWithinAt G L (Ici 0 ×ˢ Ici 0) (r, h)) (v : ℝ × ℝ) :
    HasDerivWithinAt (fun h' => G (r, h') v) (L (0, 1) v) (Ici 0) h := by
  have h1 : HasDerivWithinAt (fun h' : ℝ => (r, h')) ((0:ℝ), (1:ℝ)) (Ici 0) h :=
    (hasDerivWithinAt_const h _ r).prodMk (hasDerivWithinAt_id h _)
  have h2 := hG.comp_hasDerivWithinAt h h1 (fun x hx => mk_mem_prod (mem_Ici.mpr hr) hx)
  have h3 := h2.clm_apply (hasDerivWithinAt_const h (Ici 0) v)
  simpa using h3

end BenchmarkTracking.Verification.Corner

open BenchmarkTracking.Verification BenchmarkTracking.Verification.Corner in
theorem solution {f : ℝ → ℝ → ℝ} {β : ℝ}
    (hf : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ h : ℝ, 0 ≤ h → pd2₁ f (Ici 0) 0 h = 0)
    (h2 : ∀ r : ℝ, 0 ≤ r → pd2₂ f (Ici 0) r 0 = β * Real.exp (-r)) : β = 0 := by
  set F : ℝ × ℝ → ℝ := fun q => f q.1 q.2 with hFdef
  set Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0 with hQ
  set G := fderivWithin ℝ F Q with hG
  have h00 : ((0:ℝ), (0:ℝ)) ∈ Q := ⟨(mem_Ici.mpr le_rfl), (mem_Ici.mpr le_rfl)⟩
  have hdiff : DifferentiableOn ℝ F Q := hf.differentiableOn (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G Q := hf.fderivWithin uQ (by norm_num)
  have hGd : DifferentiableOn ℝ G Q := hG1.differentiableOn (by norm_num)
  set G' := fderivWithin ℝ G Q (0, 0) with hG'
  have hGa : HasFDerivWithinAt G G' Q (0, 0) := (hGd _ h00).hasFDerivWithinAt
  -- `G(0,h)(1,0) = f_r(0,h) = 0` for `h ≥ 0`
  have hk : ∀ h : ℝ, 0 ≤ h → G (0, h) (1, 0) = 0 := by
    intro h hh
    have hmem : ((0:ℝ), h) ∈ Q := ⟨(mem_Ici.mpr le_rfl), mem_Ici.mpr hh⟩
    have hd := sec_r hh (hdiff _ hmem).hasFDerivWithinAt
    have e := hd.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
    rw [← e]
    exact h1 h hh
  -- `G(r,0)(0,1) = f_h(r,0) = β e^{-r}` for `r ≥ 0`
  have hj : ∀ r : ℝ, 0 ≤ r → G (r, 0) (0, 1) = β * Real.exp (-r) := by
    intro r hr
    have hmem : (r, (0:ℝ)) ∈ Q := ⟨mem_Ici.mpr hr, (mem_Ici.mpr le_rfl)⟩
    have hd := sec_h hr (hdiff _ hmem).hasFDerivWithinAt
    have e := hd.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))
    rw [← e]
    exact h2 r hr
  -- differentiate along the two edges
  have e1 : G' (0, 1) (1, 0) = 0 := by
    have hA := sec_h_clm (le_refl (0:ℝ)) hGa (1, 0)
    have hB : HasDerivWithinAt (fun h' => G (0, h') (1, 0)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:ℝ)).congr (fun x hx => hk x hx) (hk 0 le_rfl)
    exact (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)).eq_deriv _ hA hB
  have e2 : G' (1, 0) (0, 1) = -β := by
    have hA := sec_r_clm (le_refl (0:ℝ)) hGa (0, 1)
    have hexp : HasDerivWithinAt (fun r : ℝ => β * Real.exp (-r)) (β * (Real.exp (-0) * -1))
        (Ici 0) 0 :=
      ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).hasDerivWithinAt.const_mul β
    have hB : HasDerivWithinAt (fun r' => G (r', 0) (0, 1)) (β * (Real.exp (-0) * -1)) (Ici 0) 0 :=
      hexp.congr (fun x hx => hj x hx) (hj 0 le_rfl)
    rw [(uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)).eq_deriv _ hA hB]
    simp
  -- symmetry of the second derivative at the corner
  have hsym : IsSymmSndFDerivWithinAt ℝ F Q (0, 0) :=
    (hf.contDiffWithinAt h00).isSymmSndFDerivWithinAt (by simp) uQ (cl_int_Q h00) h00
  have := hsym (1, 0) (0, 1)
  rw [← hG, ← hG', e2, e1] at this
  linarith

