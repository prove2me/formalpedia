-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.secSp_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:05.850995+00:00
-- url     : https://prove2.me/submissions/7d362ab0-fdbe-48e7-a916-bed7ddfb0c3b

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
theorem solution (h : K₁ ≤ K.comap j) {s : P → G₁} (hs : ∀ p, j (s p) = p)
    (hsK : ∀ p : P, (p : G) ∈ K → s p ∈ K₁) (ρ : K →* (W →L[ℂ] W)) :
    secSp K₁ (P.comap j) (c ∘ j) (ρ.comp (kj j h)) = secSp K P c ρ := by
  ext w
  constructor
  · intro hw r hr
    have hm : s ⟨r, hr⟩ ∈ K₁ := hsK ⟨r, hr⟩ r.2
    have h1 := hw ⟨s ⟨r, hr⟩, hm⟩ (by
      show j (s ⟨r, hr⟩) ∈ P
      rw [hs]
      exact hr)
    have h2 : kj j h ⟨s ⟨r, hr⟩, hm⟩ = r := Subtype.ext (hs _)
    have h3 : (c ∘ j) (s ⟨r, hr⟩) = c r := by
      show c (j _) = _
      rw [hs]
    simp only [MonoidHom.comp_apply, h2] at h1
    rwa [h3] at h1
  · intro hw r hr
    exact hw (kj j h r) hr
