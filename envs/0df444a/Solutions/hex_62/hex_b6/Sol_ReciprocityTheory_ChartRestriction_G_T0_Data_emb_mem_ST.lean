-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.emb_mem_ST
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:34.723995+00:00
-- url     : https://prove2.me/submissions/e75e67fe-cf27-4e85-9f57-54ad9dd89a2e

import Definitions.hex_ca.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_KTFiniteDimensional
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
import Theorems.hex_e6.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_sH_rel
import Theorems.hex_1e.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_emb_sH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField MvPolynomial
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
variable (hd : d.AxH 𝒜) (h : d.S1) (c : ι) (sg : K →+* ℂ) (pt : TVar d.D d.N → ℂ)
  (hpt : ∀ q : MvPolynomial (TVar d.D d.N) K, q ≠ 0 → eval₂ sg pt q ≠ 0)
include hd
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (σ : OmS (Ω c) d.D d.N →+* ℂ) (hσ : σ.comp (d.KTtoS h c) = tauPev sg pt hpt) :
    σ.comp (algebraMap (Ω c) (OmS (Ω c) d.D d.N)) ∈ d.ST c sg (fun i j => pt (i.succ, j)) := by
  refine ⟨?_, fun i => ?_⟩
  · show (σ.comp (algebraMap (Ω c) (OmS (Ω c) d.D d.N))).comp (algebraMap K (Ω c)) = sg
    refine RingHom.ext fun a => ?_
    have h1 := d.emb_sH h c sg pt hpt σ hσ (C a)
    have h2 := (d.sH c).commutes a
    rw [MvPolynomial.algebraMap_eq] at h2
    rw [h2, eval₂_C] at h1
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact h1
  · have h2 := congrArg σ (d.sH_rel hd c i)
    rw [map_sum, map_zero] at h2
    simp only [map_mul, d.emb_sH h c sg pt hpt σ hσ, eval₂_X] at h2
    simpa only [RingHom.comp_apply] using h2
end ReciprocityTheory.ChartRestriction.G.T0.Data
