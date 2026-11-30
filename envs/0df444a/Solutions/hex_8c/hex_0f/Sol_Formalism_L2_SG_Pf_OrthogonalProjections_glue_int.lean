-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrthogonalProjections.glue_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:35.021456+00:00
-- url     : https://prove2.me/submissions/3c5139a9-3231-498b-96e4-19525cf673b9

import Mathlib
import Definitions.hex_8e.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormMemOfDual
import Definitions.hex_5f.hex_5f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualLeGlue
import Theorems.hex_82.hex_11.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrthogonalProjections
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G6
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V} {hc : IsCompl U (orthK h U)}
  {M T Λ Λ₀ : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {P : Module.End (𝓞 K) (DiscMod h (orthK h U) T 𝔭)}
namespace Formalism.L2.SG.Pf.OrthogonalProjections
theorem _root_.solution (hs : h.IsSymm) (hd₀ : dualF h 𝔭 Λ₀ = Λ₀) (hP : FP P) {a b : V}
    (ha : a ∈ glue hc T 𝔭 Λ₀ P) (hb : b ∈ glue hc T 𝔭 Λ₀ P) :
    h a b ∈ locF 𝔭 (1 : Submodule (𝓞 K) K) := by
  obtain ⟨ba, hba, ya, hya, ca, hca, hUa, hPa⟩ := ha
  obtain ⟨bb, hbb, yb, hyb, cb, hcb, hUb, hPb⟩ := hb
  rw [split hs hc a b, ← hUa, ← hUb, ← hba, ← hbb]
  have hy : h (prO hc ya) (prO hc yb) = h ya yb - h ca cb := by
    rw [split hs hc ya yb, ← hca, ← hcb]
    ring
  rw [hy]
  have h1 : h ya yb ∈ locF 𝔭 (1 : Submodule (𝓞 K) K) := by
    have hmemd : yb ∈ dualF h 𝔭 Λ₀ := by
      rw [hd₀]
      exact hyb
    exact hmemd ya hya
  have h2 := hP ca cb ba bb hPa hPb
  have e : h ya yb - h ca cb + h ba bb = h ya yb + (h ba bb - h ca cb) := by ring
  rw [e]
  exact Submodule.add_mem _ h1 h2
end Formalism.L2.SG.Pf.OrthogonalProjections
