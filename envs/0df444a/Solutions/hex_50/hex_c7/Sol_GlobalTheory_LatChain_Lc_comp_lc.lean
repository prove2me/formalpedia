-- Prove2me | solution 1 for GlobalTheory.LatChain.Lc.comp_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:34.326073+00:00
-- url     : https://prove2.me/submissions/a808e087-4955-4748-8050-6c50f4a6a75a

import Mathlib
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatiosStatement
import Definitions.hex_53.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGeneratorsCohereNearPointStatement
import Definitions.hex_9d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinkedOfGeneratorMultiplication
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {R : Subring K} {σ τ : Type} [Fintype σ] [Fintype τ]
namespace GlobalTheory.LatChain
namespace Lc
theorem _root_.solution {f : σ → K} {g : τ → K} {a : K} (h : Lc R f a) (hf : ∀ s, Lc R g (f s)) : Lc R g a := by
  obtain ⟨α, hα, rfl⟩ := h
  choose β hβ e using hf
  refine ⟨fun t => ∑ s, α s * β s t, fun t => sum_mem fun s _ => mul_mem (hα s) (hβ s t), ?_⟩
  calc ∑ s, α s * f s = ∑ s, ∑ t, α s * β s t * g t := by simp_rw [e, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
end Lc
end GlobalTheory.LatChain
