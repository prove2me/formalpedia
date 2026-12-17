-- Prove2me | solution 1 for GlobalTheory.CoverNorm.Norms.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:07:23.306185+00:00
-- url     : https://prove2.me/submissions/d0b385cb-0eb9-42e1-86e2-d515df966ca3

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CoverNorm
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.CoverNorm
namespace Norms
theorem _root_.solution {V : Cover Y} {L : HermLB V.p} {f f' : Y.X → Y.Fn} {a a' : ∀ σ : F →+* ℂ, Pts Y σ → ℝ}
    {l l' : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ} (h : Norms V L f a l) (hf : ∀ x, f x = f' x)
    (ha : ∀ σ y, a σ y = a' σ y) (hl : ∀ v e y, l v e y = l' v e y) : Norms V L f' a' l' := by
  obtain rfl : f = f' := funext hf
  obtain rfl : a = a' := funext₂ ha
  obtain rfl : l = l' := funext₃ hl
  exact h
end Norms
end GlobalTheory.CoverNorm
