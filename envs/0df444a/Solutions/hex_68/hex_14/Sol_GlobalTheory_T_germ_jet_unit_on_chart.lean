-- Prove2me | solution 1 for GlobalTheory.T.germ_jet_unit_on_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:30:22.787696+00:00
-- url     : https://prove2.me/submissions/09e7ec6b-7b2a-41d9-80d5-e712e49791d5

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetUnitOnChart
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_20.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermJetUnitOnChartStatement
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Pf_frame_test_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (X0 : Scheme.{0}) (t : SAB H X0) (k : Type) [Field k] (p : ℕ) (x : Sp k ⟶ X0) (d : ℕ) (g : GermAt t x d) (w : Fin d → k) (m : ℕ) (j₀ : t.PP.L.ι), ⊤ ≤ (1 : overAt x k ⟶ t.G).left ⁻¹ᵁ t.PP.L.U j₀ → ∃ e₀ : (Jet (Jet k (Fin 1 × Fin d) m) Unit p)ˣ, (jetAug : Jet (Jet k (Fin 1 × Fin d) m) Unit p →ₐ[Jet k (Fin 1 × Fin d) m] Jet k (Fin 1 × Fin d) m) e₀ = 1 ∧ ∀ (z : Sp (Jet (Jet k (Fin 1 × Fin d) m) Unit p)) (J : (Sp (Jet (Jet k (Fin 1 × Fin d) m) Unit p) ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J → (∀ ψ : Sp (Jet (Jet k (Fin 1 × Fin d) m) Unit p) ⟶ t.G.left, ψ z ∈ t.PP.L.U j₀ → J ψ = j₀) → val (g.e (p + m + 1)) (homAt x (jq w p m)).left z J = gm (𝟙 _) z ⊤ (unitΓ e₀) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Coc.Pf.frame_test_unit | exact GlobalTheory.CompanionTheory.Ar.Coc.Pf.frame_test_unit | (intros; apply GlobalTheory.CompanionTheory.Ar.Coc.Pf.frame_test_unit <;> assumption)
end _root_.GlobalTheory.T
