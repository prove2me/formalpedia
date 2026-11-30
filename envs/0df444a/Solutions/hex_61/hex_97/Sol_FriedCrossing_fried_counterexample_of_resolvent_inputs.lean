-- Prove2me | solution 1 for FriedCrossing.fried_counterexample_of_resolvent_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:18:33.570268+00:00
-- url     : https://prove2.me/submissions/90789ee9-6937-4d20-b4a8-64f61c1b7dcf

import Definitions.hex_a4.hex_7c.Def_B1s_cluster_from_resolvent_9_11
import Definitions.hex_17.hex_89.Def_B1s_fried_counterexample_main
import Theorems.hex_30.hex_2b.Thm_FriedCrossing_fried_counterexample_of_inputs
import Theorems.hex_a8.hex_9a.Thm_FriedCrossing_ClusterFrame_clusterC3_of_resolvent


set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology TwinRate FirstVariation Hadamard PureZeros Capstone OrderCount TorsionCore
  Derived Regularity Ledger Branch
open Scale ClusterFrame
set_option linter.unusedVariables false
namespace FriedCrossing
theorem _root_.solution
    {V₃ : Type*} [AddCommGroup V₃] [Module ℝ V₃]
    {S₁ S₂ : BanachScale.{0}}
    (F₁ : ResolventFamily S₁ Param) (J₁ : ComplexStructure S₁) (D₁ : FrameData S₁ 2)
    (F₂ : ResolventFamily S₂ Param) (J₂ : ComplexStructure S₂) (D₂ : FrameData S₂ 4)
    (sStar : ℝ → ℝ) (Bcc Bcψ Bψc Bψψ p : ℝ)
    -- [def] the frames are nondegenerate: det A(p) ≠ 0 (dual frame at (0,0), retracted parameters).
    (hdet₁ : ∀ q, (Amat F₁ J₁ D₁ q).det ≠ 0)
    (hdet₂ : ∀ q, (Amat F₂ J₂ D₂ q).det ≠ 0)
    -- [D] two independent states d₀f, I·d₀f at s*(θ) in the degree-1 cluster at g_hyp
    --     (rederivation A2); rank 2 = the type.
    (hstates : ∀ θ, ∃ v₁ v₂ : Fin 2 → ℝ, LinearIndependent ℝ ![v₁, v₂] ∧
      Matrix.mulVec (Mreal F₁ J₁ D₁ θ 0) v₁ = sStar θ • v₁ ∧
      Matrix.mulVec (Mreal F₁ J₁ D₁ θ 0) v₂ = sStar θ • v₂)
    (h422 : FirstVariation422 (Mτ (Mreal F₁ J₁ D₁)) Bcc Bcψ Bψc Bψψ p)
    (hr₀ : 0 < Bcc * p / (Bcc * Bψψ - Bcψ * Bψc))
    (hdouble : DoublePoint sStar)
    (hmirror : ∀ θ z, (Mreal F₂ J₂ D₂ θ 0).charpoly.eval z = (z - sStar θ) ^ 3 * (z + sStar θ))
    (hpinning : Pinned (Mreal F₁ J₁ D₁) (Mreal F₂ J₂ D₂))
    (hlocked : ∀ θ τ z, (Mreal F₁ J₁ D₁ θ τ).charpoly.eval z = 0 →
      (Mreal F₂ J₂ D₂ θ τ).charpoly.eval z = 0) :
    let M := Mreal F₁ J₁ D₁
    let A := Mreal F₂ J₂ D₂
    let a : ℝ → ℝ → ℝ := fun θ τ => (Ndiv M (Mτ M) sStar θ τ).trace
    let b : ℝ → ℝ → ℝ := fun θ τ => (Ndiv M (Mτ M) sStar θ τ).det
    let a' : ℝ → ℝ → ℝ := aτ M
    let b' : ℝ → ℝ → ℝ := bτ M sStar
    let e₁ : ℝ → ℝ → ℝ := E₁f M A
    let e₂ : ℝ → ℝ → ℝ := E₂f M A
    let e₂τ : ℝ → ℝ → ℝ := pτ e₂
    let z : ℝ → ℝ → ℝ := fun θ => zBranch (e₁ θ) (e₂ θ)
    let r₀ : ℝ := Bcc * p / (Bcc * Bψψ - Bcψ * Bψc)
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ θ₀ δ : ℝ, 0 < θ₀ ∧ 0 < δ ∧ ∀ θ, θ ≠ 0 → |θ| < θ₀ →
      ∀ (ζ₀ F : ℝ → ℝ) (c : Fin 5 → ℕ) (τR : ℝ),
        ∀ (hτR : τR ≠ 0),
        ∀ (hfactor : ZetaFactorization ζ₀ F (twin sStar a b θ) (z θ) δ),
        ∀ (hfried_off : ∀ τ, |τ| < δ → twin sStar a b θ τ ≠ 0 → ζ₀ τ = τR),
        ∀ (hexact : ∀ τ₀, |τ₀| < δ → twin sStar a b θ τ₀ = 0 →
          ∃ (f : resZero₁ M θ τ₀ →ₗ[ℝ] resZero₂ A θ τ₀) (g : resZero₂ A θ τ₀ →ₗ[ℝ] V₃),
            Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g),
        ∀ (hacyc : c 0 = 0 ∧ c 4 = 0),
        ∀ (hdual : c 3 = c 1),
        ∀ (hdims : ∀ τ₀, |τ₀| < δ → twin sStar a b θ τ₀ = 0 →
          c 1 = Module.finrank ℝ (resZero₁ M θ τ₀) ∧ c 2 = Module.finrank ℝ (resZero₂ A θ τ₀) ∧
          c 3 = Module.finrank ℝ V₃),
        ∃ σ, 0 < σ ∧ σ ≤ 2 * |sStar θ| / r₀ ∧ σ < δ ∧ twin sStar a b θ σ = 0 ∧
          (∀ τ, |τ| < δ → twin sStar a b θ τ = 0 → τ = σ) ∧
          zetaOrder c = 0 ∧
          HasDerivAt (z θ) (e₂τ θ σ / e₁ θ σ) σ ∧ 2 * r₀ < |e₂τ θ σ / e₁ θ σ| ∧
          |e₁ θ σ| ≤ K₁ * |θ| * σ ∧
          ∃ α ratio : ℝ, α ≠ 0 ∧ dtwin (a θ σ) (b θ σ) (a' θ σ) (b' θ σ) σ ≠ 0 ∧
            Tendsto (fun τ => twin sStar a b θ τ / z θ τ) (𝓝[≠] σ) (𝓝 ratio) ∧
            ratio = dtwin (a θ σ) (b θ σ) (a' θ σ) (b' θ σ) σ / α ∧ ratio ≠ 1 ∧
            ζ₀ σ = τR * ratio ∧ ζ₀ σ ≠ τR ∧
            refinedTorsion 1 (dtwin (a θ σ) (b θ σ) (a' θ σ) (b' θ σ) σ /
              (α - dtwin (a θ σ) (b θ σ) (a' θ σ) (b' θ σ) σ)) =
              -(α / dtwin (a θ σ) (b θ σ) (a' θ σ) (b' θ σ) σ) :=
  fried_counterexample_of_inputs (V₃ := V₃) (Mreal F₁ J₁ D₁) (Mreal F₂ J₂ D₂) sStar
    Bcc Bcψ Bψc Bψψ p hstates (clusterC3_of_resolvent F₁ J₁ D₁ F₂ J₂ D₂ hdet₁ hdet₂)
    h422 hr₀ hdouble hmirror hpinning hlocked
end FriedCrossing
