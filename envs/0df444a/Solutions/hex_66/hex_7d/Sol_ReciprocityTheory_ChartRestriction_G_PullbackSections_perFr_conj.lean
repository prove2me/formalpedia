-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.perFr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:39.323136+00:00
-- url     : https://prove2.me/submissions/5eae9848-e990-4c48-b111-ee84d190aa55

import Definitions.hex_7a.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_5f.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_EmbeddingHermitianPairs
import Definitions.hex_1c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusMatchPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (X : Data E r) (y : Frame X.Ψ r) (v : Fin r → E) {ρ : E →+* ℂ} (h : ρ ∈ X.Ψ) (i : ℕ)
    (hi : i < X.p0) :
    perFr X y v (conjEmb ρ) i = hermC ρ X.Gm (col (mat y ⟨ρ, h⟩) ⟨X.p0 - 1 - i, by have := X.p0_le; omega⟩)
      (Data.emb ρ v) := by
  have hc : conjEmb ρ ∉ X.Ψ := fun hc => (conj_mem_iff ρ).mp hc h
  have hcc : conjEmb (conjEmb ρ) ∈ X.Ψ := by rw [conjEmb_conjEmb]; exact h
  unfold perFr
  rw [dif_neg hc, dif_pos hcc, dif_pos (by have := X.p0_le; omega)]
  have key : ∀ (ρ' : E →+* ℂ) (h' : ρ' ∈ X.Ψ), ρ' = ρ →
      hermC ρ' X.Gm (col (mat y ⟨ρ', h'⟩) ⟨X.p0 - 1 - i, by have := X.p0_le; omega⟩) (Data.emb ρ' v) =
        hermC ρ X.Gm (col (mat y ⟨ρ, h⟩) ⟨X.p0 - 1 - i, by have := X.p0_le; omega⟩) (Data.emb ρ v) := by
    rintro _ _ rfl
    rfl
  exact key _ hcc (conjEmb_conjEmb ρ)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
