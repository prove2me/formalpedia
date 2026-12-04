-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.geo_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:33:44.470117+00:00
-- url     : https://prove2.me/submissions/30d7edc1-5f9d-439c-adb4-7732b391dd11

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_2d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DeRhamInjOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution (h1 : AbsMain) (h2 : DEquiv) (h3 : InclFacts) (h4 : DExact) (h5 : Average) (h6 : Window) (h7 : Cutoff)
    {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (G : Geo Γ V S d)
    (hc : Convex ℝ G.Y) (hn : G.Y.Nonempty) (hp : G.Proper) (q n : ℕ) (w : Fin n → G.Om q)
    (hi : ∀ i γ, G.act q γ (w i) = w i) (hd : ∀ i, G.dOm q (w i) = 0)
    (hx : ∀ c : Fin n → ℂ, InvExact (Ω := fun q => G.Om q) G.act G.dOm (∑ i, c i • w i) → c = 0) :
    (n : Cardinal) ≤ Module.rank ℂ (groupCohomology (Rep.of G.lev) q) := by
  obtain ⟨W, hW⟩ := h6 Γ V S d G hp
  obtain ⟨u, hu⟩ := h7 Γ V S d G W hW
  obtain ⟨a1, a2, a3⟩ := h3 Γ V S d G hc hn
  exact h1 q Γ _ (fun q => G.Om q) G.lev G.act G.incl G.dOm a1 (h2 Γ V S d G) a2 a3 (h4 Γ V S d G hc) (h5 Γ V S d G u hu)
    n w hi hd hx
end UpperTheory.V.Lit.Dr
