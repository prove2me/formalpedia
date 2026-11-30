-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Geo.homIdeal_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:33.09227+00:00
-- url     : https://prove2.me/submissions/ef2c344e-8888-4518-b80c-f241796e823d

import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_e3.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealComponentMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo
namespace GlobalTheory.CompanionTheory.Geo
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N) :
    ∀ f ∈ homIdeal i, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ homIdeal i := by
  intro f hf n
  have hI : (homIdeal i).IsHomogeneous (grK K N) := by
    refine Ideal.homogeneous_span (grK K N) _ ?_
    rintro g ⟨d, hg, -⟩
    exact ⟨d • 1, hg⟩
  have h := hI n hf
  have e : ((DirectSum.decompose (grK K N) f n : grK K N n) : MvPolynomial (Fin (N + 1)) K) =
      MvPolynomial.homogeneousComponent n f :=
    MvPolynomial.decomposition.decompose'_apply f n
  exact e ▸ h
end GlobalTheory.CompanionTheory.Geo
