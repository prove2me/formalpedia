-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.ub_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:34.384181+00:00
-- url     : https://prove2.me/submissions/d7663dde-3c1a-457c-887c-c973e93c5d0e

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {X : Scheme.{0}} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution {A A' : Type} [CommRing A] [CommRing A'] (ρ : A →+* A') (a b : Spec (CommRingCat.of A) ⟶ D.Y)
    (h : a ≫ D.f = b ≫ D.f) (h' : (Spec.map (CommRingCat.ofHom ρ) ≫ a) ≫ D.f = (Spec.map (CommRingCat.ofHom ρ) ≫ b) ≫ D.f) :
    ub (Spec.map (CommRingCat.ofHom ρ) ≫ a) (Spec.map (CommRingCat.ofHom ρ) ≫ b) h' = ρ (ub a b h) := by
  unfold ub
  rw [D.nat (Spec.map (CommRingCat.ofHom ρ)) a b h]
  have e := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ρ)
  exact congrArg (fun t => t.hom (D.u a b h : Γ(Spec (CommRingCat.of A), ⊤))) e
end GlobalTheory.CompanionTheory.ConeZcls
