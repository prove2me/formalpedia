-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrInd.beta_yc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:13:21.123161+00:00
-- url     : https://prove2.me/submissions/6cc31a2d-2a07-45e4-a4ec-1f0a1a1598fc

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_7b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltrationStatement
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrameStatement
import Definitions.hex_d1.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycleStatement
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelationStatement
import Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_CompanionTheory_LocGrInd_beta_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrInd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T) (Fil : ℤ → IdF Φ.A)
variable {Fil}
namespace GlobalTheory.CompanionTheory.LocGrInd
theorem _root_.solution (hF : IsFil Φ Fil) {r : ℤ} (β : G Q E σ Fil r ⟶ G Q E σ Fil (r - 1))
    (hβ : ∀ (T : C) (c c' : ℕ →₀ Φ.A.obj T) (z : sqM (Fil r) (Fil (r + 1)) (Q.P T)) (z' : sqM (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.P T)),
        (∀ k, c' k = c (k + 1)) →
        z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)) →
        z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)) →
        (β.app T).hom z = z')
    {j q : ℕ} (hr : r = (j + 1 : ℕ) + q) (hr' : r - 1 = j + q) (I : Fin j → Fin (d + 1)) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D) :
    (CH.Mor.ofNatTrans β).pullC j (yc Q E σ hF hr I x hx) =
      (Jm Q E σ Fil (r - 1)).pullC j (fc hF E σ hr' I x hx) := by
  funext s
  exact beta_val Q E σ hF β hβ _ _ _ _ _ rfl rfl
end GlobalTheory.CompanionTheory.LocGrInd
