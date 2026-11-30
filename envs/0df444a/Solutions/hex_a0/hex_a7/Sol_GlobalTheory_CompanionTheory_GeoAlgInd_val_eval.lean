-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAlgInd.val_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:58:56.768838+00:00
-- url     : https://prove2.me/submissions/0a2cbfaf-0b45-48b6-af77-6447157eab8a

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
import Theorems.hex_ce.hex_f4.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_val_cst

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (Q : MvPolynomial (Fin d) K) :
    (eval₂Hom (cst (y 0)) (tau y hy) Q).val =
      aeval (tauL y hy) Q := by
  have h : (algebraMap (HomogeneousLocalization.Away (grK K N) (y 0)) (Localization (Submonoid.powers (y 0)))).comp
      (eval₂Hom (cst (y 0)) (tau y hy)) =
      (aeval (tauL y hy)).toRingHom := by
    refine ringHom_ext (fun a => ?_) (fun k => ?_)
    · simp only [RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact val_cst (y 0) a
    · simp only [RingHom.comp_apply, eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
  exact RingHom.congr_fun h Q
end GlobalTheory.CompanionTheory.GeoAlgInd
