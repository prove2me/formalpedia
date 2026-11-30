-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.qbridge_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:37:20.693935+00:00
-- url     : https://prove2.me/submissions/031fcb76-c236-48aa-b0a4-7016541ea6b0

import Definitions.hex_b1.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
import Definitions.hex_75.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_QbridgeOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7} {T : Core D}
attribute [instance] QDataAt.fK QDataAt.nfK QDataAt.alg
variable {h : LawsCore T} {j : ℕ} {ka : WeightFamilies.Wt D j} {CR Tt cc : ℝ}
namespace Formalism.L2.Pj.QAt
theorem _root_.solution (large₂ : SizeData₂ D) (Ch Ah Cc Ac : ℝ) (q : QDataAt h j ka CR Tt cc)
    (be : HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    (s : Fin (WeightFamilies.rhoP (recB h) CR Tt cc j ka) → HeightOneSpectrum (𝓞 q.K₁) → ℝ)
    (a : Fin (WeightFamilies.rhoP (recB h) CR Tt cc j ka) → InfinitePlace q.K₁ → ℝ) (Carch Bdeg : ℝ)
    (hK : KerAt q) (hF : FinAt q large₂ Cc Ac be s) (hA : ArchAtQ q a Carch) (hD : DegAt q s a Bdeg)
    (hconj : ∀ τ F, (recB h).supN j ka ((starRingEnd ℂ).comp τ) F = (recB h).supN j ka τ F)
    (hroom : WeightFamilies.PPv D large₂ Ch Ah * ka.size + Carch + Bdeg +
        Real.log (WeightFamilies.rhoP (recB h) CR Tt cc j ka : ℝ) / 2 ≤ WeightFamilies.PPv D large₂ Cc Ac * ka.size) :
    QBridgeAt large₂ (recB h) j ka CR Ch Ah Cc Ac Tt cc :=
  ⟨q.K₁, q.fK, q.nfK, q.alg, q.cfL, be, s, a, Carch, Bdeg, hK, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1,
    hF.2.2.2.2, hconj, hA, hD, hroom⟩
end Formalism.L2.Pj.QAt
