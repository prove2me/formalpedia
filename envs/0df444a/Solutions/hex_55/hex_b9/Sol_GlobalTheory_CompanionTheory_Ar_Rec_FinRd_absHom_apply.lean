-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.FinRd.absHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:33.477782+00:00
-- url     : https://prove2.me/submissions/c6936db0-3729-48b5-b41d-6f27ddc76792

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegralityStatement
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
theorem _root_.solution (p : ℕ) [Fact p.Prime] (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (e : ℕ) (x : T.Fr) :
    absHom p la T e x = absT p la T e x := rfl
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd
