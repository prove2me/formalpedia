-- Prove2me | solution 1 for GlobalTheory.TruncKer.RadInv.act_rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:11.512348+00:00
-- url     : https://prove2.me/submissions/415895ce-4628-4dba-b99f-f18d605c6b9d

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_dc.hex_49.Thm_GlobalTheory_Cusp_act_diagH
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab unipRad IsIsotropic diagH)
open scoped NNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.RadInv
variable {D : D7} {V : HSp D}
namespace GlobalTheory.TruncKer.RadInv
theorem _root_.solution {γ : GF V} {A B : Submodule D.host.E V.V} (h : ∀ x ∈ A, ratAct D.sp.cm V γ x ∈ B)
    {y : Fin V.rank → AF D.host.F ⊗[D.host.F] D.host.E} (hy : y ∈ extSub (F := D.host.F) V (AF D.host.F) A) :
    act D.sp.cm V (rat V γ) y ∈ extSub (F := D.host.F) V (AF D.host.F) B :=
  (Submodule.span_le (p := (extSub (F := D.host.F) V (AF D.host.F) B).comap
    (HA.mat (AF D.host.F) D.sp.cm.sig V.gram (rat V γ)).1.mulVecLin)).2 (by
      rintro _ ⟨x, hx, rfl⟩
      show act D.sp.cm V (diagH D.sp.cm.sig V.gram (AF D.host.F) γ) (coordR V (AF D.host.F) x) ∈
        extSub (F := D.host.F) V (AF D.host.F) B
      rw [act_diagH]
      exact coordR_mem V _ (h x hx)) hy
end GlobalTheory.TruncKer.RadInv
