-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.bc_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:21:23.424138+00:00
-- url     : https://prove2.me/submissions/03fced0d-35ba-46e1-8f67-a78db9bb1044

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_Ker_Grp_cA_incA
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_Ker_Grp_map_incA_inj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_UnitarySplit_map_cond
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Grp
variable {D : D7}
namespace GlobalTheory.Ker.Grp
theorem _root_.solution (V : HSp D) (ga : GL (Fin V.rank) D.host.E) :
    Formalism.UG.bc (incA D) ga ∈ HR (AF D.host.F) D.sp.cm.sig V.gram ↔ ga ∈ UQ V := by
  have := GlobalTheory.UnitarySplit.map_cond (incA D) (D.sp.cm.sig : D.host.E →+* D.host.E) (cA D)
    (fun x => (cA_incA x).symm) V.gram ga.1
  change Formalism.UG.cT (cA D) (ga.1.map (incA D)) * V.gram.map (incA D) * ga.1.map (incA D) = V.gram.map (incA D) ↔
    Formalism.UG.cT _ ga.1 * V.gram * ga.1 = V.gram
  rw [← this]
  exact ⟨map_incA_inj, fun h => by rw [h]⟩
end GlobalTheory.Ker.Grp
