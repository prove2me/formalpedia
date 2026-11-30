-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:32:35.384535+00:00
-- url     : https://prove2.me/submissions/2e2cc06d-fa59-4c2c-a52f-f214211ba518

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_Ker_Grp_map_incA_inj
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_Ker_Grp_bc_mem_iff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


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
theorem _root_.solution (V : HSp D) : ∃ e : UQ V ≃ GQ V, ∀ ga, IsRatOf V ga.1 (e ga).1 := by
  let f : UQ V → GQ V := fun ga =>
    ⟨⟨Formalism.UG.bc (incA D) ga.1, (bc_mem_iff V ga.1).2 ga.2⟩, ga.1, ga.2, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨fun a b h => ?_, ?_⟩, fun ga => rfl⟩
  · exact Subtype.ext (Units.ext (map_incA_inj (congrArg (fun x : GQ V => mt V x.1) h)))
  · rintro ⟨γ, ga, h1, h2⟩
    exact ⟨⟨ga, h1⟩, Subtype.ext (Subtype.ext h2)⟩
end GlobalTheory.Ker.Grp
