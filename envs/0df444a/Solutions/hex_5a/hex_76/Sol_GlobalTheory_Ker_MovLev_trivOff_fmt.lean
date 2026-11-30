-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.trivOff_fmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:07.884716+00:00
-- url     : https://prove2.me/submissions/4161b19c-c169-4b61-8829-25db916c5526

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_dd.hex_c6.Thm_GlobalTheory_Ker_MovLev_sub_at
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_Ker_MovLev_one_at
import Theorems.hex_1f.hex_77.Thm_GlobalTheory_Ker_MovLev_idem_at
import Theorems.hex_97.hex_ce.Thm_GlobalTheory_Ker_MovLev_smul_mulVec_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution {V : HSp D} {I : Ideal (𝓞 D.host.F)} {g : GA D V} (h : TrivOff V I g) (u) :
    lf (1 - idem I) • (fmt V g *ᵥ u) = lf (1 - idem I) • u :=
  smul_mulVec_eq _ _ (fun v => by
    by_cases hv : I ≤ v.asIdeal
    · left
      rw [sub_at, idem_at, if_pos hv, one_at, sub_self]
    · exact Or.inr (h v hv)) u
end GlobalTheory.Ker.MovLev
