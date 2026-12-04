-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_InertOpen_continuous_localIdele__97798ad7e185
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:56.09706+00:00
-- url     : https://prove2.me/submissions/4cd56281-0530-436c-a13d-a1d2439e6495

import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_20.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisOpenSubgroupLocalUnits
import Theorems.hex_e6.hex_93.Thm_GlobalTheory_CompanionTheory_InertOpen_continuous_finiteSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertOpen
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.InertOpen
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) : Continuous (localIdele L v) := by
  apply Continuous.units_map
  exact Continuous.prodMk continuous_const (continuous_finiteSingle v)
end GlobalTheory.CompanionTheory.InertOpen
