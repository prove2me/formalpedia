-- Prove2me | solution 1 for GlobalTheory.HeckeConj.continuous_angle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:19:36.919246+00:00
-- url     : https://prove2.me/submissions/185f3da6-3a1b-47f8-b663-b6ecf7457ffc

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryCharPiComplexUnitsEqProdZpowStatement
import Definitions.hex_6d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtensionStatement
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnitsStatement
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFinitePartsStatement
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Theorems.hex_6a.hex_d7.Thm_GlobalTheory_HeckeConj_continuous_unitsDivConjCircleChar
import Theorems.hex_bc.hex_79.Thm_GlobalTheory_Member_continuous_infPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeConj
namespace GlobalTheory.HeckeConj
theorem _root_.solution (D : D7) {θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ} (h : Continuous θ) :
    Continuous (angle D θ) :=
  continuous_unitsDivConjCircleChar.comp (Continuous.units_map _ (h.comp (GlobalTheory.Member.continuous_infPart D)))
end GlobalTheory.HeckeConj
