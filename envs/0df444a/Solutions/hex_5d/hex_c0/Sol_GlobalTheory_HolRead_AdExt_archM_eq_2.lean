-- Prove2me | solution 2 for GlobalTheory.HolRead.AdExt.archM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:08.268518+00:00
-- url     : https://prove2.me/submissions/e22ed333-2f27-45b0-a800-1932b2fe9512

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionTorusEquivariantOrthonormalFramesStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondenceStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansion
import Theorems.hex_ba.hex_d7.Thm_GlobalTheory_FockCompare_RealAction_infMat_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e6.hex_c4.Thm_GlobalTheory_SmoothForms_RealPts_infMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AdExt
variable {D : D7} {θ : InfFam D} {V : HSp D}
namespace GlobalTheory.HolRead.AdExt
theorem _root_.solution (ρ : D.what₂.Tau) (u : GA D V) : archM V (θ ρ) u = infMat D.sp.cm.sig V.gram (θ ρ) u :=
  (RealPts.infMat_eq ..).symm
end GlobalTheory.HolRead.AdExt
