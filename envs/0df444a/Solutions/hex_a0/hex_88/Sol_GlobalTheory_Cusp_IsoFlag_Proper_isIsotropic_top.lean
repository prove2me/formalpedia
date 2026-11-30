-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.Proper.isIsotropic_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:01.293784+00:00
-- url     : https://prove2.me/submissions/43510d03-fc80-4aba-9eb3-ccd130756ec1

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
namespace GlobalTheory.Cusp.IsoFlag
namespace Proper
theorem _root_.solution {𝔉 : IsoFlag V} (h : 𝔉.Proper) : IsIsotropic V 𝔉.top :=
  𝔉.isIsotropic (Fin.ne_of_val_ne h.ne')
end Proper
end GlobalTheory.Cusp.IsoFlag
