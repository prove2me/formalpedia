-- Prove2me | solution 1 for MassDataIdxK.ratV_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:51:02.763153+00:00
-- url     : https://prove2.me/submissions/fddf7f7b-5c75-4577-9e08-7f229e6e6c60

import Mathlib
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_53.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
namespace MassDataIdxK
theorem _root_.solution (m : ℤ) (x : Fin n → E) :
    ratV (F := F) (Fv F v) (m • x) = m • ratV (F := F) (Fv F v) x := by
  funext i; exact map_zsmul _ _ _
end MassDataIdxK
