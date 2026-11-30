-- Prove2me | solution 1 for GlobalTheory.SchurConst.isMultiplicityInner_add_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:50.809664+00:00
-- url     : https://prove2.me/submissions/35f4a314-c814-4296-aa41-fff1f7d0a7de

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SchurConst
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.SchurConst
theorem _root_.solution (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (T T' T'' : MMap M)
    {a b : ℂ} (c : ℂ) (h : IsMultIP M μ 𝓕 T T' a) (h' : IsMultIP M μ 𝓕 T T'' b) :
    IsMultIP M μ 𝓕 T (T' + c • T'') (a + c * b) := by
  intro v v'
  have e : (fun g => star (T v g) * (T' + c • T'') v' g) =
      fun g => star (T v g) * T' v' g + c * (star (T v g) * T'' v' g) := by
    funext g
    show star (T v g) * (T' v' g + c * T'' v' g) = _
    ring
  have i2 : IntegrableOn (fun g => c * (star (T v g) * T'' v' g)) 𝓕 μ := (h' v v').1.const_mul c
  rw [e]
  refine ⟨(h v v').1.add i2, ?_⟩
  rw [integral_add (h v v').1 i2, integral_const_mul, (h v v').2, (h' v v').2]
  ring
end GlobalTheory.SchurConst
