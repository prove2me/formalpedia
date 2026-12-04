-- Prove2me | solution 1 for GlobalTheory.UnrEuler.ideleAt_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:00:47.38231+00:00
-- url     : https://prove2.me/submissions/c14271a7-7ac7-426a-aca0-07c610a76e81

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1e.hex_d9.Thm_GlobalTheory_Doubling_val_extUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrEuler
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : (Fv F v)ˣ) :
    GlobalTheory.Doubling.ideleAt F E v (Units.map (algebraMap (Fv F v) (Fv F v ⊗[F] E) : Fv F v →* Fv F v ⊗[F] E) a) =
      Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) (ideleAtF v a) := by
  refine Units.ext ?_
  rw [GlobalTheory.Doubling.ideleAt, GlobalTheory.Doubling.val_extUnit]
  change 1 - GlobalTheory.Doubling.inFin v 1 ⊗ₜ[F] (1 : E) + GlobalTheory.Doubling.inFin v a ⊗ₜ[F] (1 : E) =
    (1 - GlobalTheory.Doubling.inFin v 1 + GlobalTheory.Doubling.inFin v a) ⊗ₜ[F] (1 : E)
  rw [TensorProduct.add_tmul, TensorProduct.sub_tmul]
  rfl
end GlobalTheory.UnrEuler
