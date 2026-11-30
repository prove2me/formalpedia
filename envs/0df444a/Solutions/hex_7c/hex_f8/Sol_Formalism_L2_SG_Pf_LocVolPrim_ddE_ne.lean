-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.ddE_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:07.41925+00:00
-- url     : https://prove2.me/submissions/bc8feebf-615a-42dd-ae14-9a2e277a3be9

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
section Iso
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)
end Iso
section Data
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
private theorem dd_ne_lemma (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    ((Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (differentIdeal ℤ (𝓞 F)) : Ideal (𝓞 E)) :
      FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 E)) := by
    intro x y hxy
    apply RingOfIntegers.ext
    apply (algebraMap F E).injective
    have := congrArg (fun t : 𝓞 E => (t : E)) hxy
    exact this
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero, Ideal.map_eq_bot_iff_of_injective hinj]
  exact differentIdeal_ne_bot
end Data
section Crd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
end Crd
section Hyp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
end Hyp
end Formalism.L2.SG.Pf.LocVolPrim
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution : PI.LocFramePrim.ddE (E := X.B.I.E) X.B.I.F ≠ 0 := dd_ne_lemma _ _
end Formalism.L2.SG.Pf.LocVolPrim
