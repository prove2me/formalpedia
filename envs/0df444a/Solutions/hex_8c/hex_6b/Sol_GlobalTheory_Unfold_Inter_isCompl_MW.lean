-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.isCompl_MW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:18:35.000712+00:00
-- url     : https://prove2.me/submissions/828a9836-01e7-4971-acf1-8eba6fb86dc1

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_d9.hex_44.Thm_GlobalTheory_Unfold_Inter_gram_inj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.Unfold.Inter
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hD : (Zhat F F').det ≠ 0) (hG : Gflag F F' ≠ 0) :
    IsCompl (Msp F F') (Wsp F F') := by
  set Φ := ((pair F).prod (pair F')) ∘ₗ ((comb F).coprod (comb F')) with hΦ
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, c'⟩ hc
    have := gram_inj F F' hD hG c c' (congrArg Prod.fst hc) (congrArg Prod.snd hc)
    rw [this.1, this.2]; rfl
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hx
    have : c = 0 := hinj (by rw [map_zero]; exact hx)
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hsurj (((pair F).prod (pair F')) v)
    refine Submodule.mem_sup.mpr ⟨_, ⟨c, rfl⟩, v - ((comb F).coprod (comb F')) c, ?_, by abel⟩
    rw [Wsp, LinearMap.mem_ker, map_sub, ← hc]
    exact sub_self _
end GlobalTheory.Unfold.Inter
