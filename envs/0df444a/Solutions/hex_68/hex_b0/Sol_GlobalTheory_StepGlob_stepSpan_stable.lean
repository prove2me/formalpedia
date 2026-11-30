-- Prove2me | solution 1 for GlobalTheory.StepGlob.stepSpan_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:17.049773+00:00
-- url     : https://prove2.me/submissions/b934c322-468b-4ee1-850d-387b4be0aab5

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_3d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMultilinearMapOfInnerProd
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormSqTensUpdate
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtOrbitTens
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpacePropsOfDiff
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VPSubOfLocalBound
import Definitions.hex_00.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentiableAtOrbit
import Theorems.hex_26.hex_db.Thm_GlobalTheory_StepGlob_wordAct_conj
import Theorems.hex_5a.hex_e2.Thm_GlobalTheory_StepLoc_lowKSub_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace (stepSpace IsDiffVec IsONFamily stepConst)
noncomputable section
open GlobalTheory GlobalTheory.StepGlob
variable (B : RowsAut)
variable {B} (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v))
  (hd : ∀ v P, ∀ w ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P, IsDiffVec (B.I.ε v) (B.σ v) w)
include hU hd
namespace GlobalTheory.StepGlob
theorem _root_.solution {P : ℕ} (k : B.I.Ginf) (hk : ∀ v, uMat (k v) ∈ Formalism.REAL.Kset (B.I.ε v))
    {w : B.Hs} (hw : w ∈ VP B P) : B.σs k w ∈ VP B P := by
  have : VP B P ≤ (VP B P).comap (B.σs k : B.Hs →ₗ[ℂ] B.Hs) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, u, hl, hu, rfl⟩
    obtain ⟨l', h1, h2⟩ := wordAct_conj hU hd k hk u hu l
    change B.σs k (wordAct B l (B.tens u)) ∈ VP B P
    have hs : B.σs k (B.tens u) = B.tens fun v => B.σ v (uMat (k v)) (u v) := B.tens_spec.2.1 k u
    rw [h2, hs]
    exact Submodule.subset_span ⟨l', _, h1.trans_le hl,
      fun v => GlobalTheory.StepLoc.lowKSub_stable _ _ _ _ (hk v) _ (hu v), rfl⟩
  exact this hw
end GlobalTheory.StepGlob
