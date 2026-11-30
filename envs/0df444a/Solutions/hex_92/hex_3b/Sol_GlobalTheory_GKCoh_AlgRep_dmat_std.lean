-- Prove2me | solution 1 for GlobalTheory.GKCoh.AlgRep.dmat_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:48.940183+00:00
-- url     : https://prove2.me/submissions/c1ee9ebd-79a9-4ca0-b93a-ac09135c0e89

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Theorems.hex_f1.hex_a3.Thm_GlobalTheory_GKCoh_extGL_eventuallyEq
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.GKCoh
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open GlobalTheory.GKCoh.AlgRep
namespace GlobalTheory.GKCoh.AlgRep
theorem _root_.solution (τ : E →+* ℂ) (ha : 0 < a) (X : Lie E a) : (std τ ha).dmat X = (Matrix.of X).map (coord τ) := by
  ext i j
  have h := extGL_eventuallyEq (f := fun y => (std τ ha).mat y i j) (F := fun x => coordL τ (x i j))
    (fun _ => rfl) (x := oneL E a) isUnit_one
  change fderiv ℝ _ _ X = _
  rw [h.fderiv_eq]
  exact congrArg (fun L : Lie E a →L[ℝ] ℂ => L X) (((coordL τ).comp ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => Fin a → Cinf E) i))).fderiv)
end GlobalTheory.GKCoh.AlgRep
