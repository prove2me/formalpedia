-- Prove2me | solution 1 for GlobalTheory.StabOrbit.hR_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:00:03.242925+00:00
-- url     : https://prove2.me/submissions/d4272d78-8867-44ff-9e61-854da81859cb

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerCompletions
import Definitions.hex_44.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeActions
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_StabOrbit_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StabOrbit
open scoped TensorProduct Pointwise Matrix
open NumberField IsDedekindDomain
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.StabOrbit
theorem _root_.solution (k : HA R σ J) (x y : Fin M → R ⊗[F] E) :
    hR R σ J ((HA.mat R σ J k).1 *ᵥ x) ((HA.mat R σ J k).1 *ᵥ y) = hR R σ J x y := by
  have hk : Formalism.UG.cT (sigR R σ) (HA.mat R σ J k).1 * JR R J * (HA.mat R σ J k).1 = JR R J :=
    (show HR R σ J from k).2
  have e : (fun i => sigR R σ (((HA.mat R σ J k).1 *ᵥ x) i)) =
      (fun i => sigR R σ (x i)) ᵥ* Formalism.UG.cT (sigR R σ) (HA.mat R σ J k).1 := by
    funext i
    rw [Formalism.UG.cT, Matrix.vecMul_transpose]
    exact RingHom.map_mulVec _ _ _ i
  rw [hR, hR, hform_eq_dot, hform_eq_dot, e, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hk]
end GlobalTheory.StabOrbit
