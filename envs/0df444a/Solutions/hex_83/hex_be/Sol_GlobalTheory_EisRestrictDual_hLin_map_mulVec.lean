-- Prove2me | solution 1 for GlobalTheory.EisRestrictDual.hLin_map_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:58.041263+00:00
-- url     : https://prove2.me/submissions/108b1f83-5a28-4937-83de-7670a60c29dd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
import Theorems.hex_2a.hex_2f.Thm_GlobalTheory_EisRestrictDual_sigR_map_mulVec
import Theorems.hex_8d.hex_d0.Thm_GlobalTheory_EisRestrictDual_hLin_eq_dot
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)
namespace GlobalTheory.EisRestrictDual
theorem _root_.solution {a b c : ℕ} (J : Matrix (Fin a) (Fin a) E) (A : Matrix (Fin a) (Fin b) E)
    (C : Matrix (Fin a) (Fin c) E) (y : Fin c → R ⊗[F] E) (x : Fin b → R ⊗[F] E) :
    hLin σ J R (C.map (inclR R) *ᵥ y) (A.map (inclR R) *ᵥ x) =
      (fun i => sigR R σ (x i)) ⬝ᵥ ((Formalism.UG.cT (σ : E →+* E) A * J * C).map (inclR R) *ᵥ y) := by
  rw [hLin_eq_dot, sigR_map_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
end GlobalTheory.EisRestrictDual
