-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.isInt_inv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:11:24.583499+00:00
-- url     : https://prove2.me/submissions/850729b9-cd32-42dd-9522-b85a25a40269

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
variable {E : Type} [CommRing E]
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution {n : ℕ} (R : Subring E) (A : Matrix (Fin n) (Fin n) E) (hA : IsInt R A)
    (u : E) (hu : u ∈ R) (h : A.det * u = 1) : IsInt R A⁻¹ := by
  have hAinv : A⁻¹ = u • A.adjugate := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm u, h, one_smul]
  let A' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hmap : A'.map R.subtype = A := by
    ext i j
    rfl
  intro a b
  have hadj : A.adjugate a b = ((A'.adjugate a b : R) : E) := by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  rw [hAinv, Matrix.smul_apply, smul_eq_mul, hadj]
  exact R.mul_mem hu (A'.adjugate a b).2
end Formalism.MainNotions.LocalModelPeriodLattices
