-- Prove2me | solution 1 for Formalism.IndefR.NX.extM_comm_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:58:15.937157+00:00
-- url     : https://prove2.me/submissions/dd90e9d2-893b-44ac-bdf8-d51c6fa5942d

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Theorems.hex_c4.hex_04.Thm_Formalism_IndefR_NX_idem_smul_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {S S' R : Type} [CommRing S] [CommRing S'] [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.IndefR.NX
theorem _root_.solution (ι : S →ₙ+* R) (M : Matrix n n R) (hM : ι 1 • M = ι 1 • (1 : Matrix n n R))
    (A : Matrix n n S) : M * extM ι A = extM ι A * M := by
  have hcomm : M * A.map ι = A.map ι * M := by
    calc M * A.map ι = M * (ι 1 • A.map ι) := by rw [idem_smul_map]
      _ = (ι 1 • M) * A.map ι := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (ι 1 • (1 : Matrix n n R)) * A.map ι := by rw [hM]
      _ = A.map ι * (ι 1 • (1 : Matrix n n R)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      _ = A.map ι * (ι 1 • M) := by rw [hM]
      _ = (ι 1 • A.map ι) * M := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = A.map ι * M := by rw [idem_smul_map]
  unfold extM
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, hcomm]
end Formalism.IndefR.NX
