-- Prove2me | solution 1 for GlobalTheory.PdvKm.shapeDeg_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:28.155081+00:00
-- url     : https://prove2.me/submissions/f9554e24-85d2-4d31-aa40-b8a24cae3ad8

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]
namespace GlobalTheory.PdvKm
theorem _root_.solution {n N : ℕ} (hn : 0 < n) (sz : Fin N → ℕ) (hsz : ∀ i, sz i ≤ n) :
    Formalism.GradedWeylDivisibility.shapeDeg sz (⟨n - 1, by omega⟩ : Fin n) = (Finset.univ.filter fun i => sz i = n).card := by
  unfold Formalism.GradedWeylDivisibility.shapeDeg
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  have := hsz i
  show n - 1 < sz i ↔ sz i = n
  constructor <;> intro h <;> omega
end GlobalTheory.PdvKm
