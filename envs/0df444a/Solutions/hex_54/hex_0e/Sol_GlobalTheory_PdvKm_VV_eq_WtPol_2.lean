-- Prove2me | solution 2 for GlobalTheory.PdvKm.VV_eq_WtPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:54:30.936503+00:00
-- url     : https://prove2.me/submissions/c56b99ba-d539-4355-8bbf-c8839a2eabcd

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_4e.hex_90.Thm_Formalism_L2_Ker_VV_le_WtPol
import Theorems.hex_c2.hex_36.Thm_Formalism_L2_Ker_WtInVV_core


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
namespace GlobalTheory.PdvKm
theorem _root_.solution {K : Type} [Field K] [Infinite K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) :
    Formalism.L2.DIV.VV K lam = WtPol K (fun τ r => (lam τ).natW r) :=
  le_antisymm (VV_le_WtPol lam) (WtInVV_core lam)
end GlobalTheory.PdvKm
