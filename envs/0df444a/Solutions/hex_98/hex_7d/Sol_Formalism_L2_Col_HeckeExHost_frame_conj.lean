-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.frame_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:56:22.354398+00:00
-- url     : https://prove2.me/submissions/0d028010-eab5-4b45-87f7-e71a4cdae9e5

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_f7.hex_6c.Thm_Formalism_L2_Col_hostFields_ok
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_4e.hex_8a.Thm_PI_UnitaryGroupMassFormula_HostFieldFacts_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL]
  (hE : H.EQ ≤ LL)
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (T : Frame H) (x : H.E) :
    toX H ι LL hE (T.iso (H.conj x)) = star (toX H ι LL hE (T.iso x)) := by
  let φ : (hostFields H.toHostRaw ι LL hE).E →+* ℂ :=
    (T.ι.comp T.j.toRingHom).comp (T.iso.symm : H.EQ ≃ₐ[ℚ] H.E).toRingEquiv.toRingHom
  have hφ : ∀ y : H.E, φ (toX H ι LL hE (T.iso y)) = T.ι (T.j y) := by
    intro y
    show T.ι (T.j (T.iso.symm (T.iso y))) = _
    rw [AlgEquiv.symm_apply_apply]
  apply φ.injective
  rw [(hostFields_ok H ι LL hE).conjE φ, hφ, hφ, T.conj]
end Formalism.L2.Col.HeckeExHost
