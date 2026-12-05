-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.intAt_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:27:15.832461+00:00
-- url     : https://prove2.me/submissions/942ffd6e-fdb3-42a9-bd3b-3ce16e2b9dfb

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_dc.hex_d6.Thm_Formalism_L2_KerInert_FrLocB_isInt_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)
theorem solution {x y : K} (hx : IntAt p x) (hy : IntAt p y) : IntAt p (x + y) := by
  obtain ⟨s, hs, hx'⟩ := hx
  obtain ⟨t, ht, hy'⟩ := hy
  refine ⟨s * t, Nat.Coprime.mul hs ht, ?_⟩
  have e : ((s * t : ℕ) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast; ring
  rw [e]
  exact isInt_cast (((isInt_nat (K := K) t).mul (isInt_cast hx')).add ((isInt_nat (K := K) s).mul (isInt_cast hy')))
