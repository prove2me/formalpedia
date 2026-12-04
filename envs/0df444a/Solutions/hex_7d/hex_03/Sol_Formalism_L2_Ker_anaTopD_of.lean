-- Prove2me | solution 1 for Formalism.L2.Ker.anaTopD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:03:32.579536+00:00
-- url     : https://prove2.me/submissions/e42afe58-4909-4a67-910e-6f1c1e86752e

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} (A : Amb X) {R : Ranks} {m2 : ℕ} (hm : R.m = m2 + 2) {Sall : Finset (HeightOneSpectrum (𝓞 X.E))} {D : ℕ} {dg : X.Tau → ℕ}
    (h : A.AnaStepD (R.N (m2 + 1)) (R.N (m2 + 1 + 1)) Sall D dg) : A.AnaStepD (R.N (m2 + 1)) (R.N R.m) Sall D dg := by
  rw [hm]; exact h
end Formalism.L2.Ker
