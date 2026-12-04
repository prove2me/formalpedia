-- Prove2me | solution 1 for Formalism.L2.Col.local_constants_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:10.928513+00:00
-- url     : https://prove2.me/submissions/90895870-7a83-4048-a42a-54d9c668a710

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG
import Theorems.hex_4d.hex_e9.Thm_Formalism_L2_Col_primes_over_one_mod_four
import Theorems.hex_38.hex_53.Thm_Formalism_L2_Col_nd2ChW_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (h : ToyHeckeCondition LL hLL) (sel : HeightOneSpectrum (𝓞 (nd2X LL hLL).F) → HeightOneSpectrum (𝓞 (nd2X LL hLL).E))
    (S : Set ℕ) :
    (ciCst (nd2ChW LL hLL h) (rowSG (toyPrimes LL hLL) sel (mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S))
      (ciMuq (nd2G LL hLL h) ((mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S : Tup (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S) : Chr (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K))).Ok :=
  ciCst_ok (examplePrimes_ok LL hLL) (nd2ChW_ok LL hLL h) (fun P hP => ciMemG sel S ⟨P, hP⟩)
    (fun P hP => primes_over_one_mod_four LL hLL P (ciMemG sel S ⟨P, hP⟩))
end Formalism.L2.Col
