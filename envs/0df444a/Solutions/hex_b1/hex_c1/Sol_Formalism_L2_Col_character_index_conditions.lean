-- Prove2me | solution 1 for Formalism.L2.Col.character_index_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:00:27.176482+00:00
-- url     : https://prove2.me/submissions/c0a54e58-402b-4116-8cf4-7c8b1eb043d8

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_72.hex_59.Thm_Formalism_L2_Col_ciIdx_ok
import Theorems.hex_4d.hex_e9.Thm_Formalism_L2_Col_primes_over_one_mod_four
import Theorems.hex_38.hex_08.Thm_Formalism_L2_Col_xi_unit_at_gaussian_primes
import Theorems.hex_38.hex_53.Thm_Formalism_L2_Col_nd2ChW_ok
import Theorems.hex_c2.hex_1e.Thm_Formalism_L2_Col_nd2ChW_weil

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
theorem _root_.solution (h : ToyHeckeCondition LL hLL)
    (hval : ∀ (j : Fin Examples₂.R0.m) (w : HeightOneSpectrum (𝓞 (nd2X LL hLL).E)), w ∈ (toyPrimes LL hLL).vGs →
      ∃ y : (nd2X LL hLL).K, toyComplexEmbedding LL hLL y = ((((h.choose j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    (sel : HeightOneSpectrum (𝓞 (nd2X LL hLL).F) → HeightOneSpectrum (𝓞 (nd2X LL hLL).E)) (S : Set ℕ) :
    (ciIdx (R := Examples₂.R0) (nd2ChW LL hLL h) (QE sel ((mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S : Tup (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S) : Chr (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K))).Ok
      (nd2ChW LL hLL h) sel (mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S)
      (ciCst (nd2ChW LL hLL h) (rowSG (toyPrimes LL hLL) sel (mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S))
        (ciMuq (nd2G LL hLL h) ((mu0 (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S : Tup (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K S) : Chr (nd2X LL hLL).F (nd2X LL hLL).E (nd2X LL hLL).K)))
      (nd2G LL hLL h) 0 :=
  ciIdx_ok (nd2ChW LL hLL h) sel S (exampleFields_ok LL hLL) (examplePrimes_ok LL hLL) (nd2ChW_ok LL hLL h) (primes_over_one_mod_four LL hLL) (nd2G LL hLL h)
    (nd2ChW_weil LL hLL h) (fun w hw => (xi_unit_at_gaussian_primes LL hLL).unit (examplePrimes_ok LL hLL) w hw)
    (fun j => (h.choose_spec.choose_spec.1 j).atg) hval
end Formalism.L2.Col
