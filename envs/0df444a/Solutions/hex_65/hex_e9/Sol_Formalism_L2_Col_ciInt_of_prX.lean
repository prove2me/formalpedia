-- Prove2me | solution 1 for Formalism.L2.Col.ciInt_of_prX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:17.0842+00:00
-- url     : https://prove2.me/submissions/4440c687-7794-4387-a039-a4d66039e481

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Col_ciPrX_le
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {k₀ r0 t n c : ℕ} {g : Sp E n ≃ₗ[E] Sp E n} (hg : g ∈ Loc.prX (Loc.Cbe (LocE.JG P q k₀ r0 t n c) 1))
    (l l' : Fin n) : IntAt P (g (Pi.single l' 1) l) := by
  have h1 := ((ciPrX_le (P := P) (q := q) (k₀ := k₀) (r0 := r0) (t := t) (c := c) hg) _).2 (ciSingle_mem (P := P) l')
  exact (ciMem_stdAt P _).1 h1 l
end Formalism.L2.Col
