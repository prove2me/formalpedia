-- Prove2me | solution 1 for Formalism.L2.Col.ciWeilChars_weilTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:18.913574+00:00
-- url     : https://prove2.me/submissions/ed245054-5f7e-4c14-85a1-d22d284e5c36

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_Col_owedC_chr_intCast
import Theorems.hex_d1.hex_24.Thm_Formalism_L2_Col_owedC_exp_zpow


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
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution {m : ℕ} (hPr : Pr.Ok) (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (ζ : {w // w ∈ Pr.vGs} → X.K)
    (hζ : ∀ w, ζ w ^ qOf w.1 = 1) (hσ : ∀ w, σ₀ (ζ w) = Complex.exp (2 * Real.pi * Complex.I / (qOf w.1 : ℂ))) (xi0 : X.E) :
    (ciWeilChars hPr Ch ζ hζ xi0).WeilTied σ₀ xi0 := by
  intro w c b h
  have e : (ciWeilChars hPr Ch ζ hζ xi0).psi0 w c = owedC_chr (ciQOf_prime hPr w.2) (ciCard w.1) (hζ w) (redP w.1 xi0 * c) := rfl
  rw [e, h, owedC_chr_intCast, map_zpow₀, hσ, owedC_exp_zpow]
end Formalism.L2.Col
