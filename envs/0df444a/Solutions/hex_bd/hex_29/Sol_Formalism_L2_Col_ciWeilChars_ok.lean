-- Prove2me | solution 1 for Formalism.L2.Col.ciWeilChars_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:56:57.300489+00:00
-- url     : https://prove2.me/submissions/c0edb454-9aa0-4009-8482-ab9596d99454

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_a0.hex_27.Thm_Formalism_L2_Col_ciWeilChars_weilTied
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_d1.hex_24.Thm_Formalism_L2_Col_owedC_exp_zpow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution {m : ℕ} (hPr : Pr.Ok) {Ch : Chars X Pr m} (hCh : Ch.Ok) (σ₀ : X.K →+* ℂ) (ζ : {w // w ∈ Pr.vGs} → X.K)
    (hζ : ∀ w, ζ w ^ qOf w.1 = 1) (hσ : ∀ w, σ₀ (ζ w) = Complex.exp (2 * Real.pi * Complex.I / (qOf w.1 : ℂ))) {xi0 : X.E}
    (hxi : ciXiUnitG Pr xi0) : (ciWeilChars hPr Ch ζ hζ xi0).Ok where
  psi_zero_nontrivial_character w h := by
    obtain ⟨i, hi⟩ := ciVGs_cases w.2
    obtain ⟨b, hb, hbw⟩ := hxi i
    have h1 := ciWeilChars_weilTied hPr Ch σ₀ ζ hζ hσ xi0 w 1 b (by rw [hbw w.1 hi, mul_one])
    rw [h, AddChar.one_apply, map_one, ← owedC_exp_zpow] at h1
    have hq := ciQOf_prime hPr w.2
    have h2 := ((Complex.isPrimitiveRoot_exp (qOf w.1) hq.ne_zero).zpow_eq_one_iff_dvd b).1 h1.symm
    rw [ciQOf_eq hPr hi] at h2
    exact hb h2
  chi_inj := hCh.chi_inj
  chi_same := hCh.chi_same
  characterAgreesOnPlaces i w w' hw hw' a := by
    obtain ⟨b, -, hbw⟩ := hxi i
    apply σ₀.injective
    rw [ciWeilChars_weilTied hPr Ch σ₀ ζ hζ hσ xi0 w (a : 𝓞 X.E ⧸ w.1.asIdeal) (b * a) (by rw [hbw w.1 hw, Int.cast_mul]),
      ciWeilChars_weilTied hPr Ch σ₀ ζ hζ hσ xi0 w' (a : 𝓞 X.E ⧸ w'.1.asIdeal) (b * a) (by rw [hbw w'.1 hw', Int.cast_mul]),
      ciQOf_eq hPr hw, ciQOf_eq hPr hw']
  chi_om := hCh.chi_om
end Formalism.L2.Col
