-- Prove2me | solution 1 for GlobalTheory.TameTwist.psiAt_mul_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:29:42.62323+00:00
-- url     : https://prove2.me/submissions/1519f455-fc51-40cb-b954-60c5a30adf77

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_aa.hex_5c.Thm_GlobalTheory_HeckeEps_psiAt_add
import Theorems.hex_f6.hex_a5.Thm_GlobalTheory_HeckeEps_psiAt_eq_one
import Theorems.hex_a4.hex_50.Thm_GlobalTheory_HeckeEps_valuation_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TameTwist
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((2 + diffExp w : ℕ) : ℤ))) {r r' z : 𝓞 E} (h : r - r' ∈ w.asIdeal)
    (hz : z ∈ w.asIdeal) :
    psiAt w (algebraMap E (w.adicCompletion E) ((r : E) * z / c)) =
      psiAt w (algebraMap E (w.adicCompletion E) ((r' : E) * z / c)) := by
  have e : (r : E) * z / c = (r' : E) * z / c + (((r - r') * z : 𝓞 E) : E) / c := by push_cast; ring
  have hm : (r - r') * z - 0 ∈ w.asIdeal ^ 2 := by rw [sub_zero, pow_two]; exact Ideal.mul_mem_mul h hz
  have hv := valuation_sub_le (E := E) hm
  rw [e, map_add, psiAt_add, psiAt_eq_one (t := algebraMap E _ ((((r - r') * z : 𝓞 E) : E) / c)), mul_one]
  have hval : ∀ x : E, Valued.v (algebraMap E (w.adicCompletion E) x) = w.valuation E x := fun x =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
  rw [hval, map_div₀, hc,
    div_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  rw [show ((0 : 𝓞 E) : E) = 0 from rfl, sub_zero] at hv
  convert hv using 2
  push_cast
  ring
end GlobalTheory.TameTwist
