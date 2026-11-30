-- Prove2me | solution 1 for PI.IsoDetW.Loc.lidx_pi_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:24.182088+00:00
-- url     : https://prove2.me/submissions/b52fcc77-d3b3-40c6-ba8e-536f179b7244

import Mathlib
import Definitions.hex_d8.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_SpanSingletonAlgebraMap
import Definitions.hex_c3.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalPi
import Definitions.hex_24.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalLat
import Theorems.hex_16.hex_06.Thm_PI_IsoDetW_Loc_span_le_span
import Theorems.hex_43.hex_bc.Thm_P2M_PI_IsoDetW_Loc_algebraMap_ne_zero__6cbe823fda71
import Theorems.hex_7e.hex_fa.Thm_P2M_PI_IsoDetW_Loc_spanSingleton_ne_zero__2b9a00487365
import Theorems.hex_f8.hex_e3.Thm_PI_IsoDetW_Loc_pi_inf_pi
import Theorems.hex_a5.hex_3b.Thm_PI_IsoDetW_Loc_toNat_sum
import Theorems.hex_51.hex_ed.Thm_PI_IsoDetW_Loc_exists_sandwich
import Theorems.hex_9b.hex_10.Thm_PI_IsoDetW_Loc_lidx_eq
import Theorems.hex_5f.hex_ed.Thm_PI_IsoDetW_Loc_lidx_frac
import Theorems.hex_9c.hex_1f.Thm_PI_IsoDetW_Loc_localization_pi
import Theorems.hex_7c.hex_67.Thm_PI_IsoDetW_Loc_rlen_ne_top
import Theorems.hex_86.hex_45.Thm_PI_IsoDetW_Loc_rlen_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IsoDetW PI.IsoDetW.Loc
open PI.IsoDetDefs IsDedekindDomain
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "FI" => FractionalIdeal (nonZeroDivisors R) K
omit [DecidableEq ι]
namespace PI.IsoDetW.Loc
theorem _root_.solution (P : HeightOneSpectrum R) (c b : ι → FI) (hc : ∀ i, c i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    lidx P.asIdeal (Submodule.pi Set.univ (fun i => (c i : Submodule R K)))
      (Submodule.pi Set.univ (fun i => (b i : Submodule R K))) =
      ∑ i, (FractionalIdeal.count K P (b i) - FractionalIdeal.count K P (c i)) := by
  have hinf : ∀ i, c i ⊓ b i ≠ 0 := by
    intro i
    obtain ⟨r, hr, hr1, -⟩ := exists_sandwich (c i) (hc i)
    obtain ⟨t, ht, ht1, -⟩ := exists_sandwich (b i) (hb i)
    have hle : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K (r * t)) ≤ c i ⊓ b i :=
      le_inf ((span_le_span t (by rw [map_mul, mul_comm])).trans hr1)
        ((span_le_span r (by rw [map_mul])).trans ht1)
    intro h0
    rw [h0, FractionalIdeal.le_zero_iff] at hle
    exact spanSingleton_ne_zero' (algebraMap_ne_zero' (mul_ne_zero hr ht)) hle
  have hf1 : ∀ i, relative₂ (localization₂ P.asIdeal ((c i : Submodule R K) ⊓ (b i : Submodule R K)))
      (localization₂ P.asIdeal (c i : Submodule R K)) ≠ ⊤ := by
    intro i
    have := rlen_ne_top P (hinf i) (inf_le_left : c i ⊓ b i ≤ c i)
    rwa [FractionalIdeal.coe_inf] at this
  have hf2 : ∀ i, relative₂ (localization₂ P.asIdeal ((c i : Submodule R K) ⊓ (b i : Submodule R K)))
      (localization₂ P.asIdeal (b i : Submodule R K)) ≠ ⊤ := by
    intro i
    have := rlen_ne_top P (hinf i) (inf_le_right : c i ⊓ b i ≤ b i)
    rwa [FractionalIdeal.coe_inf] at this
  rw [lidx_eq, pi_inf_pi, localization_pi, localization_pi, localization_pi, rlen_pi, rlen_pi, toNat_sum _ hf1, toNat_sum _ hf2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lidx_frac P (hc i) (hb i), lidx_eq]
end PI.IsoDetW.Loc
