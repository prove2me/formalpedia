-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeFE.L_locRam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:53.17495+00:00
-- url     : https://prove2.me/submissions/1ce9f663-d6e2-4e08-8d87-2932a87812d0

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_22.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeCharacterConductorExponentStatement
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityTypeStatement
import Definitions.hex_ec.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterNotNormPowerStatement
import Definitions.hex_1b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeLFunctionEulerProductStatement
import Definitions.hex_a2.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAdditiveCharacterEqAdelicStatement
import Definitions.hex_b3.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteEpsilonFactorDependenceOnSStatement
import Definitions.hex_7a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HaarIntegralIntegersFiniteSumStatement
import Definitions.hex_3f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeGaussSumLocalTermStatement
import Definitions.hex_8c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeTateFunctionalEquation
import Theorems.hex_61.hex_78.Thm_GlobalTheory_CompanionTheory_HeckeFE_L_cond
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_CompanionTheory_HeckeFE_ord_unif
import Theorems.hex_15.hex_c3.Thm_GlobalTheory_CompanionTheory_HeckeFE_differentExp_eq
import Theorems.hex_cb.hex_3d.Thm_GlobalTheory_CompanionTheory_HeckeFE_L_ramInt
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_08.hex_6c.Thm_GlobalTheory_CompanionTheory_HeckeBridge_coe_localComponent
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_d2.hex_51.Thm_GroundTheory_Global_HeckeCharacter_condExp_eq
import Theorems.hex_bc.hex_26.Thm_GroundTheory_Global_HeckeCharacter_localEpsilon_half_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFE
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.HeckeFE
theorem _root_.solution (χ : HChar E) (hu : IsUnitary χ) (v : HeightOneSpectrum (𝓞 E)) {m : ℕ} (hm : m ≠ 0) (h : ExpAt χ v m) :
    localEpsilon (localChar (toHecke χ hu) v) (localAdelicChar E v) (1 / 2) = locEps χ v m (1 / 2) := by
  have hc := L_cond χ hu v m h
  have hv : v.asIdeal ∣ (toHecke χ hu).conductor := by
    by_contra hd
    exact hm (hc ▸ multiplicity_eq_zero.2 hd)
  have hN : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  rw [(toHecke χ hu).localEpsilon_half_of_dvd v hv (atFin v (unif v ^ (m + diffExp v)))
    (by rw [ord_unif, differentExp_eq, HeckeCharacter.condExp_eq, hc]; push_cast; rfl),
    L_ramInt χ hu v hm h, coe_localComponent, locEps, if_neg hm, hc]
  set c : ℂ := ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ ((m : ℂ) / 2) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, Ne, Complex.cpow_eq_zero_iff]
    tauto
  have h1 : (Real.sqrt ((Ideal.absNorm v.asIdeal ^ m : ℕ) : ℝ) : ℂ) = c := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _), hcdef]
    push_cast
    rw [← Complex.natCast_cpow_natCast_mul]
    congr 1
    ring
  have h2 : (((Ideal.absNorm v.asIdeal ^ m : ℕ) : ℂ)) = c * c := by
    rw [hcdef, ← Complex.cpow_add _ _ hN]
    push_cast
    rw [add_halves, Complex.cpow_natCast]
  have h3 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) * ((m + diffExp v : ℕ) : ℂ)) *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ ((diffExp v : ℂ) / 2) = c⁻¹ := by
    rw [← Complex.cpow_add _ _ hN, hcdef, ← Complex.cpow_neg]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  have h4 : ((χ.locK v (unif v ^ (m + diffExp v)) : ℂˣ) : ℂ) = ((χ.loc v (atFin v (unif v ^ (m + diffExp v))) : ℂˣ) : ℂ) := rfl
  rw [h4]
  have h5 : c * (c * c)⁻¹ = c⁻¹ := by
    field_simp
  linear_combination (((χ.loc v (atFin v (unif v ^ (m + diffExp v))) : ℂˣ) : ℂ) * gaussSumAt χ v m (unif v ^ (m + diffExp v))) * (h5 - h3)
end GlobalTheory.CompanionTheory.HeckeFE
