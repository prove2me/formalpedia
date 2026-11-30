-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.isTateMeas_mul_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:38:08.169139+00:00
-- url     : https://prove2.me/submissions/10366a73-d863-4257-9a06-ceb999211f35

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Theorems.hex_88.hex_3b.Thm_PositivityTheory_Pf1_LocalLanglands_hasExponent_mul_of_isUnram
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_72.hex_e1.Thm_GlobalTheory_LocLanglands_IsTateEps_unique
import Theorems.hex_29.hex_b8.Thm_GlobalTheory_LocLanglands_valuation_eq_iff_ord
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {t : ℝ} {e : ℂ}
namespace PositivityTheory.Pf1.LocalLanglands
theorem _root_.solution {μ : kˣ →* ℂˣ} (hμ : IsUnram μ) {c : kˣ} {a : ℕ} (hc : HasConductor ψ c)
    (ha : HasExponent χ a) {m : ℂˣ} (hm : ∀ r : kˣ, ord k r = ord k c - a → μ r = m) (he : IsTateMeas ψ t χ e) :
    IsTateMeas ψ t (χ * μ) (((m⁻¹ : ℂˣ) : ℂ) * e) := by
  obtain ⟨c', a', R, hc', ha', hR, rfl⟩ := he
  obtain rfl := ha'.unique ha
  have hord : ord k c' = ord k c :=
    valuation_eq_iff_ord.1 (le_antisymm ((hc _).1 ((hc' _).2 le_rfl)) ((hc' _).1 ((hc _).2 le_rfl)))
  refine ⟨c', a', R, hc', (hasExponent_mul_of_isUnram hμ).2 ha', hR, ?_⟩
  have hs : ∑ r ∈ R, ((((χ * μ) r)⁻¹ : ℂˣ) : ℂ) * (ψ (r : k) : ℂ) =
      ((m⁻¹ : ℂˣ) : ℂ) * ∑ r ∈ R, (((χ r)⁻¹ : ℂˣ) : ℂ) * (ψ (r : k) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [MonoidHom.mul_apply, hm r ((hR.1 r hr).trans (by rw [hord])), mul_inv, Units.val_mul]
    ring
  rw [hs]
  ring
end PositivityTheory.Pf1.LocalLanglands
