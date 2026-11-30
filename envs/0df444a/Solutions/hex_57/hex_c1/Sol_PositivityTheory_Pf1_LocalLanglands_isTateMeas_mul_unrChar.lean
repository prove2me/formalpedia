-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.isTateMeas_mul_unrChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:04:51.781298+00:00
-- url     : https://prove2.me/submissions/69944817-5aa9-4f17-ab04-6d94a2cac7e7

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Theorems.hex_8d.hex_55.Thm_PositivityTheory_Pf1_LocalLanglands_isTateMeas_mul_of_const
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_SmGL_isUnram_unrChar
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {t : ℝ} {e : ℂ}
namespace PositivityTheory.Pf1.LocalLanglands
theorem _root_.solution (α : ℂˣ) {c : kˣ} {a : ℕ} (hc : HasConductor ψ c) (ha : HasExponent χ a)
    (he : IsTateMeas ψ t χ e) :
    IsTateMeas ψ t (χ * GlobalTheory.SmGL.unrChar k α) (((α ^ ((a : ℤ) - ord k c) : ℂˣ) : ℂ) * e) := by
  have := isTateMeas_mul_of_const (isUnram_unrChar k α) hc ha (m := α ^ (ord k c - a))
    (fun r hr => by rw [GlobalTheory.SmGL.unrChar_apply, hr]) he
  rwa [← zpow_neg, neg_sub] at this
end PositivityTheory.Pf1.LocalLanglands
