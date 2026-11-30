-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasTest.tate_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:16.687685+00:00
-- url     : https://prove2.me/submissions/38e23c5a-d68d-4d37-abfa-8c775ceca8b9

import Mathlib
import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_65.hex_bf.Thm_GlobalTheory_LocLanglands_existsUnique_isTateEps
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasTest
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ψ : AddChar k Circle} {χ : kˣ →* ℂˣ} {t : ℝ}
namespace GlobalTheory.LocLanglands.MeasTest
theorem _root_.solution (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hχ : IsSmoothChar χ) (ht : 0 < t) :
    ∃ e : ℂˣ, IsTateMeas ψ t χ e := by
  obtain ⟨⟨e, he, -⟩, hne⟩ := existsUnique_isTateEps ψ hψ h1 χ hχ
  have h0 := hne e he
  obtain ⟨c, a, R, hc, ha, hR, rfl⟩ := he
  have hn : (0 : ℝ) < nabs k c := by
    unfold nabs; exact_mod_cast MeasureTheory.distribHaarChar_pos
  refine ⟨Units.mk0 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos ht hn).ne') (right_ne_zero_of_mul h0)),
    c, a, R, hc, ha, hR, rfl⟩
end GlobalTheory.LocLanglands.MeasTest
