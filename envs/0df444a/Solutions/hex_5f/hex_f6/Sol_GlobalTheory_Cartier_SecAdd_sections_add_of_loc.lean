-- Prove2me | solution 1 for GlobalTheory.Cartier.SecAdd.sections_add_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:26:32.629973+00:00
-- url     : https://prove2.me/submissions/29f82a67-28cb-4a4b-8eb8-ff6dda084611

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Theorems.hex_de.hex_85.Thm_GlobalTheory_Cartier_SecAdd_mul_le_sections_add
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecAdd
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.Cartier.SecAdd
theorem _root_.solution [IsAffine X]
    (hloc : ∀ (D : CartierDiv X) (x : X) (g : X.functionFieldˣ), D.IsEqn x g →
      ∀ f : X.functionField, RegAt x (f * g) →
        ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧ s • f ∈ D.sections)
    (D E : CartierDiv X) : (D + E).sections = D.sections * E.sections := by
  refine le_antisymm (fun h hh => ?_) (mul_le_sections_add D E)
  let 𝔞 : Ideal Γ(X, ⊤) := (D.sections * E.sections).comap (LinearMap.toSpanSingleton _ _ h)
  have mem𝔞 (a : Γ(X, ⊤)) : a ∈ 𝔞 ↔ a • h ∈ D.sections * E.sections := Iff.rfl
  have cover : ∀ x : X, ∃ a ∈ 𝔞, x ∈ X.basicOpen a := by
    intro x
    obtain ⟨g, hg⟩ := D.exists_isEqn x
    obtain ⟨g', hg'⟩ := E.exists_isEqn x
    have hreg : RegAt x (h * ((g * g' : X.functionFieldˣ) : X.functionField)) :=
      (hg.add hg').regularAt_iff.1 (mem_sections.1 hh x)
    obtain ⟨s, hs, hsD⟩ := hloc D x g hg ((g : X.functionField)⁻¹) (by
      rw [inv_mul_cancel₀ g.ne_zero]; exact (unitAt_one x).regAt)
    obtain ⟨s', hs', hsE⟩ := hloc E x g' hg' (h * g) (by
      rw [Units.val_mul, ← mul_assoc] at hreg; exact hreg)
    refine ⟨s * s', ?_, ?_⟩
    · rw [mem𝔞]
      have e : (s * s') • h = (s • (g : X.functionField)⁻¹) * (s' • (h * g)) := by
        rw [smul_mul_smul_comm]
        congr 1
        field_simp
      rw [e]
      exact Submodule.mul_mem_mul hsD hsE
    · rw [Scheme.basicOpen_mul]
      exact ⟨hs, hs'⟩
  have htop : 𝔞 = ⊤ := by
    rw [← Ideal.span_eq 𝔞, ← (isAffineOpen_top X).iSup_basicOpen_eq_self_iff, eq_top_iff]
    intro x _
    obtain ⟨a, ha, hx⟩ := cover x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨a, ha⟩, hx⟩
  have h1 : (1 : Γ(X, ⊤)) ∈ 𝔞 := htop ▸ Submodule.mem_top
  rw [mem𝔞, one_smul] at h1
  exact h1
end GlobalTheory.Cartier.SecAdd
