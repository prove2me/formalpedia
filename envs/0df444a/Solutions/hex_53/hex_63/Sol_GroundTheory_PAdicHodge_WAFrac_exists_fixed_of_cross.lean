-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_fixed_of_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:22:03.383686+00:00
-- url     : https://prove2.me/submissions/784de4b9-8af4-4d50-9368-2bd43f6ae15d

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_d3.hex_74.Thm_GroundTheory_PAdicHodge_WAFrac_smul_div_eq_of_cross
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_21.hex_f5.Thm_GroundTheory_PAdicHodge_ACris_algClToBdRField_apply
import Theorems.hex_e0.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_exists_bCris_fixed
import Theorems.hex_b3.hex_83.Thm_GroundTheory_PAdicHodge_ACris_fracBCris_fixed
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_8c.hex_72.Thm_GroundTheory_PAdicHodge_ACris_iotaB_mem_fracBCris
import Theorems.hex_5b.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_galB_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
include hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (x y : BCris hε) (hy : y ≠ 0)
    (h : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ x * y = x * galB hε σ y) :
    ∃ z : BCris hε, (∀ σ : Gal(PadicAlgCl p/K), galB hε σ z = z) ∧ x = z * y := by
  have hιy : iotaB hε hζ y ≠ 0 := fun h0 => hy (iotaB_injective hε hζ (by rw [h0, map_zero]))
  have hμF : iotaB hε hζ x / iotaB hε hζ y ∈ fracBCris hε hζ :=
    div_mem (iotaB_mem_fracBCris hε hζ x) (iotaB_mem_fracBCris hε hζ y)
  have hμfix : ∀ σ : Gal(PadicAlgCl p/K), σ • (iotaB hε hζ x / iotaB hε hζ y) = iotaB hε hζ x / iotaB hε hζ y :=
    smul_div_eq_of_cross (iotaB hε hζ) (fun σ : Gal(PadicAlgCl p/K) => galB hε σ)
      (fun σ z => iotaB_galB hε hζ σ z) hιy
      (fun σ h0 => hy (galB_injective hε σ (iotaB_injective hε hζ (by rw [h0, map_zero, map_zero])))) h
  obtain ⟨k, hk, hμk⟩ := fracBCris_fixed hε hζ hμF hμfix
  obtain ⟨z, hz, hzk⟩ := exists_bCris_fixed hε hζ hk
  refine ⟨z, hz, iotaB_injective hε hζ ?_⟩
  have e1 : iotaB hε hζ z = iotaB hε hζ x / iotaB hε hζ y :=
    hzk.trans ((algClToBdRField_apply k).symm.trans hμk.symm)
  rw [map_mul, e1, div_mul_cancel₀ _ hιy]
end GroundTheory.PAdicHodge.WAFrac
