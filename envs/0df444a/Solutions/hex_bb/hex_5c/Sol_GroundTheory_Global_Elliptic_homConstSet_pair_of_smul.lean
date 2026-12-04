-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.homConstSet_pair_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:31:20.109505+00:00
-- url     : https://prove2.me/submissions/ef8e2336-3652-43fb-81b0-129822d9e869

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_f2.hex_51.Thm_GroundTheory_Global_Elliptic_homConstSet_vc_pair
import Theorems.hex_f5.hex_6a.Thm_GroundTheory_Global_Elliptic_idealLattice_one_mul_lattice
import Theorems.hex_3e.hex_45.Thm_GroundTheory_Global_Elliptic_classGroup_smul_ellOf
import Theorems.hex_67.hex_a9.Thm_GroundTheory_Global_Elliptic_eq_image_mul_inv
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul
import Theorems.hex_56.hex_c3.Thm_GroundTheory_Global_Elliptic_idealLattice_mul
import Theorems.hex_0b.hex_39.Thm_GroundTheory_Global_Elliptic_latticeHom_eq_idealLattice
import Theorems.hex_c9.hex_d8.Thm_GroundTheory_Global_homConstSet_weierstrassCurve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {E E' : CMCurve K} {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : (ellMulAction σ₀ hK).smul (ClassGroup.mk K 𝔞) E.toEll = E'.toEll) :
    ∃ c : ℂ, c ≠ 0 ∧ (homConstSet E.curve E'.curve : Set ℂ) = (c * ·) '' idealLattice σ₀ ↑𝔞⁻¹ ∧
      (homConstSet E'.curve E.curve : Set ℂ) = (c⁻¹ * ·) '' idealLattice σ₀ ↑𝔞 := by
  obtain ⟨L, C, hL, hC, hE⟩ := E.exists_lattice σ₀ hK
  obtain ⟨L', hL'lat, hL'⟩ := exists_lattice_mul σ₀ hK L hL 𝔞
  have h1 := classGroup_smul_ellOf σ₀ hK L L' hL hL' 𝔞 hL'lat
  have h2 : E'.toEll = (CMCurve.ofLattice σ₀ L' hL').toEll := by
    rw [← h, ← hE]
    exact h1
  obtain ⟨C', hC'⟩ := (CMCurve.toEll_eq_iff _ _).1 h2
  have hC'' : C' • E'.curve = weierstrassCurve L' := hC'
  obtain ⟨d, hd, hset, hset'⟩ := homConstSet_vc_pair C C' hC hC''
  rw [homConstSet_weierstrassCurve, latticeHom_eq_idealLattice σ₀ hK L L' hL 𝔞⁻¹ hL'lat] at hset
  have hLL : L.lattice = idealLattice σ₀ ↑𝔞 * L'.lattice := by
    rw [hL'lat, ← mul_assoc, ← idealLattice_mul, Units.mul_inv, idealLattice_one_mul_lattice σ₀ L hL]
  rw [homConstSet_weierstrassCurve, latticeHom_eq_idealLattice σ₀ hK L' L hL' 𝔞 hLL] at hset'
  exact ⟨d⁻¹, inv_ne_zero hd, eq_image_mul_inv hd hset, eq_image_mul_inv (inv_ne_zero hd) hset'⟩
end GroundTheory.Global.Elliptic
