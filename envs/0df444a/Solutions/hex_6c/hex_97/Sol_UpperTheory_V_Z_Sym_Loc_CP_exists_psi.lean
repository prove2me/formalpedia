-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:30:16.014923+00:00
-- url     : https://prove2.me/submissions/484d1a8d-07f4-4c5b-be02-5ccf579123bc

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Theorems.hex_b7.hex_a1.Thm_UpperTheory_V_Z_Sym_Loc_CP_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {s : K} {β : Etau K τ} (hD : τ ^ 2 - 4 ≠ 0) (hs : s ≠ 0) (hβ : IsUnit β) (y y' : Etau K τ) :
    ∃ v, ∀ b, psi s β v b = (b * star y).im • y' + (b * star y').im • y := by
  have hDu : IsUnit (algebraMap K (Etau K τ) (τ ^ 2 - 4)) := (isUnit_iff_ne_zero.mpr hD).map _
  have hΩ2 : (ω - star ω : Etau K τ) * (ω - star ω) = algebraMap K (Etau K τ) (τ ^ 2 - 4) := by
    ext <;> simp [pow_two] <;> ring
  have hΩu : IsUnit (ω - star ω : Etau K τ) := isUnit_of_mul_isUnit_left (hΩ2 ▸ hDu)
  have htr : algebraMap K (Etau K τ) (QuadraticAlgebra.trace (star y * y')) = star y * y' + y * star y' := by
    ext <;> simp [QuadraticAlgebra.trace_def] <;> ring
  have hk : algebraMap K (Etau K τ) s * algebraMap K (Etau K τ) (s * (τ ^ 2 - 4))⁻¹ *
      algebraMap K (Etau K τ) (τ ^ 2 - 4) = 1 := by
    rw [← map_mul, ← map_mul, ← map_one (algebraMap K (Etau K τ))]; congr 1; field_simp
  have hsub : ∀ z : Etau K τ, algebraMap K (Etau K τ) z.im * (ω - star ω) = z - star z := by
    intro z; rw [QuadraticAlgebra.sub_star z, Algebra.smul_def]
  have hinv : ((hβ.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ) * β = 1 := by
    have := hβ.unit.inv_mul; rwa [hβ.unit_spec] at this
  refine ⟨((s * (τ ^ 2 - 4))⁻¹ * QuadraticAlgebra.trace (star y * y'),
    -(2 * (algebraMap K (Etau K τ) (s * (τ ^ 2 - 4))⁻¹ *
      (y * y' * (ω - star ω) * ((hβ.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ))))), fun b => ?_⟩
  have hs1 := hsub (b * star y)
  have hs2 := hsub (b * star y')
  rw [star_mul, star_star] at hs1 hs2
  apply hΩu.mul_left_cancel
  simp only [psi_apply, Algebra.smul_def, map_mul]
  linear_combination
    (algebraMap K (Etau K τ) s * algebraMap K (Etau K τ) (s * (τ ^ 2 - 4))⁻¹ *
        algebraMap K (Etau K τ) (QuadraticAlgebra.trace (star y * y')) * b -
      2 * algebraMap K (Etau K τ) s * algebraMap K (Etau K τ) (s * (τ ^ 2 - 4))⁻¹ * y * y' *
        ((hβ.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ) * β * star b) * hΩ2 +
    (algebraMap K (Etau K τ) (QuadraticAlgebra.trace (star y * y')) * b -
      2 * y * y' * ((hβ.unit⁻¹ : (Etau K τ)ˣ) : Etau K τ) * β * star b) * hk +
    (-2 * y * y' * star b) * hinv + b * htr - y' * hs1 - y * hs2
end UpperTheory.V.Z.Sym.Loc.CP
