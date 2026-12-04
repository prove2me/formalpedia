-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_unramified_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:57.894479+00:00
-- url     : https://prove2.me/submissions/d9271a21-a073-4f8d-a525-da23387243d6

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_03.hex_ab.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_zpow_mul_unit
import Theorems.hex_ad.hex_18.Thm_GroundTheory_PAdicHodge_ACris_exists_gal_smul_unit
import Theorems.hex_97.hex_6a.Thm_GroundTheory_PAdicHodge_ACris_exists_twist_of_finite_image
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_65.hex_40.Thm_GroundTheory_PAdicHodge_EigenChar_eq_of_mul_eq
import Theorems.hex_4e.hex_e4.Thm_GroundTheory_PAdicHodge_EigenChar_exists_eigenChar
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_27.hex_d4.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_gal_smul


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hST : SenTateCharacters p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {y : 𝔹dR}
    (hy0 : y ≠ 0) (hyσ : ∀ σ : Gal(PadicAlgCl p/K), ∃ q : ℚ_[p],
      σ • y = algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) * y) :
    ∃ (i : ℤ) (u : 𝔹ˣ), y = algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR (u : 𝔹) ∧
      ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), K ≤ L ∧ FiniteDimensional ℚ_[p] L ∧
      ∃ (f : ℕ) (c : (AInf ℂ_[p] p)ˣ) (ψ : Gal(PadicAlgCl p/L) → ℚ_[p]ˣ), 0 < f ∧
        (∀ σ : Gal(PadicAlgCl p/L), σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 (ψ σ) * u) ∧
        ∀ σ : Gal(PadicAlgCl p/L), ∃ z : ℤ_[p], (z : ℚ_[p]) = ((ψ σ : ℚ_[p]ˣ) : ℚ_[p]) ^ f ∧
          σ • (c : AInf ℂ_[p] p) = IsPerfectoidField.padicIntToWitt p z * (c : AInf ℂ_[p] p) := by
  classical
  obtain ⟨i, u, hyu⟩ := exists_eq_zpow_mul_unit hε hζ hy0
  have hT : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2 (fontaineT_ne_zero hε hζ)
  have huσ : ∀ σ : Gal(PadicAlgCl p/K), ∃ q : ℚ_[p], σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 q * u :=
    fun σ => by
      obtain ⟨q, hq⟩ := hyσ σ
      exact exists_gal_smul_unit hε σ (by rw [← hyu]; exact hq) hT
  have hx0 : thetaAlgHom p (u : 𝔹) ≠ 0 := (u.isUnit.map (thetaAlgHom p)).ne_zero
  have hθ : ∀ {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (σ : Gal(PadicAlgCl p/L)) (q : ℚ_[p]),
      σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 q * u →
        σ • thetaAlgHom p (u : 𝔹) = algebraMap ℚ_[p] ℂ_[p] q * thetaAlgHom p (u : 𝔹) := by
    intro L σ q h
    rw [thetaAlgHom_apply, ← thetaBDeRhamPlusField_gal_smul, h, ← thetaAlgHom_apply, map_mul,
      AlgHom.commutes]
    rfl
  obtain ⟨ψ, hψc, hψx⟩ := exists_eigenChar hx0 fun σ => (huσ σ).imp fun q h => hθ σ q h
  obtain ⟨L, hKL, hL, f, c, hf, hc⟩ := exists_twist_of_finite_image hx0 ψ hψc hψx
    (hST K ψ hψc _ hx0 hψx)
  refine ⟨i, u, hyu, L, hKL, hL, f, c, fun σ => ψ (galRes hKL σ), hf, fun σ => ?_, hc⟩
  obtain ⟨q, hq⟩ := huσ (galRes hKL σ)
  have hq' : σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 q * u := hq
  have h2 : q = ψ (galRes hKL σ) := eq_of_mul_eq hx0 ((hθ σ q hq').symm.trans (hψx (galRes hKL σ)))
  rw [hq', h2]
end GroundTheory.PAdicHodge.ACris
