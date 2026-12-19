-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isUnit_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:02:58.805647+00:00
-- url     : https://prove2.me/submissions/66f91932-2f5c-46d5-89bf-2ec522a472fd

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_d6.hex_4f.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_fixed_twist
import Theorems.hex_5c.hex_07.Thm_GroundTheory_PAdicHodge_ACris_iotaB_aInfToBCris
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_0d.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iotaB_periodTCris_eq
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_5f.hex_fb.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_fixed
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def
import Theorems.hex_e4.hex_96.Thm_GroundTheory_PAdicHodge_gal_smul_wittToBDeRhamPlus
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

/- Private copy of GroundTheory.PAdicHodge.ACris.isUnit_periodTCris with its own proof. -/
section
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.isUnit_periodTCris : IsUnit (periodTCris hε) :=
  IsLocalization.Away.algebraMap_isUnit _
end GroundTheory.PAdicHodge.ACris
end
end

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
set_option maxHeartbeats 3200000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]
    {b : BCris hε} (hb0 : b ≠ 0) {i : ℤ} {u : 𝔹ˣ}
    (hyu : iotaB hε hζ b = algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR (u : 𝔹))
    {f : ℕ} (hf : 0 < f) {c : (AInf ℂ_[p] p)ˣ} {ψ : Gal(PadicAlgCl p/L) → ℚ_[p]ˣ}
    (huL : ∀ σ : Gal(PadicAlgCl p/L), σ • (u : 𝔹) = algebraMap ℚ_[p] 𝔹 (ψ σ) * u)
    (hc : ∀ σ : Gal(PadicAlgCl p/L), ∃ z : ℤ_[p], (z : ℚ_[p]) = ((ψ σ : ℚ_[p]ˣ) : ℚ_[p]) ^ f ∧
      σ • (c : AInf ℂ_[p] p) = IsPerfectoidField.padicIntToWitt p z * (c : AInf ℂ_[p] p)) :
    IsUnit b := by
  have := isDomain_bCris hε hζ
  have hT : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2 (fontaineT_ne_zero hε hζ)
  obtain ⟨C, hCdef⟩ : ∃ C : 𝔹dR,
      C = algebraMap 𝔹 𝔹dR (wittToBDeRhamPlus (normInteger ℂ_[p]) p (c : AInf ℂ_[p] p)) := ⟨_, rfl⟩
  have hC0 : C ≠ 0 := by
    rw [hCdef]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2
      ((c.isUnit.map (wittToBDeRhamPlus (normInteger ℂ_[p]) p)).ne_zero)
  have hCσ : ∀ σ : Gal(PadicAlgCl p/L),
      σ • C = algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 (ψ σ)) ^ f * C := fun σ => by
    obtain ⟨z, hz, hzc⟩ := hc σ
    rw [hCdef, gal_smul_algebraMap_bDeRham, gal_smul_wittToBDeRhamPlus, hzc, map_mul, map_mul,
      ← IsPerfectoidField.algebraMap_padic_coe, hz, map_pow, map_pow]
  obtain ⟨cB, hcBdef⟩ : ∃ cB : BCris hε, cB = aInfToBCris hε (c : AInf ℂ_[p] p) := ⟨_, rfl⟩
  have hcB : IsUnit cB := by rw [hcBdef]; exact c.isUnit.map _
  have hιc : iotaB hε hζ ↑hcB.unit = C := by rw [IsUnit.unit_spec, hcBdef, hCdef, iotaB_aInfToBCris]
  have hιT : iotaB hε hζ ↑(isUnit_periodTCris hε).unit = algebraMap 𝔹 𝔹dR (fontaineT ε hε) := by
    rw [IsUnit.unit_spec, iotaB_periodTCris_eq]
  refine isUnit_of_fixed_twist (G := Gal(PadicAlgCl p/L)) (iotaB hε hζ) (iotaB_injective hε hζ)
    (fun σ y => galB hε σ y) (fun σ y => iotaB_galB (K := L) hε hζ σ y)
    (fun B hB0 hB => isUnit_of_galB_fixed hε hζ (L := L) hB0 hB) hb0 hf hcB.unit
    (isUnit_periodTCris hε).unit (-(i * f)) fun σ => ?_
  rw [hιc, hιT, hyu]
  have hψ0 : algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 (ψ σ)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2
      ((map_ne_zero_iff _ (algebraMap ℚ_[p] 𝔹).injective).2 (Units.ne_zero _))
  have hsimp : (algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR (u : 𝔹)) ^ f * C⁻¹ *
      algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ (-(i * f)) = algebraMap 𝔹 𝔹dR (u : 𝔹) ^ f * C⁻¹ := by
    rw [mul_pow, ← zpow_natCast (_ ^ i), ← zpow_mul, zpow_neg]
    have hTz : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ (i * (f : ℤ)) ≠ 0 := zpow_ne_zero _ hT
    field_simp
  rw [hsimp, gal_smul_bDeRham_def, map_mul, map_pow, map_inv₀, ← gal_smul_bDeRham_def,
    ← gal_smul_bDeRham_def, gal_smul_algebraMap_bDeRham, huL σ, hCσ σ, map_mul, mul_pow]
  field_simp
end GroundTheory.PAdicHodge.ACris
