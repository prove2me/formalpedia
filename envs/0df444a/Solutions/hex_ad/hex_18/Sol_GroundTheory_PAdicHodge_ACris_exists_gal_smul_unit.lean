-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_gal_smul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:01.018589+00:00
-- url     : https://prove2.me/submissions/0dc630bd-917d-482e-8367-402dd526fa6a

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def
import Theorems.hex_7f.hex_b0.Thm_GroundTheory_PAdicHodge_gal_smul_fontaineT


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
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {i : ℤ} {u : 𝔹} {q : ℚ_[p]}
    (h : σ • (algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR u) =
      algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) *
        (algebraMap 𝔹 𝔹dR (fontaineT ε hε) ^ i * algebraMap 𝔹 𝔹dR u))
    (hT : algebraMap 𝔹 𝔹dR (fontaineT ε hε) ≠ 0) :
    ∃ q' : ℚ_[p], σ • u = algebraMap ℚ_[p] 𝔹 q' * u := by
  set χ : ℚ_[p] := ((cycloChar L σ : ℤ_[p]) : ℚ_[p])
  have hχ : χ ≠ 0 := by
    intro h0
    have := (cycloChar L σ).isUnit.map (PadicInt.Coe.ringHom (p := p))
    exact this.ne_zero h0
  refine ⟨q * χ⁻¹ ^ i, IsFractionRing.injective 𝔹 𝔹dR ?_⟩
  set A := algebraMap 𝔹 𝔹dR
  have hσT : σ • A (fontaineT ε hε) = A (algebraMap ℚ_[p] 𝔹 χ) * A (fontaineT ε hε) := by
    rw [gal_smul_algebraMap_bDeRham, gal_smul_fontaineT, map_mul]
  have hAχ : A (algebraMap ℚ_[p] 𝔹 χ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2
      ((map_ne_zero_iff _ (algebraMap ℚ_[p] 𝔹).injective).2 hχ)
  rw [gal_smul_bDeRham_def, map_mul, map_zpow₀, ← gal_smul_bDeRham_def, ← gal_smul_bDeRham_def,
    hσT, gal_smul_algebraMap_bDeRham] at h
  set Aq : ℚ_[p] →+* 𝔹dR := A.comp (algebraMap ℚ_[p] 𝔹) with hAq
  have eAq : ∀ r : ℚ_[p], A (algebraMap ℚ_[p] 𝔹 r) = Aq r := fun r => rfl
  rw [map_mul, eAq, map_mul, map_zpow₀, map_inv₀]
  rw [eAq, eAq] at h
  rw [eAq] at hAχ
  have hTi : A (fontaineT ε hε) ^ i ≠ 0 := zpow_ne_zero _ hT
  have hχi : Aq χ ^ i ≠ 0 := zpow_ne_zero _ hAχ
  rw [mul_zpow] at h
  have h2 : A (fontaineT ε hε) ^ i * (Aq χ ^ i * A (σ • u)) =
      A (fontaineT ε hε) ^ i * (Aq q * A u) := by
    linear_combination h
  have h3 := mul_left_cancel₀ hTi h2
  rw [inv_zpow', zpow_neg]
  field_simp
  linear_combination h3
end GroundTheory.PAdicHodge.ACris
