-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_iotaB_eq_uBdR_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:56.30277+00:00
-- url     : https://prove2.me/submissions/8162ad63-7812-4871-976e-a74f2b971ab4

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_aa.hex_e1.Thm_GroundTheory_PAdicHodge_ACris_iotaB_periodTCris
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_3e.hex_9b.Thm_GroundTheory_PAdicHodge_gal_smul_uBdR_eq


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 16000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    {u : BCris hε}
    (hu : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ u - u =
      algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) :
    ∃ k : K, iotaB hε hζ u = algebraMap 𝔹 𝔹dR (uBdR p + algClToBdR p k) := by
  have hιt : iotaB hε hζ (periodTCris hε) = algebraMap 𝔹 𝔹dR (fontaineT ε hε) :=
    (iotaB_periodTCris hε hζ).trans (congrArg _ (iota_periodT hε))
  have hιA : ∀ q : ℚ_[p], iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) q) =
      algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) := fun q =>
    (iotaB_algebraMap_padic hε hζ q).trans (IsScalarTower.algebraMap_apply ℚ_[p] 𝔹 𝔹dR q)
  have hfixw : ∀ σ : Gal(PadicAlgCl p/K), σ • (iotaB hε hζ u - algebraMap 𝔹 𝔹dR (uBdR p)) =
      iotaB hε hζ u - algebraMap 𝔹 𝔹dR (uBdR p) := by
    intro σ
    have hgy : galB hε σ u = u + algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) *
        periodTCris hε := by
      linear_combination hu σ
    have h1 : σ • iotaB hε hζ u = iotaB hε hζ u + algebraMap 𝔹 𝔹dR
        (algebraMap ℚ_[p] 𝔹 (kummerC hε hζ σ : ℚ_[p]) * fontaineT ε hε) := by
      rw [← iotaB_galB, hgy, map_add, map_mul, hιA, hιt, map_mul]
    have h2 : σ • algebraMap 𝔹 𝔹dR (uBdR p) = algebraMap 𝔹 𝔹dR (uBdR p) + algebraMap 𝔹 𝔹dR
        (algebraMap ℚ_[p] 𝔹 (kummerC hε hζ σ : ℚ_[p]) * fontaineT ε hε) := by
      rw [gal_smul_algebraMap_bDeRham, gal_smul_uBdR_eq hε hζ σ, map_add]
    rw [smul_sub, h1, h2]
    ring
  obtain ⟨k, hk⟩ := bDeRham_fixed K _ hfixw
  rw [algebraMap_intermediateField_bDeRham] at hk
  refine ⟨k, ?_⟩
  rw [map_add]
  linear_combination -hk
end GroundTheory.PAdicHodge.ACris
