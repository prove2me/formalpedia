-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:54:04.981497+00:00
-- url     : https://prove2.me/submissions/149d61f7-f97c-456d-9b2b-4c5bf3bc3a13

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_4a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlace
import Theorems.hex_96.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_mem_mCoordIdeal_iff
import Theorems.hex_90.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_coe_aeval_ratio
import Theorems.hex_1c.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_aeval_residue
import Theorems.hex_f0.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_valuation_prod
import Theorems.hex_1d.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_prod_valuation_pos
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_08.hex_05.Thm_GroundTheory_FunctionField_Place_valuation_lt_one_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fe.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_ChartResidueDegree_ratio_23e579f45365
import Theorems.hex_64.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_coe_aeval_ratio_3a0d7bd51278


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
variable (v : Place (ZMod p) K) (w : (Σ k, J k) → K) (c : ∀ k, J k)
variable {v w c}
variable (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hle : ∀ k i, v.valuation (w ⟨k, i⟩) ≤ v.valuation (w ⟨k, c k⟩))
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre
theorem _root_.solution {g : MRing J} {e : B → ℕ} (hg : IsMultiHomog g e) :
    g ∈ mCoordIdeal (fun q => residue v.ring (ratio v w c hc hle q)) ↔
      v.valuation (aeval w g) < ∏ k, v.valuation (w ⟨k, c k⟩) ^ e k := by
  refine (mem_mCoordIdeal_iff _ hg).trans (Iff.trans (Eq.congr_left (aeval_residue hc hle g)) ?_)
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← v.valuation_lt_one_iff,
    coe_aeval_ratio hc hle hg, map_mul, map_inv₀, valuation_prod,
    mul_inv_lt_iff₀ (prod_valuation_pos hc e), one_mul]
end GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre
