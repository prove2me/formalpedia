-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.projected_block_lower_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:53.506757+00:00
-- url     : https://prove2.me/submissions/b7682a2b-a6bd-4aa3-9f9b-c41068e82897

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_3e.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_kap_pj
import Theorems.hex_3b.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_pj_mul_ne
import Theorems.hex_75.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_blk_zero
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_03.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx2_blk_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
section gen
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
private theorem ne_and_unique_index_of_up {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) {ρ ρ' : M.Ty P}
    (hU : M.Up P l ρ ρ') : ρ ≠ ρ' ∧ ∀ j, j ≠ l → ¬ M.Up P j ρ ρ' := by
  rw [Finset.mem_Icc] at hl
  obtain ⟨i, hi⟩ : ∃ i : Fin (P.k - 1), (i : ℕ) + 1 = l := ⟨⟨l - 1, by omega⟩, show l - 1 + 1 = l by omega⟩
  have h1 := hU i
  rw [if_pos hi] at h1
  refine ⟨fun h => ?_, fun j hj h2 => ?_⟩
  · subst h
    omega
  · have h3 := h2 i
    rw [if_neg (by omega)] at h3
    omega
end gen
section intw
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
  (hsm : ∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') ρ,
      Gauge.rawR P Bs.μsec e (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ ∈ MA.smSub P.r P.TT)
include hsm
end intw
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
end

set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
theorem _root_.solution (hR : Rai κ S) {B : A} (hB : ∀ f, Commute (κ f) B) {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1))
    {ρ ρ' : M.Ty P} (hU : M.Up P l ρ ρ') (Y : ℂ) :
    pj κ ρ' * (B + ∑ j ∈ Finset.Icc 1 (P.k - 1), S j * κ (fun π => M.xEx P {j} π Y)) * pj κ ρ =
      M.xEx P {l} ρ Y • (pj κ ρ' * S l * pj κ ρ) := by
  obtain ⟨hne, hoth⟩ := ne_and_unique_index_of_up hl hU
  have hc : pj κ ρ' * B = B * pj κ ρ' := (hB _).eq
  have hB0 : pj κ ρ' * B * pj κ ρ = 0 := by
    rw [hc, mul_assoc, pj_mul_ne κ (Ne.symm hne), mul_zero]
  have hterm : ∀ j, pj κ ρ' * (S j * κ (fun π => M.xEx P {j} π Y)) * pj κ ρ =
      M.xEx P {j} ρ Y • (pj κ ρ' * S j * pj κ ρ) := by
    intro j
    rw [← mul_assoc, mul_assoc _ (κ _), kap_pj, mul_smul_comm]
  rw [mul_add, add_mul, hB0, zero_add, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_eq_single l]
  · intro j _ hjl
    rw [blk_zero κ S hR (hoth j hjl), smul_zero]
  · intro h
    exact absurd hl h
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
