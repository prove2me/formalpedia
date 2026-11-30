-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.proj_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:22:18.407938+00:00
-- url     : https://prove2.me/submissions/72b401ad-fbcd-4a62-8ef4-703bceb162b5

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_e9.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_first_projection_preserves_ok
import Theorems.hex_89.hex_36.Thm_Formalism_FourierDecayAlt_P_Qx8_xC_sep
import Theorems.hex_52.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx8_FFl_GGinv
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.M
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (hP : TPreservesFF) (P : M.Par) (hOK : P.OK) (z z' : Fin (2 * P.r + P.k + 1) → ℂ)
    (hz : inWb P.k P.r z) (hz' : inWb P.k P.r z')
    (π : Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (D : Set (Mx P.k P.r))
    (hD : IsDom P.k P.r z z' (Fin.last P.r) D) (hGG : ∀ g ∈ D, GGl P.k P.r z z' g ≠ 0)
    (S : ∀ g, g ∈ Glev P.k P.r (Fin.last P.r) ∩ D → M.Ty (P1 P) → Submodule ℂ Wq)
    (hS : ∀ g hg, ∀ J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D, ∀ σ, ∀ v ∈ S g hg σ, ∀ Y : ℂ,
        tL P.k P.r z z' (Fin.last P.r) Y 1 1 J' g v = ((GGl P.k P.r z z' g : ℂ) * M.xC (P1 P) σ Y) • J' g v)
    {J : Mx P.k P.r → (Wq →L[ℂ] Wp)} (hJ : J ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D) (σ₀ : M.Ty (P1 P)) :
    ∃ K ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D, ∀ g hg, ∀ σ', ∀ v ∈ S g hg σ',
      K g v = (if σ' = σ₀ then (1 : ℂ) else 0) • J g v := by
  classical
  have hsep : ∀ σ : M.Ty (P1 P), ∃ Y, σ ≠ σ₀ → M.xC (P1 P) σ₀ Y ≠ M.xC (P1 P) σ Y := by
    intro σ
    by_cases h : σ = σ₀
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨Y, hY⟩ := xC_sep (first_projection_preserves_ok hOK) (Ne.symm h)
      exact ⟨Y, fun _ => hY⟩
  choose Ys hYs using hsep

  let B : M.Ty (P1 P) → (Mx P.k P.r → (Wq →L[ℂ] Wp)) → (Mx P.k P.r → (Wq →L[ℂ] Wp)) := fun σ J' =>
    (M.xC (P1 P) σ₀ (Ys σ) - M.xC (P1 P) σ (Ys σ))⁻¹ •
      ((fun g => ((GGl P.k P.r z z' g : ℝ) : ℂ)⁻¹ • tL P.k P.r z z' (Fin.last P.r) (Ys σ) 1 1 J' g) +
        (-M.xC (P1 P) σ (Ys σ)) • J')
  have hB : ∀ σ J', J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D →
      B σ J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D := fun σ J' hJ' =>
    FFl_smul (FFl_add (FFl_GGinv hD hGG (hP Wp Wq P.k P.r z z' π π' _ D _ 1 1 hz hz' hD J' hJ')) (FFl_smul hJ' _)) _
  have hBv : ∀ σ J', J' ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D → ∀ g hg σ', ∀ v ∈ S g hg σ',
      B σ J' g v = ((M.xC (P1 P) σ₀ (Ys σ) - M.xC (P1 P) σ (Ys σ))⁻¹ *
        (M.xC (P1 P) σ' (Ys σ) - M.xC (P1 P) σ (Ys σ))) • J' g v := by
    intro σ J' hJ' g hg σ' v hv
    have hne : ((GGl P.k P.r z z' g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGG g hg.2
    show (M.xC (P1 P) σ₀ (Ys σ) - M.xC (P1 P) σ (Ys σ))⁻¹ •
      (((GGl P.k P.r z z' g : ℝ) : ℂ)⁻¹ • tL P.k P.r z z' (Fin.last P.r) (Ys σ) 1 1 J' g v +
        (-M.xC (P1 P) σ (Ys σ)) • J' g v) = _
    rw [hS g hg J' hJ' σ' v hv, smul_smul, ← add_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
      ← sub_eq_add_neg]
  have key : ∀ l : List (M.Ty (P1 P)), ∃ K ∈ FFl P.k P.r z z' π π' (Fin.last P.r) D, ∀ g hg, ∀ σ', ∀ v ∈ S g hg σ',
      K g v = (l.map fun σ => (M.xC (P1 P) σ₀ (Ys σ) - M.xC (P1 P) σ (Ys σ))⁻¹ *
        (M.xC (P1 P) σ' (Ys σ) - M.xC (P1 P) σ (Ys σ))).prod • J g v := by
    intro l
    induction l with
    | nil => exact ⟨J, hJ, fun g hg σ' v _ => by simp⟩
    | cons σ l ih =>
      obtain ⟨K, hK, hKv⟩ := ih
      refine ⟨B σ K, hB σ K hK, fun g hg σ' v hv => ?_⟩
      rw [hBv σ K hK g hg σ' v hv, hKv g hg σ' v hv, smul_smul, List.map_cons, List.prod_cons]
  obtain ⟨K, hK, hKv⟩ := key (Finset.univ.erase σ₀).toList
  refine ⟨K, hK, fun g hg σ' v hv => ?_⟩
  rw [hKv g hg σ' v hv]
  congr 1
  by_cases h : σ' = σ₀
  · rw [if_pos h, h]
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    have hσ' : σ ≠ σ₀ := by
      rw [Finset.mem_toList] at hσ
      exact Finset.ne_of_mem_erase hσ
    exact inv_mul_cancel₀ (sub_ne_zero.2 (hYs σ hσ'))
  · rw [if_neg h]
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨σ', by rw [Finset.mem_toList]; exact Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, by rw [sub_self, mul_zero]⟩
end Formalism.FourierDecayAlt.P.Qx8
