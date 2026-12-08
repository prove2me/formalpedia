-- Prove2me | solution 1 for GlobalTheory.ConeProper.bound_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:02:41.732567+00:00
-- url     : https://prove2.me/submissions/4317cfa9-a2e0-453f-ad25-bac1a274c33e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_5b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseATwo
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOpenCompactAtInfinity
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecond
import Theorems.hex_64.hex_84.Thm_GlobalTheory_ConeProper_norm_mulVec_le
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_12.hex_f0.Thm_GlobalTheory_SmoothGlob_norm_mulVec_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeProper
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ConeCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁}
variable {B : Base F E} {r' s' i₀ i₁ : ℕ} {H' : Plane E d d₁}
namespace GlobalTheory.ConeProper
theorem _root_.solution (φ : AE F E →+* ℂ) (k : UA σ X.J) (l : (AE F E)ˣ) (x : Fin n → AE F E) (i₀ : Fin n)
    {N T δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ) (hk : ∀ i j, ‖φ (mat k i j)‖ ≤ N) (hk' : ∀ i j, ‖φ (mat k⁻¹ i j)‖ ≤ N)
    (hx : ∀ j, ‖φ (x j)‖ ≤ T) (hx₀ : δ ≤ ‖φ (x i₀)‖)
    (hz : ∀ j, ‖φ ((mat k⁻¹ *ᵥ ((l : AE F E) • x) - x) j)‖ ≤ δ / 2) :
    ‖φ l.1‖ ≤ n * (N * (T + δ / 2)) / (δ / 2) ∧ ‖φ (l⁻¹).1‖ ≤ n * (N * (T + δ / 2)) / (δ / 2) := by
  set z := mat k⁻¹ *ᵥ ((l : AE F E) • x) with hzdef
  have hd : ∀ j, φ (z j) = φ (x j) + φ ((z - x) j) := fun j => by rw [Pi.sub_apply, map_sub]; ring
  have hz1 : ∀ j, ‖φ (z j)‖ ≤ T + δ / 2 := fun j => by
    rw [hd]
    exact (norm_add_le _ _).trans (add_le_add (hx j) (hz j))
  have hz2 : δ / 2 ≤ ‖φ (z i₀)‖ := by
    have h1 : ‖φ (x i₀)‖ ≤ ‖φ (z i₀)‖ + ‖φ ((z - x) i₀)‖ := by
      have : φ (x i₀) = φ (z i₀) - φ ((z - x) i₀) := by rw [hd]; ring
      rw [this]
      exact norm_sub_le _ _
    linarith [hz i₀]
  have hδ2 : 0 < δ / 2 := by linarith
  constructor
  · have e : mat k *ᵥ z = (l : AE F E) • x := by
      rw [hzdef, Matrix.mulVec_mulVec, GlobalTheory.StabHaar.mat_mul_inv, Matrix.one_mulVec]
    have h1 := norm_mulVec_le φ (mat k) z hN hk hz1 i₀
    rw [e, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul] at h1
    rw [le_div_iff₀ hδ2]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans h1
  · have e : mat k⁻¹ *ᵥ x = (l⁻¹).1 • z := by
      rw [hzdef, Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul]
    have h1 := norm_mulVec_le φ (mat k⁻¹) x hN hk' (T := T + δ / 2) (fun j => (hx j).trans (by linarith)) i₀
    rw [e, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul] at h1
    rw [le_div_iff₀ hδ2]
    exact (mul_le_mul_of_nonneg_left hz2 (norm_nonneg _)).trans h1
end GlobalTheory.ConeProper
