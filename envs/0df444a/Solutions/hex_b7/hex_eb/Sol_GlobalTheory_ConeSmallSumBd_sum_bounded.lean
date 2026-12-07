-- Prove2me | solution 1 for GlobalTheory.ConeSmallSumBd.sum_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:05.448866+00:00
-- url     : https://prove2.me/submissions/26a454f4-7c9b-4c8d-a604-de1cc63c7f13

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_98.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesLocallyUniform
import Theorems.hex_64.hex_80.Thm_GlobalTheory_ConeSmallSumBd_tsum_norm_le
import Theorems.hex_1d.hex_aa.Thm_GlobalTheory_ConeSmallSumBd_isCompact_ht_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallSumBd
open GlobalTheory.ConeSmallSer GlobalTheory.ConeSmallCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeSmallSumBd
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d d₁ : ℕ)
    (W : Spc F E d) (H' : Plane E d d₁) (R : ℝ≥0), (∀ u ∈ unip σ W H', ∃ γ ∈ ratU σ W.J ⊓ unip σ W H', ht (γ * u) ≤ R) →
    ∀ T : Set (UA σ W.J), GlobalTheory.ConeSmallCT.IsReps T H'.x → ∀ f : UA σ W.J → ℂ,
    (∀ p ∈ ratU σ W.J, GlobalTheory.ConeSmallSer.StabLn H'.x p → ∀ h, f (p * h) = f h) → GlobalTheory.ConeSmallCT.LocUnifSum f T →
    ∀ h, ∃ C : ℝ, ∀ u ∈ unip σ W H', Summable (fun t : T => ‖f (t.1 * (u * h))‖) ∧ ∑' t : T, ‖f (t.1 * (u * h))‖ ≤ C := by
  intro F E _ _ _ _ _ σ d d₁ W H' R hR T hT f hinv hL h
  obtain ⟨b, hb, hbd⟩ := hL _ (isCompact_ht_le (σ := σ) (J := W.J) (R * ht h))
  refine ⟨∑' t, b t, fun u hu => ?_⟩
  obtain ⟨γ, hγ, hγR⟩ := hR u hu
  refine tsum_norm_le hT hinv hb hγ.1 fun t => hbd t _ ?_
  rw [← mul_assoc]
  exact (heightGL_mul_le F (γ * u).1 h.1).trans (mul_le_mul_left hγR _)
end GlobalTheory.ConeSmallSumBd
