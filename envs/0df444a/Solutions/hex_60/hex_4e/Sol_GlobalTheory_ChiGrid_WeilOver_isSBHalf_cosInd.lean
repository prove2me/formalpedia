-- Prove2me | solution 1 for GlobalTheory.ChiGrid.WeilOver.isSBHalf_cosInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:46.400488+00:00
-- url     : https://prove2.me/submissions/7422ea84-1c8e-42e8-8366-0d837759162a

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDualStatement
import Definitions.hex_cf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGridStatement
import Definitions.hex_32.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilOver
import Theorems.hex_d0.hex_50.Thm_GlobalTheory_ChiGrid_WeilOver_finTens_nsmul
import Theorems.hex_ca.hex_54.Thm_GlobalTheory_ChiGrid_WeilOver_exists_hom_le
import Theorems.hex_84.hex_17.Thm_GlobalTheory_ChiGrid_WeilOver_exists_le_hom
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_cf.hex_b5.Thm_GlobalTheory_PlaceDatum_mul_pair_one
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.WeilOver
open GlobalTheory.LatVac GlobalTheory.PlaceDatum GlobalTheory.PlaceModel Formalism.IndefR.Mult
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.ChiGrid.WeilOver
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) {e : AE D}
    (he : e * e = e) (hinf : infPart D e = 0) {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥) (κ : Cos ΛS ΛT 𝔪) :
    IsSBHalf e (latO S T ΛS ΛT fun _ => True) (cosInd e κ) := by
  obtain ⟨a, ha, h1⟩ := exists_hom_le hS hT
  obtain ⟨b, hb, h2⟩ := exists_le_hom hS hT
  have hN : 0 < Ideal.absNorm 𝔪 := Nat.pos_of_ne_zero fun h => h𝔪 (Ideal.absNorm_eq_zero_iff.1 h)
  have k1 : ∀ u ∈ latO S T ΛS ΛT fun _ => True, (b * Ideal.absNorm 𝔪) • u ∈ hatMx (𝔪 • homLat ΛS ΛT) := fun u hu => by
    refine latO_induction (p := fun u => (b * Ideal.absNorm 𝔪) • u ∈ hatMx (𝔪 • homLat ΛS ΛT)) ?_ ?_ ?_ ?_ hu
    · intro α hα X hX
      rw [← finTens_nsmul]
      refine AddSubgroup.subset_closure ⟨α, hα, _, ?_, rfl⟩
      rw [mul_nsmul, ← Nat.cast_smul_eq_nsmul (𝓞 D.host.E)]
      exact Submodule.smul_mem_smul (Ideal.absNorm_mem _) (h2 X hX)
    · rw [nsmul_zero]; exact zero_mem _
    · intro x y hx hy; rw [nsmul_add]; exact add_mem hx hy
    · intro x hx; rw [neg_nsmul]; exact neg_mem hx
  have k2 : ∀ u ∈ hatMx (𝔪 • homLat ΛS ΛT), a • u ∈ latO S T ΛS ΛT fun _ => True := fun u hu => by
    induction hu using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, hα, x, hx, rfl⟩ := hw
      exact finTens_nsmul α a x ▸ finTens_mem_latO hα (h1 x (Submodule.smul_le_right hx))
    | zero => rw [nsmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [nsmul_add]; exact add_mem hx hy
    | neg x _ hx => rw [neg_nsmul]; exact neg_mem hx
  have hsupp : ∀ t, cosInd e κ t ≠ 0 → t ∈ cosSet e κ := fun t ht => Set.mem_of_indicator_ne_zero ht
  refine ⟨fun t ht => (hsupp t ht).1, a * (b * Ideal.absNorm 𝔪), by positivity, fun u hu hh t => ?_, fun t ht => ?_⟩
  · have hk : (a * (b * Ideal.absNorm 𝔪)) • u ∈ hatMx (𝔪 • homLat ΛS ΛT) := by
      rw [mul_nsmul']; exact nsmul_mem (k1 u hu) _
    have hi : t + (a * (b * Ideal.absNorm 𝔪)) • u ∈ cosSet e κ ↔ t ∈ cosSet e κ := by
      refine and_congr ?_ (exists_congr fun x => and_congr_right fun _ => ?_)
      · rw [isHalf_iff S T, isHalf_iff S T]
        exact AddSubgroup.add_mem_cancel_right _ (nsmul_mem ((isHalf_iff S T).1 hh) _)
      · rw [add_sub_right_comm]
        exact AddSubgroup.add_mem_cancel_right _ hk
    by_cases ht : t ∈ cosSet e κ
    · exact (Set.indicator_of_mem (hi.2 ht) _).trans (Set.indicator_of_mem ht (1 : WO S T → ℂ)).symm
    · exact (Set.indicator_of_notMem (fun h => ht (hi.1 h)) _).trans (Set.indicator_of_notMem ht _).symm
  · obtain ⟨-, x, -, hx⟩ := hsupp t ht
    rw [mul_nsmul]
    refine nsmul_mem ?_ _
    have e1 : e • (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E).map (incA D) = e • finTens 1 x.1 := by
      ext i j
      change e * incA D (x.1 i j) = e * (pairA D.host.F 0 1 ⊗ₜ[D.host.F] x.1 i j)
      conv_lhs => rw [← mul_pair_one hinf, mul_assoc]
      congr 1
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
    have e2 := GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ e
      (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, he])) _
      (finTens_mem_latO (GlobalTheory.LatVac.one_mem_intAf _) (h1 x.1 x.2))
    have e3 := add_mem (k2 _ hx) e2
    rwa [finTens_nsmul, e1, smul_comm e a, ← nsmul_add, sub_add_cancel] at e3
end GlobalTheory.ChiGrid.WeilOver
