-- Prove2me | solution 1 for GlobalTheory.PBFc.evT_dv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T23:08:26.431444+00:00
-- url     : https://prove2.me/submissions/33c4648c-82be-4a8a-8cd4-2fd222835739

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_1f.hex_f9.Thm_GlobalTheory_PBFc_biChains_dv
import Theorems.hex_cd.hex_c7.Thm_GlobalTheory_PBFc_evD_eq
import Theorems.hex_2f.hex_34.Thm_P2M_GlobalTheory_PBFc__Total_v_congr_8e0d4dd731c8
import Theorems.hex_a6.hex_9a.Thm_GlobalTheory_EtC_CupSpec_freeGen_map
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
namespace GlobalTheory.PBFc
theorem _root_.solution {X : SimplicialObject Spc} {K : Cx R} {k : ℤ} (γ : Cochain (totChains R X) K k) (a b : ℕ) (p t : ℤ)
    (hp : -((a + b : ℕ) : ℤ) + 1 = p) (hv : p + k = t) (U : Scheme.{0}) (y : BSx X a b U) :
    Sec.map ((biChainsXIso R X a b).inv ≫ (biChains R X).d₂ (ComplexShape.up ℤ) (-(a : ℤ)) (-(b : ℤ)) p ≫ γ.v p t hv)
      (freeGen R _ U y) = (a : ℤ).negOnePow • vB γ t a b U y := by
  cases b with
  | zero =>
    rw [HomologicalComplex₂.d₂_eq _ _ _ (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ)) 1 from by simp) p
      (by simp only [ComplexShape.π_def]; omega),
      (biChains_isZero X (-(a : ℤ)) 1 (Or.inr one_pos)).eq_of_tgt (HomologicalComplex.d _ _ _) 0]
    simp only [zero_comp, smul_zero, comp_zero]
    exact (map_zero (mapHom _ _ (freeGen R _ U y))).trans (smul_zero _).symm
  | succ b =>
    show _ = (a : ℤ).negOnePow • ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • evD γ t a b U (y.vface j)
    rw [HomologicalComplex₂.d₂_eq _ _ _ (show (ComplexShape.up ℤ).Rel (-((b + 1 : ℕ) : ℤ)) (-(b : ℤ)) from by simp <;> omega)
      p (by simp only [ComplexShape.π_def]; omega),
      show (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (-(a : ℤ), -((b + 1 : ℕ) : ℤ)) = (a : ℤ).negOnePow
        by simp,
      Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    refine (map_zsmul (mapHom _ (K.X t) (freeGen R _ U y)) _ _).trans ?_
    rw [Units.smul_def]
    congr 1
    rw [Category.assoc, ← Category.assoc _ (HomologicalComplex.d _ _ _), biChains_dv, Category.assoc, Preadditive.sum_comp]
    refine (map_sum (mapHom _ (K.X t) (freeGen R _ U y)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Preadditive.zsmul_comp, map_zsmul]
    congr 1
    change Sec.map (_ ≫ _ ≫ γ.v p t hv) (Sec.map ((free R).map _) (freeGen R _ U y)) = _
    rw [freeGen_map, evD_eq γ t a b (by omega)]
    unfold evT
    rw [ιTotal_v_congr γ _ _ p (-((a + b : ℕ) : ℤ)) t (by omega) _ (by simp only [ComplexShape.π_def]; omega) hv]
    rfl
end GlobalTheory.PBFc
