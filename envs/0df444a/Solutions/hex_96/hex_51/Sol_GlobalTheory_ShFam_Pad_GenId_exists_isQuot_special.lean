-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.GenId.exists_isQuot_special
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:51.896486+00:00
-- url     : https://prove2.me/submissions/e9f10dcb-3e25-46dc-b4d4-e5b6df33cf5e

import Mathlib
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedImmersionBaseChange
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvd
import Definitions.hex_7d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPoint
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Theorems.hex_61.hex_08.Thm_GlobalTheory_ShFam_Pad_GenId_valF_natCast
import Theorems.hex_5f.hex_a8.Thm_GlobalTheory_ShFam_Pad_GenId_exists_extension
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_ShFam_Pad_GenId_val_ne_zero
import Theorems.hex_3e.hex_50.Thm_GlobalTheory_ShFam_Pad_GenId_cross_eq
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_24.hex_20.Thm_GlobalTheory_FieldPtGlue_valF_restrict
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_2b.hex_ac.Thm_GlobalTheory_ShFam_Pad_Pull_exists_fromSpec
import Theorems.hex_ae.hex_74.Thm_GlobalTheory_ShFam_Pad_Pull_valF_mul
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_ShFam_Pad_Pull_valF_mul_inv
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_3f.hex_28.Thm_GlobalTheory_ZH_Regular_val_ne_zero
import Theorems.hex_50.hex_7e.Thm_GlobalTheory_ZH_SecProp_cross_eq
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_ZH_TorsFrame_valF_mul
import Theorems.hex_b0.hex_e5.Thm_GlobalTheory_ZH_TorsFrame_valF_mul_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.GenId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
variable {b b' : Bool} {st st' : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Letter Dw}
variable (hty : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) {M : LineModel Z b st x} {M' : LineModel Z b' st' x}
include hty
namespace GlobalTheory.ShFam.Pad.GenId
theorem _root_.solution (hB : Bdd Z b b' st st') (i : Fin M.L.n) (j : Fin M'.L.n) {z : Z.X}
    (hz : z ∈ M.L.U i ⊓ M'.L.U j) (hpz : (p : Z.X.residueField z) = 0) :
    ∃ (m : ℕ) (V : Z.X.Opens) (t : Γ(Z.X, V)), z ∈ V ∧ V ≤ M.L.U i ⊓ M'.L.U j ∧ IsQuot M M' i j (p ^ m) t := by
  obtain ⟨m, hm⟩ := hB
  let f (a) : Γ(Z.X, (Z.U a).1 ⊓ (M.L.U i ⊓ M'.L.U j)) := Nat.cast (p ^ m) *
    (resG Z.X (inf_le_inf_left _ inf_le_right) (M'.r a j).val * resG Z.X (inf_le_inf_left _ inf_le_left) (M.r a i)⁻¹.val)
  have hf (k : Type) [Field k] (w : Sp k ⟶ Z.X) (a) (ha : ⊤ ≤ w ⁻¹ᵁ (Z.U a).1) (hw : ⊤ ≤ w ⁻¹ᵁ (M.L.U i ⊓ M'.L.U j)) :
      valF w _ (f a) * valF w _ (M.r a i).val = (p ^ m : ℕ) * valF w _ (M'.r a j).val := by
    have h' : ⊤ ≤ w ⁻¹ᵁ ((Z.U a).1 ⊓ (M.L.U i ⊓ M'.L.U j)) := fun q hq => ⟨ha hq, hw hq⟩
    have v := valF_mul_inv (x := w) (U := (Z.U a).1 ⊓ M.L.U i) (fun q hq => ⟨ha hq, (hw hq).1⟩) (M.r a i)
    rw [valF_mul h', valF_mul h', valF_restrict _ h', valF_restrict _ h', valF_natCast h']
    linear_combination ((p ^ m : ℕ) : k) * valF w _ (M'.r a j).val * v
  refine ⟨m, (exists_extension hp hW f (fun k _ w a a' ha ha' hw => ?_) (fun y a ha hy => ?_) hz hpz).imp
    fun V => Exists.imp fun t ⟨hzV, hle, ht⟩ => ⟨hzV, hle, fun k _ w a ha hw => by
      rw [ht k w a ha hw, hf k w a ha fun q hq => hle (hw hq)]⟩⟩
  · have hi : ⊤ ≤ w ⁻¹ᵁ M.L.U i := fun q hq => (hw hq).1
    refine mul_right_cancel₀ (mul_ne_zero (val_ne_zero M ha hi) (val_ne_zero M ha' hi)) ?_
    linear_combination valF w _ (M.r a' i).val * hf k w a ha hw - valF w _ (M.r a i).val * hf k w a' ha' hw +
      ((p ^ m : ℕ) : k) * cross_eq hty M M' ha ha' hi fun q hq => (hw hq).2
  · have hw : ⊤ ≤ y.gen ⁻¹ᵁ (M.L.U i ⊓ M'.L.U j) := fun q _ => hy (Set.mem_univ (spMap (intO ↥y.C.S).subtype q))
    obtain ⟨φ, hφ⟩ := exists_fromSpec (Z.U a).2 y.gen ha
    have n := M.norm y a i φ hφ fun q hq => (hy hq).1
    have n' := M'.norm y a j φ hφ fun q hq => (hy hq).2
    have r := norm_pos_iff.2 (val_ne_zero M ha fun q hq => (hw hq).1)
    have r' := norm_pos_iff.2 (val_ne_zero M' ha fun q hq => (hw hq).2)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
    have e := congrArg norm (hf _ y.gen a ha hw)
    rw [norm_mul, norm_mul, Nat.cast_pow, norm_pow, y.C.norm_p] at e
    refine le_of_mul_le_mul_right ?_ r
    rw [e, one_mul, ← Real.log_le_log_iff (by positivity) r, Real.log_mul (by positivity) r'.ne', Real.log_pow,
      Real.log_inv]
    linarith [(abs_le.1 (hm y a φ hφ)).2]
end GlobalTheory.ShFam.Pad.GenId
