-- Prove2me | solution 1 for GlobalTheory.SplitCoord.GamInv.isUnit_det_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:44.136303+00:00
-- url     : https://prove2.me/submissions/abbf569c-7c36-4fe1-9723-7ae753c8de41

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
import Theorems.hex_1e.hex_d0.Thm_GlobalTheory_SplitCoord_GamInv_gamS_mul_neg_gamS_neg
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord
attribute [local instance] uniqueFirstBlockThree uniqueLastBlockThree
namespace GlobalTheory.SplitCoord.GamInv
theorem _root_.solution (R : Type) [Field R] (m n : ℕ) (e : Ix m ≃ Fin n) (K : GL (Fin m) R) :
    IsUnit (gam e (K : Matrix (Fin m) (Fin m) R)).det := by
  have hK : (K : Matrix (Fin m) (Fin m) R) * ((K⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.reindex e e (-gamS (-((K⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)))) ?_
  rw [gam, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    gamS_mul_neg_gamS_neg _ _ hK, Matrix.submatrix_one_equiv]
end GlobalTheory.SplitCoord.GamInv
