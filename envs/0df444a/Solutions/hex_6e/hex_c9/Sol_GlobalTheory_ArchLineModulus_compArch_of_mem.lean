-- Prove2me | solution 1 for GlobalTheory.ArchLineModulus.compArch_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:57:44.586997+00:00
-- url     : https://prove2.me/submissions/cb947db1-1053-4c25-9b2e-482d807b3933

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_d3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseB
import Definitions.hex_57.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlane
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerModulusHaar
import Theorems.hex_2c.hex_89.Thm_GlobalTheory_ArchUniq_evI_eq_evIHom
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_ThK_evI_realAd_one
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
noncomputable section
open GlobalTheory GlobalTheory.ArchLineModulus
open GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.ArchLineModulus
theorem _root_.solution {X : Spc F E n} {g : UA σ X.J} (hg : g ∈ UAt σ X (evI F)) : compArch σ X.J g = g := by
  refine Subtype.ext (Units.ext ?_)
  have h : (1 - eInf F) • (mat g - 1) = 0 :=
    hg _ (by rw [eInf, GlobalTheory.ArchUniq.evI_eq_evIHom, map_sub, map_one, ← GlobalTheory.ArchUniq.evI_eq_evIHom, evI_realAd_one, sub_self])
  change eInf F • mat g + (1 - eInf F) • 1 = mat g
  rw [smul_sub, sub_eq_zero] at h
  rw [← h, ← add_smul, add_sub_cancel, one_smul]
end GlobalTheory.ArchLineModulus
