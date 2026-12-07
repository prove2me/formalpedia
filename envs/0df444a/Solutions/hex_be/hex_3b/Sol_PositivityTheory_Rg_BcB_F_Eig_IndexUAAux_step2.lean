-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.step2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:28.880861+00:00
-- url     : https://prove2.me/submissions/a625104f-44b5-4cdc-8707-e3f0b9138243

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_fb.hex_cf.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_mem_IwU_iff
import Theorems.hex_1c.hex_0b.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_comap_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_be.hex_95.Thm_GlobalTheory_BorelUMod_isWeight_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) {l : Fin (n / 2) → ℤ} (hl : Cone l)
    (t : GU σ n)
    (ht : ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (fun i => ϖ ^ wexp n l i)) :
    ((PositivityTheory.SphericalProduct.IwU σ n).map (MulAut.conj t).toMonoidHom).relIndex (PositivityTheory.SphericalProduct.IwU σ n ⊓ (borelU σ n).U) =
      (unipLat hU.2.1 (isWeight_wexp l)).relIndex (unipLat hU.2.1 (n := n) isWeight_zero) := by
  have hIw : (PositivityTheory.SphericalProduct.IwU σ n ⊓ (borelU σ n).U).subgroupOf (borelU σ n).U =
      unipLat hU.2.1 (n := n) isWeight_zero := by
    ext u
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    have hv : IsUnipU (u : GU σ n) := (GlobalTheory.LGrp.mem_borelU_U σ n _).1 u.2
    rw [mem_IwU_iff hU.2.1 _ hv]
    exact ⟨fun h => h.1, fun h => ⟨h, u.2⟩⟩
  rw [← Subgroup.relIndex_subgroupOf
      (inf_le_right : PositivityTheory.SphericalProduct.IwU σ n ⊓ (borelU σ n).U ≤ (borelU σ n).U), hIw,
    ← Subgroup.inf_relIndex_right, ← Subgroup.comap_subtype, comap_eq hU hl t ht]
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
