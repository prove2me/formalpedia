-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.mem_levi_of_isComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:44.216013+00:00
-- url     : https://prove2.me/submissions/6d55dac6-1ccd-49fd-88f8-60c7e5de6baf

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_ind_le
import Theorems.hex_a7.hex_bb.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_sub_mul
import Theorems.hex_9f.hex_af.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_mul_inv
import Theorems.hex_f1.hex_78.Thm_GlobalTheory_CompanionTheory_LeviGen_adFrame
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f6.hex_d7.Thm_GlobalTheory_CompanionTheory_LeviGen_exists_unit_of_comm
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
  (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include h hJ hW
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution {T : Finset (Fin r)} {m : GAd σ J}
    (hm : ∀ j ∈ T, IsComm (sigR (AF F) σ) (adMat F J) (adMat F X) (adMat F Y) (matHom _ σ J m).1 (ind {i | i ≤ j}))
    (hm' : ∀ j ∈ T, IsComm (sigR (AF F) σ) (adMat F J) (adMat F X) (adMat F Y) (matHom _ σ J m⁻¹).1 (ind {i | i ≤ j})) :
    m ∈ levi σ J X Y T := by
  obtain ⟨fxx, fyy, fxy, fyx, fJ⟩ := adFrame h hJ hW
  refine Subgroup.mem_iInf.2 fun j => Subgroup.mem_iInf.2 fun hj => Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · have inj := Fin.castLE_injective j.2
    have h1 : cT (sigR (AF F) σ) ((adMat F Y).submatrix id (Fin.castLE j.2)) * adMat F J *
        (adMat F X).submatrix id (Fin.castLE j.2) = 1 := by rw [cT_sub_mul, fyx, Matrix.submatrix_one _ inj]
    have c1 := (hm j hj).1
    have c2 := (hm' j hj).1
    rw [prX_ind_le] at c1 c2
    obtain ⟨B, eB⟩ := exists_unit_of_comm h1 (mat_mul_inv m) c1 c2
    exact ⟨B, Subgroup.mem_top _, eB⟩
  · have inj := Fin.castLE_injective j.2
    have h2 : cT (sigR (AF F) σ) ((adMat F X).submatrix id (Fin.castLE j.2)) * adMat F J *
        (adMat F Y).submatrix id (Fin.castLE j.2) = 1 := by rw [cT_sub_mul, fxy, Matrix.submatrix_one _ inj]
    have c1 : _ * prX _ _ (adMat F Y) (adMat F X) _ = prX _ _ (adMat F Y) (adMat F X) _ * _ := (hm j hj).2
    have c2 : _ * prX _ _ (adMat F Y) (adMat F X) _ = prX _ _ (adMat F Y) (adMat F X) _ * _ := (hm' j hj).2
    rw [prX_ind_le] at c1 c2
    obtain ⟨B, eB⟩ := exists_unit_of_comm h2 (mat_mul_inv m) c1 c2
    exact ⟨B, Subgroup.mem_top _, eB⟩
end GlobalTheory.CompanionTheory.LeviGen
