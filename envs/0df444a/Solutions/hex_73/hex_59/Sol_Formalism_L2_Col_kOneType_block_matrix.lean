-- Prove2me | solution 1 for Formalism.L2.Col.kOneType_block_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:21.536459+00:00
-- url     : https://prove2.me/submissions/61f1097e-e6e4-43b7-8a6a-ae1961978863

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Theorems.hex_79.hex_a9.Thm_Formalism_L2_Col_blk_det
import Theorems.hex_c0.hex_64.Thm_Formalism_L2_Col_blk_inv
import Theorems.hex_6f.hex_3f.Thm_Formalism_L2_Col_blk_D
import Theorems.hex_2f.hex_14.Thm_Formalism_L2_Col_tlq_red_blk
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d2.hex_df.Thm_Formalism_L2_Ker_redMQ_inv_mul
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {N n cc : ℕ} (hN : N = n + 1) (hcc : 1 ≤ cc)
    (g : Sp E N ≃ₗ[E] Sp E N) (hg : IsKOneType P q cc g) (hg' : IsKOneType P q cc g.symm) :
    let A : Matrix (Fin (N - 1 + 0)) (Fin (N - 1 + 0)) (𝓞 E ⧸ P.asIdeal) :=
      Matrix.of fun i j => redP P (g (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    let Ai : Matrix (Fin (N - 1 + 0)) (Fin (N - 1 + 0)) (𝓞 E ⧸ P.asIdeal) :=
      Matrix.of fun i j => redP P (g.symm (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)
    (Ai * A = 1 ∧ A * Ai = 1) ∧ ((redMQ P g.toLinearMap).det = A.det ∧ (redMQ P g.symm.toLinearMap).det = Ai.det) ∧
      ∀ (r d : ℕ) (hnd : N - 1 + 0 = r + d),
        ((redMQ P g.toLinearMap).submatrix (brI (show N = r + (d + 1) by omega)) (brI (show N = r + (d + 1) by omega))).det =
          (A.submatrix (brI hnd) (brI hnd)).det := by
  subst hN
  intro A Ai
  have hB := tlq_red_blk hq hq0 hcc hg
  have hB' := tlq_red_blk hq hq0 hcc hg'
  have hAe : A = (redMQ P g.toLinearMap).submatrix Fin.castSucc Fin.castSucc := by
    ext i j; rfl
  have hAie : Ai = (redMQ P g.symm.toLinearMap).submatrix Fin.castSucc Fin.castSucc := by
    ext i j; rfl
  have h1 : redMQ P g.toLinearMap * redMQ P g.symm.toLinearMap = 1 := redMQ_inv_mul hg.1
  have h2 : redMQ P g.symm.toLinearMap * redMQ P g.toLinearMap = 1 := redMQ_inv_mul hg'.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun r d hnd => ?_⟩
  · rw [hAe, hAie]; exact blk_inv _ _ hB' h2
  · rw [hAe, hAie]; exact blk_inv _ _ hB h1
  · rw [hAe]; exact blk_det _ hB
  · rw [hAie]; exact blk_det _ hB'
  · have hn : n = r + d := by omega
    rw [hAe]; exact blk_D hn _ hB
end Formalism.L2.Col
