-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.colFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:39.313694+00:00
-- url     : https://prove2.me/submissions/6c735032-eae3-4fa7-b616-3310b1494714

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
import Theorems.hex_ae.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_col_sym_eq
import Theorems.hex_23.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_col_powSubst_int
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul
import Theorems.hex_a2.hex_ee.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_colOK
import Theorems.hex_56.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dom
import Theorems.hex_25.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_posc
import Theorems.hex_e3.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inA_rename
import Theorems.hex_61.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inWjRg_rename
import Theorems.hex_e8.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_inWj_rename
import Theorems.hex_8c.hex_20.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_isGLW_submatrix_cast
import Theorems.hex_a2.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lamS_injective
import Theorems.hex_a6.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_liftSubst_rename
import Theorems.hex_d3.hex_47.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_one_submatrix_cast
import Theorems.hex_b7.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_lt
import Theorems.hex_08.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_posS_mono
import Theorems.hex_ae.hex_8f.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_pos_congr
import Theorems.hex_97.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_position_le_segment_end
import Theorems.hex_b2.hex_df.Thm_Formalism_MainNotions_LemmaBAlt_SgVanish_of
import Theorems.hex_4d.hex_a1.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_components_integral
import Theorems.hex_d3.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_frobCong
import Theorems.hex_2e.hex_ff.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_congruence
import Theorems.hex_ee.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_order
import Theorems.hex_83.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_plTanCol_eq_SgW
import Theorems.hex_f1.hex_73.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_isGLW_one__d4eeafc193fa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} (j : Fin (numSeg X.TT))
  (ka : Fin (2 * segS X.TT j + 1 + 1) → Fin X.m → ℤ) (I'' : ℤ → Finset (Fin X.m))
variable {vecc : Fin (2 * segS X.TT j + 1) → Bool} {B : Fin (2 * segS X.TT j + 1) → ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (hn : 1 ≤ X.n') (h2 : 2 ≤ numSeg X.TT)
    (h : PH vecc B ka (nuS C0 CE1 CE2 mu X β j)) (hvec : ∀ a, (lamS X j a.succ).2 = vecc a) (c : ℤ) :
    IsFac S.w (fCS C0 CE1 CE2 mu X β j ka O I'' c) (oCS C0 CE1 CE2 mu X β j ka c)
      (monomial (plS C0 CE1 CE2 mu X β j c) 1 *
        ioD O C0 CE1 CE2 mu X β j (rename (chainEmb _ X.m _) (Kcol (KK O) ka c (2 * segS X.TT j + 1) (I'' c)))) := by
  have hOK : ColOK (LLseg X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c := h.colOK (LLseg X j) rfl hvec c
  have hposc := h.posc (LLseg X j) hvec (fun i i' hlt hv => posS_lt X j i i' hlt hv) c
  have hg1 : IsGLW (1 : Matrix (Fin (1 + X.m)) (Fin (1 + X.m)) (WF X.p X.n')) := isGLW_one' _
  rw [← col_sym_eq j ka I'' h c]
  refine ⟨?_, fun g hg => ?_, ?_, ?_⟩
  · exact inA_rename _ _ (column_kernel_components_integral X.p X.n' (LLseg X j) 1 hg1 (zS X j) _ c _)
  · exact (inWjRg_rename S.w 1 (LLseg X j) (hhLetters X.TT) (lamS X j) (lamS_injective X j h2) (fun _ => rfl)
      (pos_congr X j) (Nat.add_comm 1 X.m) g _ _).2
      (lifted_column_order X.p X.n' (frobCong X.p X.n' hn) S hS (LLseg X j) 1 _ hg1 (isGLW_submatrix_cast _ g hg) (zS X j) _ c hOK
        (posS_mono X j) (position_le_segment_end X j) hposc _)
  · have hc := lifted_column_congruence X.p X.n' S (LLseg X j) 1 hg1 (zS X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c (posS_mono X j)
      (position_le_segment_end X j) hposc (SgVanish_of (LLseg X j) _ c hOK) (fun J => plTanCol_eq_SgW O (LLseg X j) _ c hOK h.dom J)
      (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c))
    have hr := inWj_rename (phiS X j) S.w _ _ hc
    have e1 : lift1 X O S.w (fCS C0 CE1 CE2 mu X β j ka O I'' c) =
        rename (phiS X j) (liftSubst X.p X.n' O S.w 1 (LLseg X j) 1
          (KKc X.p X.n' (O := O) (LLseg X j) 1 (zS X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c
            (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c)))) := by
      have := liftSubst_rename S.w 1 (LLseg X j) (hhLetters X.TT) (lamS X j) (fun _ => rfl) (pos_congr X j)
        (Nat.add_comm 1 X.m) (1 : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (KKc X.p X.n' (O := O) (LLseg X j) 1 (zS X j) (muP (nuS C0 CE1 CE2 mu X β j) ka) c
            (Jc (nuS C0 CE1 CE2 mu X β j) (2 * segS X.TT j + 1) c (I'' c)))
      rw [one_submatrix_cast] at this
      exact this
    rw [e1, ← C_mul_eq_smul, map_pow]
    rw [map_sub, map_mul, rename_C] at hr
    exact hr
  · exact inA_rename _ _ (col_powSubst_int _ _ _)
end Formalism.MainNotions.ColumnSystems.Pf
