-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZDerivJac.embM_eq_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:28:42.071516+00:00
-- url     : https://prove2.me/submissions/717378e1-c0d8-4830-9285-f44cf4fc5e87

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_24.hex_02.Thm_GlobalTheory_CompanionTheory_BZDerivJac_embM_levi_apply
import Theorems.hex_df.hex_78.Thm_GlobalTheory_CompanionTheory_BZDerivJac_std_val0
import Theorems.hex_c7.hex_28.Thm_GlobalTheory_CompanionTheory_BZDerivJac_std_val1
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZDerivJac
theorem _root_.solution (n j : ℕ) (g : GL (Fin n) k) :
    ((embM k n j (levi k n g) : Mir k (n + j)) : GL (Fin (n + j + 1)) k) =
      leviEmb k (stdBlocks (dd n (j + 1)) (dd_sum n j))
        (Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g) := by
  set e := stdBlocks (dd n (j + 1)) (dd_sum n j) with he
  apply Units.ext
  ext a b
  rw [embM_levi_apply]
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨y, l⟩, rfl⟩ := e.surjective b
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  · have hi : (e ⟨0, i⟩ : ℕ) = i := std_val0 n (j + 1) _ (dd_sum n j) i
    have hin : (i : ℕ) < n := i.2
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · have hl : (e ⟨0, l⟩ : ℕ) = l := std_val0 n (j + 1) _ (dd_sum n j) l
      have hln : (l : ℕ) < n := l.2
      have hs : Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g 0 = g :=
        Pi.mulSingle_eq_same _ _
      rw [leviEmb_apply_same, dif_pos (by omega)]
      refine Eq.trans ?_ (congrArg (fun X : GL (Fin n) k => (X : Matrix (Fin n) (Fin n) k) i l) hs).symm
      exact congrArg₂ (fun a b => (g : Matrix (Fin n) (Fin n) k) a b) (Fin.ext hi) (Fin.ext hl)
    · have hl : (e ⟨1, l⟩ : ℕ) = n + l := std_val1 n (j + 1) _ (dd_sum n j) l
      rw [leviEmb_apply_ne k e _ (by decide), dif_neg (by omega), if_neg (by omega)]
  · have hi : (e ⟨1, i⟩ : ℕ) = n + i := std_val1 n (j + 1) _ (dd_sum n j) i
    obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
    · have hl : (e ⟨0, l⟩ : ℕ) = l := std_val0 n (j + 1) _ (dd_sum n j) l
      have hln : (l : ℕ) < n := l.2
      rw [leviEmb_apply_ne k e _ (by decide), dif_neg (by omega), if_neg (by omega)]
    · have hl : (e ⟨1, l⟩ : ℕ) = n + l := std_val1 n (j + 1) _ (dd_sum n j) l
      have hs : Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g 1 = 1 :=
        Pi.mulSingle_eq_of_ne (by decide) _
      rw [leviEmb_apply_same, dif_neg (by omega)]
      refine Eq.trans ?_ (congrArg (fun X : GL (Fin (dd n (j + 1) 1)) k =>
        (X : Matrix (Fin (dd n (j + 1) 1)) (Fin (dd n (j + 1) 1)) k) i l) hs).symm
      show _ = (1 : Matrix (Fin (dd n (j + 1) 1)) (Fin (dd n (j + 1) 1)) k) i l
      rw [Matrix.one_apply]
      by_cases h : i = l
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · have h' : (i : ℕ) ≠ l := fun e' => h (Fin.ext e')
        rw [if_neg h, if_neg (by omega)]
end GlobalTheory.CompanionTheory.BZDerivJac
