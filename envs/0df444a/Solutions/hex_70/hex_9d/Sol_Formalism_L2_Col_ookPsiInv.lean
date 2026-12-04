-- Prove2me | solution 1 for Formalism.L2.Col.ookPsiInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:12.293989+00:00
-- url     : https://prove2.me/submissions/599ab1d9-c4dd-4e4e-9340-3d1b2326fb99

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_8f.hex_97.Def_Formalism_LocalToGlobal_Columns_ChainOneOk
import Theorems.hex_96.hex_9e.Thm_Formalism_L2_Col_ookOmPhi_eq
import Theorems.hex_2d.hex_77.Thm_Formalism_L2_Col_ookLast
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_61.hex_43.Thm_Formalism_L2_Col_ciIntAt_zero
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_6c.hex_f7.Thm_Formalism_L2_Col_ookEntB_joinX
import Theorems.hex_72.hex_94.Thm_Formalism_L2_Col_ookFIdx_lt
import Theorems.hex_a7.hex_80.Thm_Formalism_L2_Col_ookPhiGS_congr
import Theorems.hex_d1.hex_d0.Thm_Formalism_L2_Col_symEntB_join_col
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (c : LocCst X (rowSG Pr sel mu)) (hs : c.sharp = true) {m2 : ℕ} (hm : R.m = m2 + 2)
    (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) (x₀ : HomE X.E (R.N m2) (R.N (m2 + 1))) (y' z : Sp X.E (R.N (m2 + 1)))
    (hz : ∀ i, IntAt P.1 (z i)) : PsiAt Ch sel mu c m2 P 1 x₀ (y' + z) = PsiAt Ch sel mu c m2 P 1 x₀ y' := by
  obtain ⟨hc', hc, hk, hkr, ha, han⟩ := ookLast (R := R) hm
  unfold PsiAt
  rw [ookOmPhi_eq Ch sel mu c hs m2 P hP, ookOmPhi_eq Ch sel mu c hs m2 P hP]
  congr 1
  refine ookPhiGS_congr (ciQ_mem P.1) (ciQ_ne_zero (ciQ_notMem_sq hX hPr hP)) _ _ _ _ hkr han fun p p' hp hp' => ?_
  have hp0 : p < R.N (m2 + 1) := by omega
  by_cases hpk : p' = R.k
  · rw [hpk, symEntB_join_col _ hc' hc x₀ (y' + z) hp0, symEntB_join_col _ hc' hc x₀ y' hp0]
    exact ⟨z ⟨p, hp0⟩, hz _, by rw [Pi.add_apply, mul_add]⟩
  · obtain ⟨hsl, hfp⟩ := ookFIdx_lt hc' hk (by omega) hpk
    rw [← hfp, ookEntB_joinX _ hc' hc hk x₀ (y' + z) hp0 hsl, ookEntB_joinX _ hc' hc hk x₀ y' hp0 hsl]
    exact ⟨0, ciIntAt_zero, by rw [mul_zero, add_zero]⟩
end Formalism.L2.Col
