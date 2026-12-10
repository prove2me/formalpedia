-- Prove2me | solution 1 for Formalism.L2.Col.thetaOpen_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:52.066671+00:00
-- url     : https://prove2.me/submissions/112d59b4-b06b-411a-b3c4-68cb0abd00d5

import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Theorems.hex_4e.hex_ec.Thm_Formalism_L2_Col_tfRoot_of_princ
import Theorems.hex_be.hex_a0.Thm_Formalism_L2_Col_tfPiChar
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} {Q : Finset (HeightOneSpectrum (𝓞 E))} (Θ : LevQFam E K n Q)
namespace Formalism.L2.Col
theorem _root_.solution (h : ThetaOpen Θ) (c : ↥Θ.grp) : ∃ m : ℕ, 0 < m ∧ ((Θ.chr c : Kˣ) : K) ^ m = 1 := by
  classical
  have hP : ∀ P : Q, ∃ m : ℕ, 0 < m ∧ (Θ P).lam ⟨c.1 P, c.2 P (Set.mem_univ P)⟩ ^ m = 1 := by
    intro P
    obtain ⟨N, hN, hg⟩ := h P
    exact tfRoot_of_princ P.1 N hN (Θ P).H (Θ P).lam hg _
  choose m hm0 hm using hP
  have key : (Θ.chr c) ^ (∏ P, m P) = 1 := by
    have hc : Θ.chr c = ∏ P, (Θ P).lam ⟨c.1 P, c.2 P (Set.mem_univ P)⟩ :=
      tfPiChar (fun P => (Θ P).H) (fun P => (Θ P).lam) c
    rw [hc, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun P _ => ?_
    obtain ⟨d, hd⟩ : m P ∣ ∏ Q, m Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ P)
    rw [hd, pow_mul, hm P, one_pow]
  refine ⟨∏ P, m P, Finset.prod_pos fun P _ => hm0 P, ?_⟩
  rw [← Units.val_pow_eq_pow_val, key, Units.val_one]
end Formalism.L2.Col
