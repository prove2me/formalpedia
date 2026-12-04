-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.chrG_extTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:12.933887+00:00
-- url     : https://prove2.me/submissions/8cffe567-000e-4c94-a100-3e44a5620063

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Theorems.hex_00.hex_ff.Thm_GlobalTheory_Mem_Col2_lev_lam_congr
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (g : FrmG (rowTyG Ch P) (levQX R sel mu)) :
    ((topLev Ch sel mu cst P).levG R.m).chr (extTop Ch sel mu cst P g).2.1 = (rowTyG Ch P).chr g.2.1 := by
  rw [LevFam.chr_apply, LevFam.chr_apply]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hg := g.2.1.2 w (Set.mem_univ w)
  have h := (diagEmb_mem_levDiag (Nat.sub_le _ 1) (rowTyG Ch P w) _).2 hg
  exact (lev_lam_congr (congrFun (topLev_levG_m Ch sel mu cst P) w) (extGH_apply (N_m_succ R) g.2.1.1 w) _ h).trans
    (levDiag_lam _ _ rfl h hg)
end GlobalTheory.Mem.Col2
