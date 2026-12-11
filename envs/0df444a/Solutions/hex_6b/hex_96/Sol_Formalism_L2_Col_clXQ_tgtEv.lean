-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_tgtEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T20:58:23.060385+00:00
-- url     : https://prove2.me/submissions/6150ccd5-c57f-4447-9092-c95f1e000f52

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_43.hex_43.Thm_Formalism_L2_Col_clXQ_C_bdd
import Theorems.hex_ff.hex_7e.Thm_Formalism_L2_Col_clXQ_psi_ne
import Theorems.hex_90.hex_fe.Thm_Formalism_L2_Col_clXQ_tgt_of_cov
import Theorems.hex_9b.hex_b7.Thm_Formalism_L2_Col_clXQ_cOf
import Theorems.hex_2e.hex_e0.Thm_Formalism_L2_Col_clXQ_omPhi_inv
import Theorems.hex_d4.hex_5b.Thm_Formalism_L2_Col_twAn_omPhi_supp
import Theorems.hex_b1.hex_c9.Thm_Formalism_L2_Col_twAn_single_int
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (hCT : TruncatedUnfoldingChangeOfVarsTarget) (hc : cst.Ok) {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hd : TwDegOne X w.1) (hi : i + 2 ≤ R.m)
    (hD : i + 1 ≤ cst.D w) {hal : AutY X R i} {hbe : AutY X R (i + 1)} (hba : TwBdd (Pr := Pr) i w.1 hal)
    (hbb : TwBdd (Pr := Pr) (i + 1) w.1 hbe) : TargetEquivarianceLargeDepths Ch sel mu cst i w hal hbe := by
  refine ⟨(i + 1) + (cOf R (i + 1) + 1) * (i + 1), i + 1, fun A' B' hA hB => ?_⟩
  refine clXQ_tgt_of_cov (cst := { cst with A := A', B := B' }) hw hd.2 hi (fun r' hr' => clXQ_psi_ne hc hw hbb hD hr') ?_
  intro r' hr' c' hc' hx y
  exact hCT X.E w.1 X.K (R.N i) (cOf R i) (R.N (i + 1)) (cOf R (i + 1)) (clXQ_cOf hi) hd.1 hd.2 (cst.psi w) (cst.D w) (i + 1) (i + 1) (i + 1)
    (hc.psi_add w) (hc.psi_int w) (omPhi Ch sel mu cst i w hal hbe) (fun x hx' => twAn_omPhi_supp w hw hal hbe hba hbb x hx') hD
    (clXQ_omPhi_inv hw hd.1 hi hba hbb) r' (Subgroup.mem_inf.1 hr').1 c' hc' hx
    (fun s l => clXQ_C_bdd hw hbb hr' _ (twAn_single_int s) l)
    (fun s l => clXQ_C_bdd hw hbb ((Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) w.1) hbe).inv_mem hr') _ (twAn_single_int s) l) hD
    A' B' hA hB (by omega) _ y
end Formalism.L2.Col
