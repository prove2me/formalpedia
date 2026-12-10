-- Prove2me | solution 1 for Formalism.L2.Ker.kerHypOn_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:51:58.713556+00:00
-- url     : https://prove2.me/submissions/d2cc1582-74e9-4975-bf29-6c17b62008a5

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_7f.hex_72.Thm_Formalism_L2_Ker_xiEntry_invA
import Theorems.hex_c9.hex_54.Thm_Formalism_L2_Ker_matEquiv_ofQ
import Theorems.hex_1a.hex_5a.Thm_Formalism_L2_Ker_cp1EquivOn_ofQ
import Theorems.hex_55.hex_a4.Thm_Formalism_L2_Ker_psi_local_law_at_Q_primes
import Theorems.hex_56.hex_e2.Thm_Formalism_L2_Ker_cp2EquivOn_of_ok
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (A : Amb X) (u : Pr.Word) (m2 : ℕ)
namespace Formalism.L2.Ker
theorem _root_.solution {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2) (hPr : Pr.Ok) (hS : QSep Pr sel mu) (hU : QUnif sel mu) (hR : PosT sel mu u)
    (hOk : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b) (P : LevFam X.E X.K R.r Pr.vGs)
    (hK : KerLaws Ch sel mu cst L P m2 b) :
    KerHypOn W Ch sel mu cst L A u m2 b hY P :=
  ⟨matEquiv_ofQ W Ch sel mu cst L A u m2 hS (hPr.T_prime u).pos hOk
      (fun i hi al be p p' x z hz => xiEntry_invA Ch sel mu cst L hPr hL i hi al be p p' x z hz) hK.xi hK.xiQ,
    cp1EquivOn_ofQ W Ch sel mu cst L A u m2 hS (hPr.T_prime u).pos hPr hOk hL b hY hK.psi (fun al => psi_local_law_at_Q_primes Ch sel mu cst L hL hU al b),
    cp2EquivOn_of_ok W Ch sel mu cst L A u m2 hL hS hU hR (hPr.T_prime u).pos hPr hOk b hY P hK.top⟩
end Formalism.L2.Ker
