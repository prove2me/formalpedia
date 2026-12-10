-- Prove2me | solution 1 for Formalism.L2.Ker.cp2EquivOn_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:39.915342+00:00
-- url     : https://prove2.me/submissions/aa006a66-ef25-47c2-887d-ba032ee6bdc3

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_4f.hex_75.Thm_Formalism_L2_Ker_top_local_law_at_Q_primes
import Theorems.hex_91.hex_0d.Thm_Formalism_L2_Ker_cp2EquivOn_ofQ
import Theorems.hex_2f.hex_16.Thm_Formalism_L2_Ker_phiTop_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2) (hS : QSep Pr sel mu) (hU : QUnif sel mu) (hR : PosT sel mu u)
    (hT : 0 < Pr.T u) (hPr : Pr.Ok) (hOk : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b) (P : LevFam X.E X.K R.r Pr.vGs)
    (hTop : TopLaw Ch sel mu cst L P m2 b) :
    Cp2EquivOn W Ch sel mu cst L (chTh W Ch sel mu cst A u m2) b hY P :=
  cp2EquivOn_ofQ W Ch sel mu cst L A u m2 hS hR hL.depthQ hT hPr hL.cst_ok hOk b hY P (phiTop_inv Ch sel mu cst hL.hm) hTop
    (top_local_law_at_Q_primes Ch sel mu cst L hL hU P b)
end Formalism.L2.Ker
