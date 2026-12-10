-- Prove2me | solution 1 for Formalism.L2.Ker.kerHypOn_repOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:02.374998+00:00
-- url     : https://prove2.me/submissions/c500493f-6edc-4c88-b8c4-45b4c00179dc

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_78.hex_e6.Thm_Formalism_L2_Ker_kerHypOn_of_ok
import Theorems.hex_08.hex_19.Thm_Formalism_L2_Ker_kerLaws_of_repOne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_04.hex_29.Thm_Formalism_L2_Ker_posT_of_mem
import Theorems.hex_32.hex_c6.Thm_Formalism_L2_Ker_qSep_of
import Theorems.hex_d7.hex_42.Thm_Formalism_L2_Ker_qUnif_of
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
theorem _root_.solution {G : ChGlob X R.m} (hL : L.Ok Ch sel mu cst G m2) (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hsel : IsSel X sel)
    (hS : ∀ i, Pr.g i ∈ S) (hST : Pr.T u ∈ S) (hs : cst.sharp = true) (hA : R.m ≤ cst.A)
    (hone : ∀ j, j ≤ m2 + 1 → ∀ (b : L.β j) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → L.h j b P = 1)
    (hOk : ChTh.Ok (Ch := Ch) cst (chTh W Ch sel mu cst A u m2))
    (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
    (hxiQ : ∀ i, i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)), XiLawQ Ch sel mu cst L i al be) :
    KerHypOn W Ch sel mu cst L A u m2 b hY (rPsymF Ch) :=
  kerHypOn_of_ok W Ch sel mu cst L A u m2 hL hPr (qSep_of sel mu hPr hsel hS) (qUnif_of sel mu hX hPr hsel)
    (posT_of_mem sel mu hPr u hsel (hPr.T_prime u) hST) hOk b hY (rPsymF Ch)
    (kerLaws_of_repOne Ch sel mu cst L m2 hL hX hPr hCh hs hA hone b hxiQ)
end Formalism.L2.Ker
