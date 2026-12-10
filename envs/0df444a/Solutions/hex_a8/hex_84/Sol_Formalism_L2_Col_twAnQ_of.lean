-- Prove2me | solution 1 for Formalism.L2.Col.twAnQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:10.758282+00:00
-- url     : https://prove2.me/submissions/c367a6c3-a781-4e97-b588-86bfb4f8c3c8

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_f7.hex_0a.Thm_Formalism_L2_Col_twAn_xiSupp
import Theorems.hex_39.hex_72.Thm_Formalism_L2_Col_twAn_psiSupp
import Theorems.hex_38.hex_3f.Thm_Formalism_L2_Col_twAn_psiSuppX
import Theorems.hex_ee.hex_3c.Thm_Formalism_L2_Col_twAn_psiInv
import Theorems.hex_a7.hex_f6.Thm_Formalism_L2_Col_twAn_psiInvX
import Theorems.hex_16.hex_a6.Thm_Formalism_L2_Col_twAn_xiInv
import Theorems.hex_aa.hex_2b.Thm_Formalism_L2_Col_twAn_deep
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1) (hc : cst.Ok)
    (hA : m2 + 1 ≤ cst.A) (hB : m2 + 1 ≤ cst.B) (hM : m2 + 1 ≤ cst.M) (hD : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → m2 ≤ cst.D P)
    (hqK : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → (qOf P.1 : X.K) ≠ 0) : TwAnQ Ch sel mu cst m2 where
  deep := twAn_deep hm hd hc (fun i hi => by omega) (fun i hi => by omega) (fun i hi P hP => by have := hD P hP; omega) hqK
  psiSupp := twAn_psiSupp hm hM
  psiInv := twAn_psiInv hm hM hd
  xiSupp := twAn_xiSupp (fun i hi => by omega)
  xiInv := twAn_xiInv hm (fun i hi => by omega) hd
  psiSuppX := twAn_psiSuppX hA
  psiInvX := twAn_psiInvX hm hB hd
end Formalism.L2.Col
