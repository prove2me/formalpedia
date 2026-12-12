-- Prove2me | solution 1 for Formalism.L2.Col.kerEquivC_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:10.30156+00:00
-- url     : https://prove2.me/submissions/95e6d309-05ec-4387-8167-753ce226d78c

import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_a4.hex_87.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQF
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_37.hex_67.Thm_Formalism_L2_Col_clXQ_xiLawQ_holds
import Theorems.hex_88.hex_b4.Thm_Formalism_L2_Col_twCstQ_of
import Theorems.hex_56.hex_20.Thm_Formalism_L2_Col_twCst_D_Q
import Theorems.hex_a4.hex_e5.Thm_Formalism_L2_Col_twIdx_h_g
import Theorems.hex_c7.hex_35.Thm_Formalism_L2_Col_twIdx_ok_closed
import Theorems.hex_64.hex_fa.Thm_Formalism_L2_Col_twNormAt_all
import Theorems.hex_0e.hex_86.Thm_Formalism_L2_Col_twNormDC_of
import Theorems.hex_a6.hex_e9.Thm_Formalism_L2_Col_twSt_bdd
import Theorems.hex_02.hex_54.Thm_Formalism_L2_Col_unfoldingNonvanishingDoubleCoset_holds
import Theorems.hex_a4.hex_85.Thm_Formalism_L2_Ker_kerEquivC_repOne
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E))
    {S : Set ℕ} (mu : Tup X.F X.E X.K S) (A : Amb X) (u : Pr.Word)
    (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (G : ChGlob X R.m)
    {e : Fin R.m → X.Tau → ℚ} {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied G.σ₀ e G.mu0 eta) (hW : Ch.WeilTied G.σ₀ G.xi0)
    (hval : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs →
      ∃ y : X.K, G.σ₀ y = ((((G.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    {m2 : ℕ} (hm : R.m = m2 + 2) (hQG : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs)
    (hd : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → TwDegOne X P.1)
    (hz : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs →
      ∃ z : X.K, G.σ₀ z = Complex.exp (2 * Real.pi * Complex.I / ((qOf P.1 ^ (2 * R.m) : ℕ) : ℂ)))
    (hs : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → ∃ z : X.K, z ^ 2 = (qOf P.1 : X.K))
    (hxi : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → IntAt P.1 G.xi0 ∧ redP P.1 G.xi0 ≠ 0)
    (hsel : IsSel X sel) (hS : ∀ i, Pr.g i ∈ S) (hST : Pr.T u ∈ S)
    (hOk : ChTh.Ok (Ch := Ch) (twCst Ch sel mu G) (chTh W Ch sel mu (twCst Ch sel mu G) A u m2))
    (b : (twIdx Ch sel mu (twCst Ch sel mu G) m2).β (m2 + 1))
    (hY : YbHyp (R := R) sel mu (twCst Ch sel mu G) (twIdx Ch sel mu (twCst Ch sel mu G) m2) u m2 b) :
    KerEquivC W Ch sel mu (twCst Ch sel mu G) (twIdx Ch sel mu (twCst Ch sel mu G) m2) A u m2 b hY (rPsymF Ch) := by
  have hL := twIdx_ok_closed hX hPr hCh h4 G hT hW hval hm hQG hd hz hs hxi
  have hK := twCstQ_of hd hz hs hxi
  have hNall := twNormAt_all (Ch := Ch) (twNormDC_of (Ch := Ch) (unfoldingNonvanishingDoubleCoset_holds (Ch := Ch) G hm hK)) hd
  have hb : ∀ j (b' : (twIdx Ch sel mu (twCst Ch sel mu G) m2).β j) (w : rowSG Pr sel mu), w.1 ∉ Pr.vGs →
      TwBdd (Pr := Pr) j w.1 ((twIdx Ch sel mu (twCst Ch sel mu G) m2).h j b' w) :=
    fun j b' w hw => twSt_bdd hNall j b' w hw
  have hD : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → m2 ≤ (twCst Ch sel mu G).D w := fun w hw => by
    rw [twCst_D_Q hw]
    omega
  exact kerEquivC_repOne W Ch sel mu (twCst Ch sel mu G) (twIdx Ch sel mu (twCst Ch sel mu G) m2) A u m2 hL hX hPr hCh hsel hS hST
    rfl (by show R.m ≤ R.m + 1; omega) (fun j _ b' P hP => twIdx_h_g (Ch := Ch) (cst := twCst Ch sel mu G) (m2 := m2) hP) hOk b hY
    (fun i hi al be => clXQ_xiLawQ_holds hL hd hb hD hi al be)
end Formalism.L2.Col
