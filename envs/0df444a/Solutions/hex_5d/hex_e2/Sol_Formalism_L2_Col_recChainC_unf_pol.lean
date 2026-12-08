-- Prove2me | solution 1 for Formalism.L2.Col.recChainC_unf_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:07:05.938571+00:00
-- url     : https://prove2.me/submissions/414900dc-aa1c-46e1-9c0b-d1adb6eaba37

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (Am : Amb X) (u : Pr.Word)
variable (Ξ : XiFamC Λ u)
variable {W Λ Ch sel mu cst Am u Ξ}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) {σ₀ : X.K →+* ℂ} {G : ChainGlob W σ₀} (hE : XiEquivC W Λ Ch sel mu cst Am u Ξ)
    (H : XiHypC W Λ Ch sel mu cst Am u Ξ G) (i : ℕ) (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) (Q : Pol ℂ X.Tau (R.N i)) :
    (recChainC hX σ₀ G u (ChainArgC.ofXi hE H)).unf i c c' (polFn σ₀ (R.N i) Q) =
      polFn σ₀ (R.N (i + 1)) (jetMap (ι := X.Tau) (jetC Am.cD (xiThC W Λ sel mu cst Am u Ξ i c c')) (fun _ => 0) Q) :=
  unfTh_polFn σ₀ Am.cD _ Q
end Formalism.L2.Col
