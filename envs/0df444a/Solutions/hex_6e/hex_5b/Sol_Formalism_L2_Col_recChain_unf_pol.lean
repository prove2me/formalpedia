-- Prove2me | solution 1 for Formalism.L2.Col.recChain_unf_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:41:30.744189+00:00
-- url     : https://prove2.me/submissions/ba7bb784-645e-4d1b-bd53-ac71ada6a906

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
variable {W Λ}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (kk : ∀ i, ClsKer (stepGSD W Λ u i) (stepGSD W Λ u (i + 1)))
    (T : ThetaDat W Λ u) (h : T.Comparison₂ G kk) (i : ℕ) (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) (Q : Pol ℂ X.Tau (R.N i)) :
    (recChain hX σ₀ G u (ChainArg.ofTheta kk T h)).unf i L L' (polFn σ₀ (R.N i) Q) =
      polFn σ₀ (R.N (i + 1)) (jetMap (ι := X.Tau) (jetC T.cD (T.Th i L L')) (fun _ => 0) Q) :=
  unfTh_polFn σ₀ T.cD (T.Th i L L') Q
end Formalism.L2.Col
