-- Prove2me | solution 1 for Formalism.L2.KerInert.stdInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:25.692968+00:00
-- url     : https://prove2.me/submissions/04a794f6-b239-4074-8581-5291e9410fcb

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_dc.hex_43.Thm_P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63
import Theorems.hex_7e.hex_f1.Thm_Formalism_L2_KerInert_intS_of_pair
import Theorems.hex_7d.hex_d6.Thm_Formalism_L2_KerInert_thZeroInt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution (hComb : CombFact) (hPair : PairFact) (hAlg : AlgFact) (hLin : PSerLin) (hStd : StdStep)
    (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt)
    {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (χ : IdE D → ℂ) (hχ : IsChi D χ) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (lam : Qbar →+* ℂ_[p]) (N N' : ℕ)
    (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hA : admitted D N N' M M') (hE : EqAt D p (Formalism.MainNotions.StandardLatticesGL3.stdL D N) M) (hE' : EqAt D p (Formalism.MainNotions.StandardLatticesGL3.stdL D N') M')
    (t : VC D N N') (ht : TorsPrime D p (La D B.tor M M') t) :
    IntS D B.tor p lam M M' (pSer D lam (U D B.tor t (B.eNat χ N N' M M'))) := by
  obtain ⟨m, c, s, hc, hs, heq⟩ := hStd D cc δ B hcc hδ χ hχ p hp hin lam N N' M M' hA hE hE' t ht
  have hL := hLin D p lam N N' m c (fun k => U D B.tor (s k) (B.thZero N N')) (fun k => (hc k).1)
    (fun k => (hAlg D cc δ B hcc hδ χ hχ p hp hin N N').2 (s k) (hs k))
  rw [heq]
  show IntS D B.tor p lam M M'
    (pSer D lam (fun z => ∑ k, c k * (fun k => U D B.tor (s k) (B.thZero N N')) k z))
  rw [hL]
  exact hComb D B.tor p lam N N' M M' m (fun k => lamC lam (c k)) _ (fun k => (hc k).2)
    (fun k => intS_of_pair hPair (eqAt_symm' hE) (eqAt_symm' hE')
      (thZeroInt hAlg hBI hTens hMM B hcc hδ χ hχ p hp hin lam N N' hA.1 hA.2.1 (s k) (hs k)))
end Formalism.L2.KerInert
