-- Prove2me | solution 1 for Formalism.L2.KerInert.transOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:06:50.223365+00:00
-- url     : https://prove2.me/submissions/6a4468e9-f065-4b2b-bb74-8809fe2a544d

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_aa.hex_a2.Thm_Formalism_L2_KerInert_stdInt
import Theorems.hex_92.hex_b4.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eulerProduct_eq_of_curve_ideal
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id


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
theorem _root_.solution (hComb : CombFact) (hPair : PairFact) (hWA : WeakApprox) (hPT : PullTors) (hPull : PullFact)
    (hAlg : AlgFact) (hLin : PSerLin) (hStd : StdStep) (hBI : BasisInv) (hTens : TensFact) (hMM : ThFourInt)
    {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (χ : IdE D → ℂ) (hχ : IsChi D χ) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hin : jacobiSym (-(D.host.d : ℤ)) p = -1) (lam : Qbar →+* ℂ_[p]) (N N' : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hA : admitted D N N' L L') (t : VC D N N') (ht : TorsPrime D p (La D B.tor L L') t) :
    IntS D B.tor p lam L L' (pSer D lam (U D B.tor t (B.eNat χ N N' L L'))) := by
  letI := D.host.cmStar
  obtain ⟨γ, γ', M, M', hAM, hE, hE', rfl, rfl⟩ := hWA D p hp hin N N' L L' hA
  have hEq : Formalism.MainNotions.TaylorLogMetric.eq22 D B.tor χ (B.eNat χ) := Formalism.L2.PairingIndexBounds.Eq.SqG.eulerProduct_eq_of_curve_ideal B hcc hδ χ hχ
  obtain ⟨h1, -, -⟩ := hEq
  obtain ⟨hN, hN', hSM, hSM'⟩ := id hAM
  have hcov : pull D B.tor (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
      (B.eNat χ N N' M M') =
      B.eNat χ N N' (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) M)
        (SDLat.smulLat (γ' : Matrix (Fin N') (Fin N') D.host.E) M') :=
    h1 N N' ⟨M, hSM⟩ ⟨M', hSM'⟩ hN hN' γ γ'
  rw [← hcov]
  have ht' := hPT D cc δ p N N' γ γ' M M' t ht
  exact hPull D cc δ p lam N N' γ γ' M M' t (B.eNat χ N N' M M')
    ((hAlg D cc δ B hcc hδ χ hχ p hp hin N N').1 M M' hAM hE hE' _ ht')
    (stdInt hComb hPair hAlg hLin hStd hBI hTens hMM B hcc hδ χ hχ p hp hin lam N N' M M' hAM hE hE' _ ht')
end Formalism.L2.KerInert
