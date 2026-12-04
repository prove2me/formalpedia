-- Prove2me | solution 1 for Formalism.L2.Ker.KS.dvd_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:25.846466+00:00
-- url     : https://prove2.me/submissions/cd9f0cf1-ce08-49a0-8a1f-04ebb2135bef

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_92.hex_41.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapSplit
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {D : D7}
namespace Formalism.L2.Ker.KS
theorem _root_.solution (Q : Ideal (𝓞 D.host.K)) (hQ : Q.IsPrime) (p : ℕ) (hp : p.Prime) (hpQ : ((p : ℕ) : 𝓞 D.host.K) ∈ Q)
    (n : ℤ) (hn : (n : 𝓞 D.host.K) ∈ Q) : (p : ℤ) ∣ n := by
  by_contra hnd
  have hc : IsCoprime (p : ℤ) n := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hnd
  obtain ⟨u, v, huv⟩ := hc
  apply hQ.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u : 𝓞 D.host.K)) * ((p : ℕ) : 𝓞 D.host.K) + (v : 𝓞 D.host.K) * (n : 𝓞 D.host.K) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 D.host.K) huv
    push_cast at this
    exact this
  rw [← h1]
  exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hn)
end Formalism.L2.Ker.KS
