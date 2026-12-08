-- Prove2me | solution 1 for Formalism.L2.KerInert.CcGen.factor_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:57:53.650763+00:00
-- url     : https://prove2.me/submissions/cb89788c-8aeb-47c6-989f-b688fa9b3259

import Mathlib
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_5c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InertPrime
import Definitions.hex_f1.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticInvariants_QuadPolyIrreducible
import Definitions.hex_68.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_GenBase
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Theorems.hex_bf.hex_23.Thm_Formalism_L2_KerInert_CcGen_coprime_absNorm_of_not_le
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.CcGen
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.KerInert.CcGen
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hP : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    (hP0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥) {cc : Ideal (𝓞 K)} (hcc : cc ≠ ⊥) :
    ∃ (k : ℕ) (cc' : Ideal (𝓞 K)), cc = Ideal.span {(p : 𝓞 K) ^ k} * cc' ∧
      Nat.Coprime (Ideal.absNorm cc') p := by
  have hpr : Prime (Ideal.span {(p : 𝓞 K)}) := Ideal.prime_of_isPrime hP0 hP
  obtain ⟨k, cc', hnd, heq⟩ :=
    WfDvdMonoid.max_power_factor (by rwa [Ideal.zero_eq_bot]) hpr.irreducible (a₀ := cc)
  refine ⟨k, cc', by rw [heq, Ideal.span_singleton_pow], ?_⟩
  exact coprime_absNorm_of_not_le hp (hP.isMaximal hP0) (fun h => hnd (Ideal.dvd_iff_le.mpr h))
end Formalism.L2.KerInert.CcGen
