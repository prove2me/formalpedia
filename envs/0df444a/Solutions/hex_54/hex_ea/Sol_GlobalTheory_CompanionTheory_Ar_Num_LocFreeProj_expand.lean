-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:48:25.291877+00:00
-- url     : https://prove2.me/submissions/59b5d649-26e0-4b47-8b6b-a35fa2ec82f7

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω] {R : Subalgebra o Ω}
  {E : Type*} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
theorem _root_.solution {k r : ℕ} (f d : Fin k → R) (B : Fin k → Module.Basis (Fin r) Ω E) (M N : ℕ)
    (hd : ∑ l, d l * f l ^ (M + N) = 1) (e : E) :
    ∑ i : Fin k × Fin r, ((d i.1 : Ω) * ((f i.1 : Ω) ^ M * (B i.1).repr e i.2)) •
      ((f i.1 : Ω) ^ N • B i.1 i.2) = e := by
  have hd' : ∑ l, (d l : Ω) * (f l : Ω) ^ (M + N) = 1 := by
    simpa using congrArg Subtype.val hd
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← one_smul Ω e, ← hd', Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [← (B l).sum_repr e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring
end GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
