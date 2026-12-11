-- Prove2me | solution 1 for Abuhlail2026.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:11:35.804095+00:00
-- url     : https://prove2.me/submissions/b875177a-e652-4673-a9e2-cf2414359167

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane167Abu

open Abuhlail2026
open Abuhlail2026.Demiring

variable {S : Type*} (R : Demiring S)

/-- `prod I J ⊆ I ∩ J` for ideals `I, J`: a product `x*y` lies in both ideals
by absorption, and sums stay in both by add-closure. -/
theorem prod_subset_inter {I J : Set S} (hI : R.IsIdeal I) (hJ : R.IsIdeal J) :
    R.prod I J ⊆ I ∩ J := by
  obtain ⟨-, hIadd, hImul⟩ := hI
  obtain ⟨-, hJadd, hJmul⟩ := hJ
  intro z hz
  induction hz with
  | mul hx hy => exact ⟨(hImul _ _ hx).2, (hJmul _ _ hy).1⟩
  | add _ _ ih1 ih2 => exact ⟨hIadd _ ih1.1 _ ih2.1, hJadd _ ih1.2 _ ih2.2⟩

/-- Prime ⇒ strongly irreducible: if `I ∩ J ⊆ P` then `prod I J ⊆ P`, so
primality gives `I ⊆ P` or `J ⊆ P`. -/
theorem prime_to_strong {P : Set S} (hP : R.IsPrime P) :
    R.IsStronglyIrreducible P := by
  obtain ⟨hPid, hPne, hprime⟩ := hP
  refine ⟨hPid, hPne, ?_⟩
  intro I J hI hJ hsub
  have hprod : R.prod I J ⊆ P :=
    fun _ hz => hsub (prod_subset_inter R hI hJ hz)
  exact hprime I J hI hJ hprod

/-- k-prime ⇒ strongly k-irreducible: same argument restricted to k-ideals. -/
theorem kprime_to_strong {P : Set S} (hP : R.IsKPrime P) :
    R.IsStronglyKIrreducible P := by
  obtain ⟨hPk, hPne, hprime⟩ := hP
  refine ⟨hPk, hPne, ?_⟩
  intro I J hI hJ hsub
  have hprod : R.prod I J ⊆ P :=
    fun _ hz => hsub (prod_subset_inter R hI.1 hJ.1 hz)
  exact hprime I J hI hJ hprod

theorem lemma_4_2 (P : Set S) :
    (R.IsPrime P → R.IsStronglyIrreducible P) ∧
      (R.IsKPrime P → R.IsStronglyKIrreducible P) :=
  ⟨prime_to_strong R, kprime_to_strong R⟩

end Lane167Abu

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (P : Set S) :
    (R.IsPrime P → R.IsStronglyIrreducible P) ∧
      (R.IsKPrime P → R.IsStronglyKIrreducible P) :=
  Lane167Abu.lemma_4_2 R P

