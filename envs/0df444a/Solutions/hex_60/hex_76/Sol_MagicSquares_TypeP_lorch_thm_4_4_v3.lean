-- Prove2me | solution 1 for MagicSquares.TypeP.lorch_thm_4_4_v3
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T15:44:32.804653+00:00
-- url     : https://prove2.me/submissions/c48acd38-20f6-4523-96ae-6609d0c87091

import Definitions.hex_af.hex_20.Def_LorchLinear_v3
import Theorems.hex_b0.hex_00.Thm_MagicSquares_TypeP_isTypePMostPerfect_of_complementary_pblock
import Theorems.hex_a9.hex_d5.Thm_MagicSquares_TypeP_lorch_lemma_4_1_v3
import Theorems.hex_b3.hex_e5.Thm_MagicSquares_TypeP_linSq_hasComplementaryProperty_v3
import Theorems.hex_a4.hex_08.Thm_MagicSquares_TypeP_linSq_hasPBlockProperty_v3

set_option autoImplicit false

/-!
# Theorem 4.4 (v3): `solution` by dependency reduction

Target (`Theorems/Theorem_4_4_v3.lean`): for every prime `p` and every `r ≥ 2`,

  `IsTypePMostPerfect p (linSq r (LorchM (p := p) r))`,

i.e. the square constructed from `LorchM` over `ZMod p` is type-`p` most-perfect
of order `p ^ r`.

This is the platform solution file: root-level `theorem solution`, four imports
of published Prove2Me modules, and no unfinished proof step or new declaration
of an assumption anywhere in it.  The proof is a single application of published Proposition 2.2 at
`n = p ^ r`:

* `2 ≤ p`                    -- `(Fact.out : p.Prime).two_le`,
* `p ^ 2 ∣ p ^ r`            -- `Nat.pow_dvd_pow p hr`, from `hr : 2 ≤ r`,
* `M := linSq r (LorchM r)`  -- order `p ^ r` by the type of `linSq`,
* `IsNaturalSq M`            -- the **second conjunct** of v3 Lemma 4.1,
* `HasComplementaryProperty p M` -- v3 Lemma 4.2,
* `HasPBlockProperty p M`    -- v3 Lemma 4.3.

The `IsPanMagic` conjunct with both broken-diagonal families is produced inside
Proposition 2.2.  Nothing about `LorchM`, `linSq`, `delta`, `symVal` or `locVec`
is re-proved, no milestone proof is duplicated, and no v1 declaration or v1
target is imported.

The four imported modules:

| module | UUID | status |
|---|---|---|
| `Theorems.Thm_MagicSquares_TypeP_isTypePMostPerfect_of_complementary_pblock` | `b000aed7-aaaf-5494-b84f-885c0952d115` | Proved |
| `Theorems.Thm_MagicSquares_TypeP_lorch_lemma_4_1_v3` | `a9d58905-b936-58e3-873b-d347b2c03896` | Proved |
| `Theorems.Thm_MagicSquares_TypeP_linSq_hasComplementaryProperty_v3` | `b3e5f5c4-2c90-513c-9cd0-3eb6156741ce` | Open |
| `Theorems.Thm_MagicSquares_TypeP_linSq_hasPBlockProperty_v3` | `a4082e03-82ff-5dc6-8679-c986bf3273f7` | Open |

While the last two are Open this file is a **sketch**, not a proof of a Proved
target.
-/

open MagicSquares MagicSquares.TypeP

/-- **Theorem 4.4 (v3)**, by reduction to Proposition 2.2 and Lemmas 4.1--4.3 (v3). -/
theorem solution {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r) :
    IsTypePMostPerfect p (linSq r (LorchM (p := p) r)) :=
  isTypePMostPerfect_of_complementary_pblock
    (Fact.out : p.Prime).two_le       -- 2 ≤ p
    (Nat.pow_dvd_pow p hr)            -- p ^ 2 ∣ p ^ r, from 2 ≤ r
    (linSq r (LorchM (p := p) r))     -- the square, of order p ^ r
    (lorch_lemma_4_1_v3 hr).2         -- naturalness (second conjunct of Lemma 4.1)
    (linSq_hasComplementaryProperty_v3 hr)   -- complementary property
    (linSq_hasPBlockProperty_v3 hr)          -- p × p block property

/-- `solution` is root-level and carries exactly the target statement's type
(same implicit binders, same conclusion); checked by `local_check.sh`. -/
example : ∀ {p r : ℕ} [Fact p.Prime], 2 ≤ r →
    IsTypePMostPerfect p (linSq r (LorchM (p := p) r)) :=
  @solution

-- root-level type of the declaration, for direct comparison with the target
#check @solution

#print axioms solution
