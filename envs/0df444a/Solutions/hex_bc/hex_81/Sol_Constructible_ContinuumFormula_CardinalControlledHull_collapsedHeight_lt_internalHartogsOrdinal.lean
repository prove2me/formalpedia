-- Prove2me | solution 1 for Constructible.ContinuumFormula.CardinalControlledHull.collapsedHeight_lt_internalHartogsOrdinal
-- status  : ACCEPTED   (prove)
-- author  : @Victorized
-- created : 2026-10-25T23:37:39.624803+00:00
-- url     : https://prove2.me/submissions/19c3b80f-0a97-4a46-8724-839fa34307b9

import Definitions.hex_e6.hex_cc.Def_CH_ConstructibleGCH_Library05

/-
Prove2Me adaptation of the constructible-universe formalization by Zike Liu,
Apache-2.0, commit 7f5a7d03d63d9769172f17350bbe8303996e5b53.
Original copyright notices are preserved below.

**Formalization credit:** **Wentao Li (Victor)**, under the Prove2Me account **Victorized**, with assistance from OpenAI Codex.
-/

set_option Elab.async false
set_option maxHeartbeats 2000000

/- Source module: Solutions.Work_ConstructibleGCH_ReuseBase -/
section GCHSource_Work_ConstructibleGCH_ReuseBase
set_option autoImplicit false












/-!
# Adaptation of Zike Liu's constructible-universe Choice proof

Original formalization: Copyright (c) 2026 Zike Liu, Apache-2.0.
Source: https://github.com/05-02-07/lean-constructible-universe
Commit: 7f5a7d03d63d9769172f17350bbe8303996e5b53.
All original per-file copyright notices are retained below.

**Formalization credit:** **Wentao Li (Victor)**, under the Prove2Me account **Victorized**, with assistance from OpenAI Codex.

This credit concerns the Prove2Me adaptation and semantic bridge. The original
well-ordering formalization is by Zike Liu, credited above and in each source section.
-/

set_option autoImplicit false


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Def -/
section CUAdapterModule0
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The relation-algebra definition of `Def`

This file formalizes the relation-algebra presentation of first-order
definability:

* `D 0 A n` consists of the atomic membership and equality relations;
* `D (k+1) A n` is closed under complement, intersection, and existential
  projection, using relations from stage `k`;
* `Df A n` is the union of all finite stages;
* `definablePowerset A` consists of the sections of relations in `Df` obtained
  by fixing finitely many parameters.

Here the underlying set `a` is represented by a Lean type `A`, equipped with
the binary relation which plays the role of membership.  Thus `Tuple A n` is
the type-theoretic counterpart of `a^n`.
-/


open Set

universe u

namespace Constructible











/-! ## An independent syntax and satisfaction relation -/



namespace FOFormula























/-! ### Variable management -/

















/-! ### Bounded quantifiers -/









end FOFormula

section Atomic

variable {A : Type u} (E : A → A → Prop)

































/-! ### Equivalence with first-order formula semantics -/





























end Atomic

/-! ## Specialization to Mathlib's ZFC universe -/

section ZFC

/-!
### An internal `ZFSet` version of the definable-powerset operation

The following construction uses the powerset and separation operations of
`ZFSet`.  Consequently `DefZF a` is itself a genuine ZFC set, not merely an
external Lean predicate on `ZFSet`.
-/











private theorem representZFSubset_subset (a : ZFSet.{u})
    (s : Set (ZFCarrier a)) : representZFSubset a s ⊆ a := by
  intro x hx
  exact (mem_representZFSubset_iff a s x).mp hx |>.1















/-! ### Basic structural properties of `DefZF` -/





















/-!
### The internally represented constructible hierarchy

Every value of `LStageZF` is an actual `ZFSet`.  At a limit ordinal `l`, the
index type `Set.Iio l` is small in universe `u`; `replacementRangeZF` first
forms the range of the preceding levels as a ZFC set and `limitUnionZF` then
applies internal union.  This use of `ZFSet.image` is the ambient,
metatheoretic Replacement step in the standard external recursion defining
`L`.  Mathlib's class `ZFSet.Definable` means that a function lifts to `PSet`;
it does not assert object-language first-order definability in `L`.
-/































/-- Earlier levels occur as elements of every strictly later level. -/
private theorem LStageZF_mem_of_lt {α β : Ordinal.{u}} (hαβ : α < β) :
    LStageZF α ∈ LStageZF β := by
  exact LStageZF_mono (Order.succ_le_of_lt hαβ)
    (LStageZF_mem_succ α)













































end ZFC

end Constructible
end CUAdapterModule0


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Delta0 -/
section CUAdapterModule1
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Bounded formulas for the constructible hierarchy

This file introduces an intrinsically scoped syntax for `Δ₀` formulas in the
language of set theory.  Quantifiers are bounded syntactically.  The syntax is
translated to `Constructible.FOFormula`, and its semantics is proved absolute
between a transitive `ZFSet` and the ambient `ZFSet` universe.
-/


universe u

namespace Constructible











namespace Delta0Formula































/-! ## Absoluteness -/

















end Delta0Formula

end Constructible
end CUAdapterModule1


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Godel -/
section CUAdapterModule2
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Gödel operations and rudimentary closure

This file implements the standard Jensen--Devlin basis `F₀, ..., F₈` of
rudimentary (Gödel) operations on Mathlib's internal `ZFSet` universe.  Tuples
are right-associated Kuratowski pairs:

`⟨x, y, z⟩ = ⟨x, ⟨y, z⟩⟩`.

The resulting `rudimentaryClosure U` starts from `U ∪ {U}`.  The candidate
Gödel presentation of the definable powerset is then

`powerset U ∩ rudimentaryClosure U`.

Its equality with `Constructible.DefZF U` for transitive `U` is deliberately
not built into the definition; it is a theorem to be established separately.
-/


open Set

universe u

namespace Constructible.Godel

















































































































end Constructible.Godel
end CUAdapterModule2


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Delta0Godel -/
section CUAdapterModule3
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Bounded formulas for Gödel operations

This file supplies reusable `Δ₀` formulas for the finite set encodings used
by the Jensen--Devlin Gödel operations.  All coordinate conventions are
intrinsically checked by the `Fin` indices.
-/


open Set

universe u

namespace Constructible.Delta0Formula









































end Constructible.Delta0Formula

namespace Constructible.Godel

open Constructible.Delta0Formula

/-!
The fixed assignment convention for the following formulas is `![q,x,y]`:
coordinate `0` is the candidate member and coordinates `1,2` are the two
arguments of the Gödel operation.
-/



















































end Constructible.Godel
end CUAdapterModule3


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Delta0GodelGraph -/
section CUAdapterModule4
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Bounded graph formulas for the Gödel operations

Membership in every Jensen--Devlin operation is `Δ₀`.  This file strengthens
that result to formulas for the full graphs `out = Fᵢ(x,y)`, using only bounded
quantifiers in both containment directions.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula









/-! All graph formulas below use the fixed assignment `![out,x,y]`. -/



















































end Constructible.Godel
end CUAdapterModule4


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Bounding -/
section CUAdapterModule5
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Stage bounds in the constructible hierarchy

This file collects the external bounding facts used to turn set-indexed
families of constructible sets into constructions inside one level of `L`.
The index type of the members of a `ZFSet` is small, so a family of witnesses
in `Ordinal.{u}` has a supremum in the same universe.
-/


open Set

universe u

namespace Constructible

section ZFC











end ZFC

end Constructible
end CUAdapterModule5


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Ordinals -/
section CUAdapterModule6
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Ordinals in the constructible universe

The property of being a von Neumann ordinal is expressed by a bounded
first-order formula.  Its absoluteness to a transitive level lets us prove,
simultaneously, that the ordinal elements of `LStageZF α` have rank below `α`
and that `α.toZFSet` is contained in that level.
-/


open Set

universe u

namespace Constructible

section ZFC

namespace OrdinalFormula













end OrdinalFormula











end ZFC

end Constructible
end CUAdapterModule6


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.FiniteSequenceZF -/
section CUAdapterModule7
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Finite sequences as ZF sets

This file gives a small, structural encoding of finite lists of `ZFSet`s.
The payload is a chain of Kuratowski ordered pairs terminated by the empty
set.  The public sequence code also stores the von Neumann ordinal coding of
the list length.

The construction is deliberately recursive.  In particular, it does not use
an external image and therefore its constructibility proof only needs the
already established closure of `L` under ordered pairs.
-/


universe u

namespace Constructible

namespace FiniteSequenceZF































end FiniteSequenceZF

end Constructible
end CUAdapterModule7


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.IndexedSequenceZF -/
section CUAdapterModule8
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Indexed finite-sequence codes

The structural list code in `FiniteSequenceZF` is convenient for recursion.
For first-order definitions of lexicographic order, however, direct access to
the entry at an internal natural-number index is more useful.  This file codes
a list by the finite graph

`{ <xs[i], i> | i < xs.length }`

and stores its length alongside that graph.  This indexed-sequence encoding
uses pairs `<output,input>`.  It is intentionally distinct from Mathlib's
`ZFSet.IsFunc` convention, whose function graphs use `<input,output>`.
-/


universe u

namespace Constructible



namespace IndexedSequenceZF

open FiniteSequenceZF























end IndexedSequenceZF

end Constructible
end CUAdapterModule8


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Rudimentary -/
section CUAdapterModule9
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Formal terms for rudimentary closure

The closure in `Godel.lean` is defined by finite iteration.  This
file gives the equivalent finite term syntax.  The generic theorem applies to
any internally represented seed; its specialization to `U ∪ {U}` uses `none`
for the generator `U` and `some x` for a parameter `x ∈ U`.
-/


universe u v

namespace Constructible.Godel



namespace RudimentaryTerm

variable {α β : Type u}

















end RudimentaryTerm

















end Constructible.Godel
end CUAdapterModule9


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryCode -/
section CUAdapterModule10
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Canonical codes for rudimentary terms

A term is encoded in prefix form.  An application token stores the lengths of
both encoded subterms, making the code unambiguously decodable.  Shortlex on
these finite token lists gives a well-order whenever the variable labels are
well-ordered.  Consequently every value in a rudimentary closure has a unique
least representing term.
-/


universe u

namespace Constructible.Godel

namespace RudimentaryTerm











/-! ## The structural well-order -/













/-! ## Least representations -/













end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule10


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryTermZFCode -/
section CUAdapterModule11
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal ZF codes for rudimentary terms

This file encodes the external inductive syntax `RudimentaryTerm alpha` by
genuine `ZFSet`s.  A variable encoding `rho` supplies the internal code for
each variable:

* `var a` is coded by the triple `⟨0, rho a, ∅⟩`;
* `app i left right` is coded by
  `⟨1, i, ⟨code left, code right⟩⟩`.

All pairs and triples are Kuratowski pairs.  The encoding is injective when
`rho` is injective, and its values are constructible when the variable codes
are constructible.
-/


universe u v

namespace Constructible.Godel

namespace RudimentaryTerm

noncomputable section





























end

end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule11


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryPrefixZFCode -/
section CUAdapterModule12
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal ZF codes for rudimentary prefix syntax

`RudimentaryTerm.code` is an external Lean list of prefix tokens.  This file
turns each token into a genuine `ZFSet`, then applies
`FiniteSequenceZF.sequenceCode` to internalize the whole finite prefix list.

Variable tokens carry the actual value of `rudimentaryGenerator`: `none` is
coded by `U`, while `some x` is coded by `x`.  These values are distinct by
foundation because every such `x` belongs to `U`.  Operation tokens carry the
operation index and the two subterm-code lengths.

This file only establishes faithful internal coding and constructibility.  It
does not internalize the shortlex comparison or term evaluation relation.
-/


universe u

namespace Constructible.Godel

namespace RudimentaryTerm

noncomputable section





















end


end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule12


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.DefWellOrder -/
section CUAdapterModule13
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A well-order on one definability step

Every member of `godelDef U` has a least rudimentary term representing it,
relative to a well-order of the generators `Option (ZFCarrier U)`.  Distinct
sets have distinct least terms because evaluating such a term recovers the
set.  Pulling the structural term order back along this injection therefore
well-orders `godelDef U`.
-/


universe u

namespace Constructible.Godel

open RudimentaryTerm













end Constructible.Godel
end CUAdapterModule13


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryGraph -/
section CUAdapterModule14
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# First-order graph formulas for rudimentary terms

Every rudimentary term with finitely many variables has an exact graph formula
in the ambient `ZFSet` universe.  Terms over an arbitrary variable type are
first reified using one finite parameter slot for each variable occurrence.

The application case below deliberately uses two unrestricted existential
quantifiers.  Thus the resulting formula is an ambient first-order graph; it
does not assert that all intermediate term values belong to a prescribed
transitive set.
-/


universe u v

namespace Constructible.Godel

open Constructible.Delta0Formula

namespace RudimentaryTerm

























end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule14


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Simple -/
section CUAdapterModule15
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The bounded-section interface for the Gödel/Def bridge

The ambient graph of a composed rudimentary term may use intermediate values
outside a transitive carrier `U`.  The bridge to `DefZF U` therefore targets a
stronger certificate: an ambient `Δ₀` formula defining membership in the final
set, using only genuine members of `U` as parameters.

The substitution and generated-formula modules produce `Delta0Section` values;
`Delta0Section.mem_DefZF` is the final absoluteness step.
-/


universe u

namespace Constructible

open Delta0Formula





namespace Godel





end Godel

end Constructible
end CUAdapterModule15


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.FormulaGodel -/
section CUAdapterModule16
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Formula relations as rudimentary sets

This module compiles every internally scoped first-order formula over a
transitive `ZFSet` into a rudimentary relation set.  Taking a parameter fiber
then proves the formula-to-Gödel inclusion for `Def(U)`.
-/


open Set

universe u

namespace Constructible.Godel





































namespace RelationRep















































end RelationRep



end Constructible.Godel
end CUAdapterModule16


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleSubstitution -/
section CUAdapterModule17
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Strong-simple substitution

This file implements the substitution machinery for the inclusion
`godelDef U ⊆ DefZF U`.

The key point is that a membership section is not stable under composition.
This file develops complete elimination cases for set difference, internal
union, and unordered pairing, together with the generic composition and
simultaneous-substitution machinery used by the remaining primitive operations.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n m k : Nat}



namespace DiffExpr







end DiffExpr





































/-! ## A second complete case: internal union (`F₅`) -/



namespace UnionExpr







end UnionExpr







































/-! ## A third complete case: unordered pairing (`F₀`) -/



namespace PairExpr



end PairExpr







































/-! ## Checked composition -/





/-! ## Eliminating the distinguished universe constant -/

namespace EraseUniverse

















end EraseUniverse











/-! ## Simultaneous substitutions and genuine term composition -/















end Constructible.Godel
end CUAdapterModule17


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimplePairSets -/
section CUAdapterModule18
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Simplicity of ordered pairs and pair sets

This file proves strong simplicity for Kuratowski ordered pairing and for the pair-set operations
used in the Gödel basis.
-/

open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n m k : Nat}

section

/-! ## Ordered pairing is simple -/








/-! ## Eliminating a last-coordinate ordered-pair value -/













/-! ## A shared expression compiler for `F₂` and `F₇` -/



namespace PairSetKind









end PairSetKind



namespace PairSetExpr







end PairSetExpr





















































end

end Constructible.Godel
end CUAdapterModule18


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleComposition -/
section CUAdapterModule19
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Composition of simple set functions

This file proves that strong simplicity is preserved by unary and binary composition. The tuple
renamings below arrange arguments and intermediate values for the corresponding bounded formulas.
-/


universe u

namespace Constructible.Godel



















end Constructible.Godel
end CUAdapterModule19


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleTerms -/
section CUAdapterModule20
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Simplicity of rudimentary terms

This file lifts simplicity from the basic Gödel operations to arbitrary finite rudimentary terms
and reifies their parameters over an internal carrier.
-/


universe u

namespace Constructible.Godel















end Constructible.Godel
end CUAdapterModule20


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleCompiler -/
section CUAdapterModule21
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Compiling simple set functions

This file packages the data needed to eliminate a binary set-valued operation from bounded
formulas and proves the generic correctness lemmas for that elimination procedure.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n m k : Nat}





namespace ValueExpr











end ValueExpr





























end Constructible.Godel
end CUAdapterModule21


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleGenerated -/
section CUAdapterModule22
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Generated bounded formulas for simple set functions

This file derives reusable elimination formulas from `SimpleValueSpec` and proves the resulting
strong-simplicity theorem for ternary membership descriptions.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n : Nat}

















end Constructible.Godel
end CUAdapterModule22


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleF3F4 -/
section CUAdapterModule23
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Simplicity of the Gödel operations F3 and F4

This file instantiates the generic simple-function compiler for the two operations that extract
triple components from Kuratowski-pair encodings.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n : Nat}



namespace TripleSetKind









end TripleSetKind



























end Constructible.Godel
end CUAdapterModule23


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SimpleF6F8 -/
section CUAdapterModule24
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Simplicity of the Gödel operations F6 and F8

This file instantiates the generic simple-function compiler for component extraction, fibers, and
the remaining bounded pair-component operation represented here by F6 and F8.
-/


open Set

universe u

namespace Constructible.Godel

open Constructible.Delta0Formula

variable {n : Nat}























/-! ## Fibers are simple -/

















/-! ## F8 is a bounded image by the simple fiber operation -/













end Constructible.Godel
end CUAdapterModule24


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Equivalence -/
section CUAdapterModule25
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Equivalence of formula and rudimentary definability

This file proves Jensen's equivalence between first-order definable subsets of a transitive set
and the powerset-bounded closure under the nine basic Gödel operations.
-/


open Set

universe u

namespace Constructible.Godel













end Constructible.Godel
end CUAdapterModule25


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryConstructible -/
section CUAdapterModule26
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Constructibility of rudimentary term values

Every primitive Gödel operation preserves constructibility. The proof first
shows that all members of an operation value are constructible, bounds those
members together with the two operands in one constructible stage, and then
uses the existing bounded definition of the operation to place its value in
the next stage.

It follows by structural induction that a rudimentary term whose generators
belong to `L` also evaluates to an element of `L`.
-/


open Set

universe u v

namespace Constructible

namespace Godel











namespace RudimentaryTerm



end RudimentaryTerm





end Godel

end Constructible
end CUAdapterModule26


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgram -/
section CUAdapterModule27
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Postfix stack programs for rudimentary evaluation

Prefix tree codes are useful for structural arguments, but a uniform
first-order evaluator would have to parse arbitrary subtree boundaries.  A
postfix stack program has a local transition semantics instead:

* a variable token pushes its generator value;
* an operation token pops the right and left operands and pushes their value.

The token lists still carry a Shortlex well-order. Hence every value in one
Gödel-definability step has a least evaluating program, and these least
programs give a well-order of that step. The local transition semantics admits
internalization by a finite set-coded execution trace.
-/


universe u v

namespace Constructible.Godel

namespace RudimentaryTerm















/-! ## The structural program well-order -/









/-! ## Least programs representing definable values -/

















end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule27


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramZFCode -/
section CUAdapterModule28
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal codes for rudimentary stack programs

Postfix program tokens and whole instruction lists are encoded by genuine
`ZFSet`s.  Variable tokens carry their generator value; operation tokens carry
the finite ordinal operation index.  Whole programs use the indexed sequence
encoding, which is tailored to a first-order execution-trace predicate.
-/


universe u

namespace Constructible.Godel

namespace RudimentaryTerm

noncomputable section

















end

end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule28


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackStepFormula -/
section CUAdapterModule29
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A first-order transition formula for rudimentary stack programs

The fixed parameter layout is

`[U, varTag, appTag, empty, op0, ..., op8, token, input, output]`.

The last three coordinates are the instruction and the two stack states.  A
variable instruction pushes its generator.  An operation instruction pops the
right and left operands, applies the selected Gödel operation, and pushes the
result.  Stack states use `FiniteSequenceZF.listCode`, whose cons constructor
is precisely a Kuratowski pair.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

open Constructible.Delta0Formula

/-! ## Fixed indices -/



















/-! ## Variable and operation branches -/











/-! ## Assignments and semantics -/















































end Constructible.Godel.RudimentaryTerm
end CUAdapterModule29


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackStepDecode -/
section CUAdapterModule30
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Decoding arbitrary satisfying stack-step codes

The basic semantic theorem for `stackStepFormula` was first stated on genuine
token and stack codes.  Whole-program soundness also needs the converse shape:
starting from a genuine input stack code, every arbitrary raw token/output pair
accepted by the formula must decode to a real instruction and a real output
stack.  This file proves exactly that fact.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

open FiniteSequenceZF





end Constructible.Godel.RudimentaryTerm
end CUAdapterModule30


/- Original module: ConstructibleUniverse.ModelTheory.SetTheory.Basic -/
section CUAdapterModule31
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Language of Set Theory

This file defines the first-order language with a single binary relation symbol
for membership. Equality is provided by first-order logic itself.

## Main Definitions

- `FirstOrder.Language.setTheory` is the first-order language of set theory.
- `FirstOrder.Language.Term.mem` is the atomic formula asserting membership between two terms.
- `FirstOrder.Language.setTheoryStructure` interprets membership as a binary relation.
-/


universe u v

namespace FirstOrder.Language

open Structure

variable {M : Type u} {α : Type v} {n : ℕ}













end FirstOrder.Language
end CUAdapterModule31


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Semantics -/
section CUAdapterModule32
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# Semantics for formulas in the language of set theory

This file provides relation-parametric term evaluation and formula realization
for Mathlib's first-order language of set theory.

The relation-parametric semantics below uses `BoundedFormula Empty n`: there are no
named free variables, and the `n` variables currently in scope are interpreted
by an assignment `Fin n -> A`.
-/


universe u

namespace Constructible

namespace Model

















end Model

end Constructible
end CUAdapterModule32


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Model -/
section CUAdapterModule33
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The first-order structure carried by the constructible universe

This file connects the formula syntax used to construct `L` with Mathlib's
general model-theory API.  The language has no function symbols and one binary
relation symbol, interpreted as membership.

The existing `Constructible.FOFormula n` treats all `n` variables uniformly
and appends a bound variable at the end of a tuple.  Mathlib's
`BoundedFormula Empty n` has exactly the same convention, so the translation
below does not need a variable permutation.
-/


open Set

universe u

namespace Constructible

namespace Model

/-! ## Raw-domain semantics for external classes -/

































section ArbitraryStructure

variable {A : Type u} (E : A -> A -> Prop)













end ArbitraryStructure

/-!
## `DefZF` through Mathlib formulas
-/





end Model

end Constructible
end CUAdapterModule33


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.FiniteSequenceComparison -/
section CUAdapterModule34
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Bounded comparison formulas for finite-sequence codes

The von Neumann codes used for lengths are ordered by membership, so their
strict comparison has a fixed atomic formula.  We also package the
lexicographic comparison of an operation token's three numeric components.

The equal-length branch of shortlex for `FiniteSequenceZF.sequenceCode` is
handled by the indexed-sequence validity and lookup infrastructure developed
in the companion modules.  The formulas below provide the reusable numeric
and lexicographic components used by those constructions.
-/


universe u

namespace Constructible

namespace FiniteSequenceZF

/-! ## Natural-number codes -/















end FiniteSequenceZF

namespace Godel.RudimentaryTerm

/-! ## Numeric operation-token payloads -/













end Godel.RudimentaryTerm

end Constructible
end CUAdapterModule34


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.IndexedSequenceValidity -/
section CUAdapterModule35
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Validity and decoding of indexed finite-sequence codes

The indexed representation is useful only if object-language predicates cannot
accept spurious infinite or non-functional graphs as finite programs.  This
file supplies a fixed first-order validity predicate and proves two
representation theorems:

* every genuine `sequenceCode xs` is valid;
* every valid code represents one actual finite Lean list.

The representing graph is allowed to contain irrelevant extra elements.  At
each index below the recorded length, however, it must contain exactly one
value. Every predicate consuming this representation inspects only those
indexed values, so this is the precise invariant required for sound decoding.
-/


universe u

namespace Constructible.IndexedSequenceZF

open FiniteSequenceZF

/-! ## Natural members of omega and finite ordinals -/





/-! ## The fixed first-order predicate -/









/-
Assignment layout in the innermost context:

`[omega, sequence, length, graph, index, value, other]`.
-/













/-! ## External representation and decoding -/









end Constructible.IndexedSequenceZF
end CUAdapterModule35


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackTrace -/
section CUAdapterModule36
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Finite execution traces for rudimentary stack programs

The object-language evaluator quantifies over a set-coded finite trace. This
file isolates the corresponding external machine theorem: successful
evaluation is equivalent to a finite chain of local `runStackToken` steps.
It also records constructibility of every state and of the indexed trace code.
-/


universe u v

namespace Constructible.Godel.RudimentaryTerm

/-! ## Recursive traces and their endpoint semantics -/















/-! ## Indexed characterization -/









/-! ## Constructibility of successful traces -/









end Constructible.Godel.RudimentaryTerm
end CUAdapterModule36


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackTraceDecode -/
section CUAdapterModule37
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Decoding raw formula-certified stack traces

Starting from a genuine input stack code, the one-step decoding theorem can
be iterated along raw token and state-code lists.  This reconstructs an actual
typed stack program and an `ExecutionTrace`.  Conversely, encoding any real
execution trace makes every adjacent triple satisfy `stackStepFormula`.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

open FiniteSequenceZF

noncomputable section



















end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule37


/- Original module: ConstructibleUniverse.ModelTheory.SetTheory.ZF -/
section CUAdapterModule38
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Theory ZF

This file defines the Zermelo--Fraenkel axioms in the first-order language of set theory.
The Separation and Replacement schemes range over all formulas in that language, with finitely
many free variables.

## Main definitions

- `FirstOrder.SetTheory.ZFAxiom` indexes the finite axioms and the two axiom schemes.
- `FirstOrder.SetTheory.ZFAxiom.toSentence` is the sentence associated with a ZF axiom.
- `FirstOrder.SetTheory.ZFAxiom.toProp` gives the usual semantics of each axiom.
- `FirstOrder.Language.Theory.ZF` is the first-order theory of ZF.
-/


universe u

namespace FirstOrder.SetTheory

open Language Language.BoundedFormula Language.Structure
open scoped FirstOrder



/-! The following relabellings make the de Bruijn variable order in the two schemes explicit. -/













































end FirstOrder.SetTheory
end CUAdapterModule38


/- Original module: ConstructibleUniverse.ModelTheory.SetTheory.ZFC -/
section CUAdapterModule39
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Theory ZFC

This file extends the first-order theory `Language.Theory.ZF` by the Axiom of Choice. We use the
standard disjoint-family formulation: every pairwise disjoint family of nonempty sets has a set
meeting each member of the family in exactly one element.

## Main definitions

- `FirstOrder.SetTheory.choiceSentence` is the Axiom of Choice in the language of set theory.
- `FirstOrder.SetTheory.ModelsChoice` is its usual disjoint-family semantics.
- `FirstOrder.Language.Theory.ZFC` is ZF together with `choiceSentence`.
- `FirstOrder.Language.Theory.model_ZFC_iff` characterizes models of ZFC.
-/


universe u

namespace FirstOrder.SetTheory

open Language Language.BoundedFormula Language.Structure
open scoped FirstOrder



















end FirstOrder.SetTheory
end CUAdapterModule39


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.BasicAxioms -/
section CUAdapterModule40
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The elementary set axioms in the constructible universe

This file records the axioms which follow immediately from transitivity and
the basic closure properties of `L`.  They are stated on `Model.LCarrier`, so
they connect directly to the sentences in the membership language.
-/


open Set

universe u

namespace Constructible.Model

















end Constructible.Model
end CUAdapterModule40


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Infinity -/
section CUAdapterModule41
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Infinity in the constructible universe

The standard von Neumann code `omega0.toZFSet` is constructible.  Its ordinal
membership characterization immediately gives the empty element and closure
under von Neumann successor.
-/


universe u

namespace Constructible.Model









end Constructible.Model
end CUAdapterModule41


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.PowerSet -/
section CUAdapterModule42
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The internal powerset axiom for the constructible universe

The ambient powerset of a constructible set need not itself be constructible.
The powerset computed by `L` contains exactly those ambient subsets which are
constructible.  We first bound all such subsets in one level and then define
the required collection over that level.

This is the standard inner-model proof using the ambient set
`P(a) intersect L`.  Here that ambient set is constructed by Mathlib's
predicate-valued `ZFSet.sep`.  The resulting membership theorem is exact, but
this operation should not be confused with an already formalized invocation
of an object-language formula defining `L` in an arbitrary ZFC model.
-/


open Set

universe u

namespace Constructible

section ZFC











end ZFC

end Constructible
end CUAdapterModule42


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Reflection -/
section CUAdapterModule43
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Formula reflection for the constructible hierarchy

For a fixed first-order formula and a starting level, this file constructs an
omega-chain of levels.  At every successor step, witnesses for all existential
subformulas with parameters in the current level are added.  The union level
is then closed under the relevant witnesses, so the Tarski--Vaught induction
shows that the formula has the same truth value there as in the full class
`L`.

The witness selector below lives in Lean's ambient classical metatheory.  It
is used only to obtain ordinal bounds in this semantic proof and is not an
internally represented choice function of `L`.  Consequently this file
implements the standard reflection argument for the concrete `ZFSet`
universe; it is not by itself a syntactic reflection proof over an arbitrary
model of ZF.
-/


open Set

universe u

namespace Constructible

section ZFC

open Model

































































end ZFC

end Constructible
end CUAdapterModule43


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Separation -/
section CUAdapterModule44
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Full Separation in the constructible universe

For a formula with constructible parameters and a constructible set `a`, a
reflecting level turns truth in the proper class `L` into ordinary
first-order truth over one internal stage.  The corresponding definable
subset of that stage lies in its `DefZF`; intersecting it with `a` gives the
required Separation set.
-/


open Set

universe u

namespace Constructible

section ZFC









end ZFC

end Constructible
end CUAdapterModule44


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Collection -/
section CUAdapterModule45
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Collection in the constructible universe

Ambient choice selects one constructible witness for each member of the
given internal set.  Since that index type is small, the occurrence levels of
all selected witnesses have a supremum.  The corresponding constructible
stage is itself an element of `L` and collects every selected witness.

The selected family is a function in Lean's classical metatheory, not a
function graph assumed to belong to `L`.  Thus there is no circular use of
the target Axiom of Choice.  A proof parameterized over arbitrary ZF models
would instead have to internalize the corresponding rank-bounding or
Collection argument.
-/


universe u

namespace Constructible

section ZFC







end ZFC

end Constructible
end CUAdapterModule45


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Replacement -/
section CUAdapterModule46
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Replacement in the constructible universe

Collection first gives a constructible set containing a value for every
input.  Full Separation then cuts out the exact range.  The formula
`replacementRangeFormula phi` expresses that its last variable is related by
`phi` to some member of the set parameter immediately preceding it.
-/


universe u

namespace Constructible

section ZFC

namespace Model



end Model

















end ZFC

end Constructible
end CUAdapterModule46


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.ZFModel -/
section CUAdapterModule47
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The constructible universe is a model of ZF

This file packages the closure, reflection, bounding, and ordinal results for
the constructible universe into Mathlib's canonical first-order theory of ZF.
The Separation and Replacement schemes range over every formula in
`FirstOrder.Language.setTheory`.
-/


universe u

namespace Constructible.Model



end Constructible.Model
end CUAdapterModule47


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.Choice -/
section CUAdapterModule48
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The Axiom of Choice for the constructible universe

The canonical model-theoretic ZFC API supplies the disjoint-family formulation
of Choice. This file proves that a definable relation giving unique minima to
all nonempty constructible sets produces the required choice sets in `L`.
-/


universe u

namespace Constructible

namespace Model



end Model

namespace ChoiceSyntax

/-! ## Selecting minima -/









end ChoiceSyntax

namespace Model





end Model

end Constructible
end CUAdapterModule48


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.InternalWellOrder -/
section CUAdapterModule49
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal well-orders and Choice in the constructible universe

An external Lean relation is not enough to prove Choice inside `L`: its graph
must itself be represented by a constructible set.  This file isolates that
requirement.  A constructible set `r` represents the relation
`x <_r y` when the Kuratowski pair `⟨x,y⟩` belongs to `r`.

We prove that if every constructible set is well-orderable by such a
constructible graph, then `L` satisfies the disjoint-family form of Choice and
hence Mathlib's canonical first-order theory ZFC. The proposition
`ModelsInternalWellOrdering` is the interface used to derive these results.
-/


open Set

universe u

namespace Constructible

namespace Delta0Formula

/-! ## Bounded absoluteness for the proper class `L` -/





end Delta0Formula

namespace Model

/-! ## Relations represented by constructible graphs -/











/-! ## The object-language graph predicate -/















/-! ## Unique minima from an internal well-order -/



/-! ## Choice and ZFC -/





end Model

end Constructible
end CUAdapterModule49


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.FiniteOrdinalSuccessorFormula -/
section CUAdapterModule50
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A bounded formula for von Neumann successor

This file defines an arity-polymorphic bounded formula saying that one
coordinate is the von Neumann successor of another.  The formula is used for
the transition from index `k` to index `k + 1` in internally coded execution
traces.
-/


open Set

universe u

namespace Constructible

namespace Delta0Formula















end Delta0Formula

namespace FiniteSequenceZF













end FiniteSequenceZF

end Constructible
end CUAdapterModule50


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.IndexedSequenceOrderFormula -/
section CUAdapterModule51
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# First-order comparison of indexed finite-sequence codes

This file gives fixed object-language formulas for reading the indexed graph
stored by `IndexedSequenceZF.sequenceCode`, comparing prefixes, and building
shortlex comparisons. It uses the indexed representation throughout.
-/


universe u

namespace Constructible.IndexedSequenceZF

open FiniteSequenceZF

/-! ## Indexed access -/





















/-! ## Equal prefixes -/















/-! ## Shortlex -/









/-
For `tokenLt : FOFormula (parameterCount + 2)`, the two last coordinates are
the compared values.  The resulting shortlex formula has layout

`[token parameters..., omega, leftSequence, rightSequence]`.
-/











































end Constructible.IndexedSequenceZF
end CUAdapterModule51


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.IndexedSequenceLookup -/
section CUAdapterModule52
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Lookup semantics for represented indexed sequences

The access formula checks both that the requested index is below the recorded
length and that the corresponding graph pair is present.  Thus irrelevant
extra graph elements allowed by `Represents` cannot create out-of-range
lookups, and lookup is exactly equivalent to retrieving an entry of the
represented Lean list.
-/


universe u

namespace Constructible.IndexedSequenceZF

open FiniteSequenceZF











end Constructible.IndexedSequenceZF
end CUAdapterModule52


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackTraceStepFormula -/
section CUAdapterModule53
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# One indexed transition of a rudimentary stack trace

The outer assignment layout is

`[U, varTag, appTag, empty, op0, ..., op8, program, trace, index]`.

The formula appends witnesses `token`, `input`, `succ`, and `output`.  It reads
the token and input state at `index`, verifies that `succ` is the finite
ordinal successor of `index`, reads the output state at `succ`, and applies
`stackStepFormula` to the decoded transition.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

/-! ## Fixed coordinates and renamings -/













/-! ## Formula -/



















/-! ## Raw semantics -/





/-! ## Genuine indexed sequence codes -/







end Constructible.Godel.RudimentaryTerm
end CUAdapterModule53


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramEvalFormula -/
section CUAdapterModule54
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A fixed first-order evaluator for postfix rudimentary programs

Evaluation is certified by an internally quantified finite sequence of stack
states.  Both program and trace satisfy the indexed-sequence validity
predicate; their recorded lengths differ by one; the first trace state is the
empty stack; the final state is the singleton result stack; and every program
index satisfies `traceStepFormula`.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open Constructible.IndexedSequenceZF

/-! ## Fixed layout and renamings -/

/-
The free layout is

`[U,varTag,appTag,empty,op0,...,op8,omega,program,result]`.

Thus the three final indices are `13,14,15`.  The evaluator then quantifies
`trace, programLength, traceLength, finalStack`, at indices `16,...,19`.
-/



















/-! ## Formula -/











/-! ## Assignment computations -/

































/-! ## Raw semantic normal form -/



end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule54


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackTraceEndpoints -/
section CUAdapterModule55
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Endpoint semantics of raw formula-certified stack traces

For a genuine typed program, existence of a raw formula chain from the empty
stack code to the singleton output-stack code is exactly successful execution
of that program.  Soundness uses raw-chain decoding and injectivity of both
token and stack-state encodings; completeness encodes the canonical execution
trace of a successful run.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

open FiniteSequenceZF

noncomputable section



end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule55


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramEvalSemantics -/
section CUAdapterModule56
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Semantic correctness of the fixed postfix-program evaluator

The evaluator accepts arbitrary indexed-sequence representations, not only
the canonical graph produced by `sequenceCode`. This ensures correctness when
program codes are quantified over by a first-order formula.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open FiniteSequenceZF
open IndexedSequenceZF











end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule56


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryTokenOrderFormula -/
section CUAdapterModule57
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A formula for the generator-token order

This file internalizes the variable-token branch of
`RudimentaryTerm.codeTokenRel`, where the distinguished generator `U` comes
first and ordinary generators are compared by membership of their Kuratowski
pair in an internal relation graph `r`.

The free-variable layout of `generatorTokenLtFormula` is

`[U, r, zeroTag, leftCode, rightCode]`.

The formula uses two unrestricted witnesses for the decoded generator
payloads.  All structural checks on those witnesses are bounded formulas.
For actual variable tokens, `zeroTag` is instantiated by the empty set, which
is both `varTag` and the third component of the token code.

`RudimentaryStackTokenOrderFormula` combines this branch with operation-token
and mixed-token comparisons to obtain the full token order.
-/


universe u

namespace Constructible.Godel

namespace RudimentaryTerm

noncomputable section

























end


end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule57


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackTokenOrderFormula -/
section CUAdapterModule58
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A first-order formula for the postfix stack-token order

The free-variable layout of `stackTokenLtFormula` is

`[U, r, varTag, appTag, empty, leftCode, rightCode]`.

Two unrestricted witnesses decode the payloads of the two token codes.  The
bounded body is the disjunction of the three possible strict-order branches:

* two variable tokens, ordered by `generatorTokenRel U r`;
* a variable token followed by an operation token;
* two operation tokens, ordered by membership of their finite ordinal codes.

There is deliberately no operation-variable branch.  On genuine
`stackTokenZFCode`s, the formula is exactly `stackTokenRel
(generatorTokenRel U r)`.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

/-! ## Formula -/











/-! ## Exact semantics on genuine token codes -/





end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule58


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramOrderFormula -/
section CUAdapterModule59
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A first-order Shortlex order on postfix stack-program codes

The generic indexed-sequence comparison formula is specialized to the fixed
stack-token formula.  The resulting object-language relation has exactly the
external `stackProgramRel` semantics on genuine program codes.
-/


universe u v

namespace Constructible

/-! ## Mapping lemmas for structural list orders -/





namespace Godel.RudimentaryTerm

noncomputable section

open IndexedSequenceZF

/-! ## The specialized formula -/







end

end Godel.RudimentaryTerm

end Constructible
end CUAdapterModule59


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramOrderAbsolute -/
section CUAdapterModule60
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Absoluteness of the postfix-program order on genuine codes

`stackProgramLtFormula` contains unrestricted witnesses for decoded lengths,
graphs, entries, and token payloads.  Consequently it is not a bounded formula
and no blanket absoluteness theorem applies.  This file supplies constructible
witnesses for genuine program codes and proves the restricted semantics
directly.
-/


open Set

universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open IndexedSequenceZF
open FiniteSequenceZF









/-! ## Component formulas over `LCarrier` -/

local notation "LMem" => Model.lCarrierMem





















/-! ## Token comparison over `LCarrier` -/









/-! ## Program comparison over `LCarrier` -/











end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule60


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackStepAbsolute -/
section CUAdapterModule61
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Absoluteness of one rudimentary stack-machine step

The ambient correctness theorem for `stackStepFormula` quantifies over all
`ZFSet`s.  This file packages its fixed assignment in `LCarrier` and proves
the corresponding correctness theorem when all stack entries are
constructible. The results are stated using both subtype semantics and the
raw-domain semantics `Model.SatisfiesIn L`.
-/


open Set

universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section



















end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule61


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramEvalAbsolute -/
section CUAdapterModule62
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Absoluteness of the fixed postfix-program evaluator

The ambient evaluator accepts arbitrary finite indexed codes.  For the
constructible universe we need more: every unbounded witness used by an
evaluation certificate must itself belong to `L`.  This file proves the
restricted semantics for genuine program codes by projecting restricted
certificates to the ambient universe and, conversely, by encoding the
canonical execution trace of a successful run.
-/


open Set

universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open Constructible.IndexedSequenceZF
open Constructible.FiniteSequenceZF

local notation "LMem" => Model.lCarrierMem





/-! ## One-way projection to the ambient universe -/



















/-! ## Genuine evaluator assignments -/





















/-! ## Constructible canonical traces -/

























































end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule62


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryParameters -/
section CUAdapterModule63
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Fixed parameters for constructible-stage histories

All local history rules share thirteen fixed constructible parameters.  The
remaining four coordinates are `(history, index, stage, relation)`.
-/


universe u

namespace Constructible.Model

noncomputable section























end

end Constructible.Model
end CUAdapterModule63


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryBaseFormula -/
section CUAdapterModule64
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The zero-state clause for constructible-stage histories

In the shared layout `(fixed13, history, index, stage, relation)`, the zero
rule requires all three state coordinates other than the ignored history to
be the empty set.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem





end

end Constructible.Model
end CUAdapterModule64


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.DefinableRelationGraph -/
section CUAdapterModule65
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Constructible graphs of definable relations

A binary relation given by one fixed first-order formula is not merely an
external Lean predicate.  On a constructible domain, Full Separation produces
an actual Kuratowski-pair graph which belongs to `L`.

The separating set is taken from a sufficiently large constructible stage.
This avoids assuming in advance that the ambient product `d x d` itself is
constructible.
-/


universe u

namespace Constructible

namespace Model





end Model

namespace DefinableRelationGraph

/-!
The input formula has layout `(params, x, y)`.  Under the two witnesses in
`graphFormula`, the larger layout is `(params, domain, pair, x, y)`.
-/



















end DefinableRelationGraph

namespace Model









end Model

end Constructible
end CUAdapterModule65


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryEntry -/
section CUAdapterModule66
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Constructible codes for stage-history entries

A stage history records triples `(index, stage, relation)`.  This file gives
the constructible triple code and a four-variable first-order lookup formula
whose semantics is exact in `LCarrier`.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem







/-!
The free-variable layout of `historyEntryFormula` is
`(history, index, stage, relation)`.  The existentially bound last variable
is the encoded triple itself.
-/



















end

end Constructible.Model
end CUAdapterModule66


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryLimitFormula -/
section CUAdapterModule67
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The limit-state clause for constructible-stage histories

At a limit index, both the stage and its coherent order graph are internal
unions of their earlier values.  The formulas here express those two
extensional union clauses using only membership and the verified history-entry
predicate.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-!
All formulas in this file have the outer layout
`(history, index, stage, relation)`.

After binding a candidate member `z`, the union witness layout is
`(history, index, stage, relation, z, earlierIndex, earlierStage,
earlierRelation)`.
-/















end

end Constructible.Model
end CUAdapterModule67


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.CanonicalDefinableRelationGraph -/
section CUAdapterModule68
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Canonical graphs of formula-defined relations

The existential graph construction is sufficient for Separation, but a
transfinite recursion needs a graph uniquely determined by its inputs.  This
file separates directly inside the constructible Cartesian square and keeps
the resulting exact membership specification.
-/


universe u

namespace Constructible.Model

noncomputable section

/-! ## An object-language formula specifying the exact output graph -/

























end

end Constructible.Model
end CUAdapterModule68


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.InitialSegmentOrder -/
section CUAdapterModule69
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Extending a well-order by a final block

This file contains the order-theoretic device used to keep successive
constructible-stage orders coherent.  A carrier is split into an old part
and its complement.  The old part is ordered first, the new part second.
Thus the old part is an initial segment by construction.
-/


universe u

namespace Constructible

noncomputable section















end

end Constructible
end CUAdapterModule69


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryLeastProgramFormula -/
section CUAdapterModule70
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The least-successful-program order on rudimentary values

This file combines the fixed postfix-program evaluator with the fixed
Shortlex program order.  The free-variable layout is

`[U, varTag, appTag, empty, op0, ..., op8, omega, relation, left, right]`.

The first fifteen coordinates are parameters.  The final two coordinates are
the values being compared, so the formula can be passed directly to the
definable-relation graph construction.  Internally it says

`exists p, Eval(p, left) and forall q, Eval(q, right) -> ProgramLt(p, q)`.

When the program order is a well-order and both values have successful
programs, this is equivalent to comparing their least successful programs.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open Constructible.IndexedSequenceZF

/-! ## Fixed layout and assignments -/











/-! ## Renamings -/









/-! ## Formula -/



/-! ## Assignment computations -/







/-! ## Ambient raw semantic normal form -/



end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule70


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryStackProgramOrderRepresented -/
section CUAdapterModule71
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Program order on arbitrary valid indexed representations

The first-order order formula compares the finite sequence represented by a
code.  It must therefore be insensitive to harmless extra graph entries in a
valid code, rather than being correct only for `sequenceCode` itself.
-/


open Set

universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open IndexedSequenceZF
open FiniteSequenceZF

local notation "LMem" => Model.lCarrierMem





/-! ## Constructible witnesses for represented sequences -/



















/-! ## Restricted Shortlex on arbitrary representations -/









end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule71


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryLeastProgramSemantics -/
section CUAdapterModule72
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Semantics of the least-successful-program value order

The formula from `RudimentaryLeastProgramFormula` quantifies over arbitrary
set codes.  Evaluator satisfaction first decodes such a code to a genuine
postfix program; represented-code invariance of the program-order formula then
compares those decoded programs.  This proves that the formula is exactly the
existing `defCarrierStackRel` defined using `leastStackProgram`.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open Constructible.IndexedSequenceZF

/-! ## Assignment compatibility -/



/-! ## Minimality of successful programs -/





/-! ## Exact ambient semantics -/



end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule72


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.MinimalStage -/
section CUAdapterModule73
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Minimal constructible stages

Every constructible set has a least stage at which it occurs.  That stage is
never zero or a limit, hence is a successor.  Its predecessor is the canonical
stage over which the set receives a `DefZF` (equivalently, Gödel-operation)
representation.
-/


open Set

universe u

namespace Constructible

































end Constructible
end CUAdapterModule73


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageOrder -/
section CUAdapterModule74
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# External birth-layer orders for constructible stages

This file decomposes each constructible stage into the disjoint layers of
sets born at earlier ordinals.  A well-order on each layer can then be combined
lexicographically and transported back to the stage carrier.

All orders in this file are external Lean relations.  No claim is made here
that their graphs are internally represented `ZFSet`s or belong to `L`.
-/


open Set

universe u v

namespace Constructible

/-! ## Birth layers -/





namespace BornAt













end BornAt





/-! ## The local least-term order -/





/-! ## Decomposing a stage by birth ordinal -/

















/-! ## Lexicographically combining external layer orders -/











end Constructible
end CUAdapterModule74


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.CanonicalStageOrder -/
section CUAdapterModule75
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Canonical external orders on constructible stages

The order on a birth layer must use the already constructed order on the
preceding stage, rather than an unrelated application of external Choice.
This file performs that well-founded recursion on the birth ordinal.

The resulting relations are still external Lean predicates.  Their
Kuratowski-pair graphs must subsequently be shown constructible; no such
internalization claim is made here.
-/


open Set

universe u

namespace Constructible

/-! ## Adding the distinguished stage generator -/







/-! ## Simultaneous stage/layer recursion -/













end Constructible
end CUAdapterModule75


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryGeneratorInternalOrder -/
section CUAdapterModule76
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Generator orders from internally represented well-orders

An internal relation graph on a constructible set `U` orders
`Model.InternalCarrier U`, while rudimentary programs use
`ZFCarrier U.1` as their ordinary generator type.  These two carriers are
canonically equivalent.  This file transports the represented well-order
across that equivalence, adds the distinguished `none` generator at the
front, and finally lifts the order to postfix stack programs by Shortlex.
-/


universe u

namespace Constructible

namespace Godel

namespace RudimentaryTerm

noncomputable section

















end

end RudimentaryTerm

end Godel

end Constructible
end CUAdapterModule76


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentarySuccessfulProgramOrder -/
section CUAdapterModule77
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Ordering definable values by successful stack programs

This module gives a formula-independent presentation of the canonical order
on one Gödel-definability step. A value `x` precedes `y` when some program
evaluating to `x` precedes every program evaluating to `y`.  Once the
generator relation is a well-order, this is exactly the existing order by
least successful programs, `defCarrierStackRel`.
-/


universe u

namespace Constructible.Godel

namespace RudimentaryTerm

noncomputable section











end

end RudimentaryTerm

end Constructible.Godel
end CUAdapterModule77


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryLeastProgramAbsolute -/
section CUAdapterModule78
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Absoluteness of the least-successful-program value order

The combined least-program formula has unbounded program-code quantifiers.
This file proves its exact semantics in `Model.LCarrier`.  Arbitrary internal
codes are projected to the ambient evaluator and decoded; canonical codes
supply the converse witnesses.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

open Constructible.IndexedSequenceZF

local notation "LMem" => Model.lCarrierMem

/-! ## Constructible assignments -/













/-! ## Constructible values of the definability step -/







/-! ## Exact restricted semantics -/





end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule78


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageInternalOrder -/
section CUAdapterModule79
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# From internally represented stage orders to Choice

Every constructible set is contained in some level `L_alpha`.  Consequently,
it is enough to construct, for every level, a well-order whose Kuratowski-pair
graph is itself a member of `L`.  This file proves that reduction and states
the exact internalization obligation for the external birth-layer order from
`StageOrder`.
-/


open Set

universe u

namespace Constructible

namespace Model



















/-! ## Alternative conditional birth-layer route

This section gives a conditional reduction through an externally specified
birth-layer order. The model theorem in `StageHistoryGraphSystem.lean` is
independent of this interface and constructs coherent internal graphs through
stage histories.
-/











end Model

end Constructible
end CUAdapterModule79


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentarySuccessorInternalOrder -/
section CUAdapterModule80
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internally represented well-orders of successor stages

Assume an actual constructible graph internally well-orders `L_alpha`.
The fixed least-successful-program formula then well-orders
`L_(alpha+1) = Def(L_alpha)`.  Full Separation turns that formula-defined
relation into an actual Kuratowski graph belonging to `L`.
-/


universe u

namespace Constructible

namespace Model

noncomputable section



















end

end Model

end Constructible
end CUAdapterModule80


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentarySuccessorExtensionOrder -/
section CUAdapterModule81
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Coherent internally represented successor-stage orders

The raw least-program order need not extend the order on the previous stage.
For limit unions we instead put the old stage first, preserving its given
relation, and order only the genuinely new values by least successful
programs.  The old stage is therefore an initial segment by construction.
-/


universe u

namespace Constructible

namespace Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-! ## The fixed extension formula -/

















/-! ## The corresponding external block order -/

















/-! ## Formula semantics and internalization -/













end

end Model

end Constructible
end CUAdapterModule81


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.CanonicalSuccessorOrder -/
section CUAdapterModule82
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The canonical coherent successor-stage order

The successor extension formula determines an exact graph by Separation in
the constructible Cartesian square.  Unlike an existential graph witness,
this graph is a genuine function of the preceding stage and relation, which
is the form used by the transfinite recursion.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

















end

end Constructible.Model
end CUAdapterModule82


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.RudimentaryDefOutputFormula -/
section CUAdapterModule83
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A first-order output formula for one Gödel definability step

The fixed stack evaluator recognizes the rudimentary closure of `U`.  Adding
the bounded requirement that the output be a subset of `U` therefore gives a
single first-order definition of `godelDef U`.  This file packages that
definition with an exact `LCarrier` semantics and the unique-output interface
needed by function-form Replacement.
-/


universe u

namespace Constructible.Godel.RudimentaryTerm

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-! ## Successful programs land in the rudimentary closure -/







/-! ## The fixed output formula -/

/-
The outer free-variable layout is

`[U,varTag,appTag,empty,op0,...,op8,omega,nextU]`.

After universally binding `result` and existentially binding `program`, the
evaluator expects `program` before `result`.  The following renaming swaps
those two final coordinates and skips `nextU`.
-/













/-! ## Exactness and uniqueness -/









end

end Constructible.Godel.RudimentaryTerm
end CUAdapterModule83


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.SuccessorStageStateFormula -/
section CUAdapterModule84
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A deterministic first-order successor step for stage/order states

A recursion state consists of a constructible domain `U` and a constructible
relation graph `oldRelation`.  Its successor consists of `nextU = godelDef U`
and the canonical graph selected by the coherent successor-order formula on
`nextU`.  Both outputs are specified by one fixed first-order formula.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-! ## Formula and assignments -/

/-
The combined layout is

`[U,varTag,appTag,empty,op0,...,op8,omega,oldRelation,nextU,nextRelation]`.

The `godelDef` output formula omits coordinates `oldRelation` and
`nextRelation`; its final output coordinate is therefore sent to `nextU`.
-/











/-! ## Exact semantics -/





/-! ## Functionality and existence -/







end

end Constructible.Model
end CUAdapterModule84


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistorySuccessorFormula -/
section CUAdapterModule85
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The successor-state clause for constructible-stage histories

The outer layout is `(fixed13, history, index, stage, relation)`.  Three
existential witnesses append `(predecessorIndex, predecessorStage,
predecessorRelation)`.  The existing deterministic successor-state formula
is then renamed into this combined context.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem





















































end

end Constructible.Model
end CUAdapterModule85


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryFunctionality -/
section CUAdapterModule86
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Functionality of stage-history lookup

A stage history is functional at an index when it contains exactly one pair
of stage and relation coordinates at that index.  The formula in this file
expresses that property entirely in the first-order membership language.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-!
The free-variable layout is `(history, index)`.  The first two existential
variables are `(stage, relation)`.  Inside the two universal quantifiers the
layout is

`(history, index, stage, relation, otherStage, otherRelation)`.
-/















end

end Constructible.Model
end CUAdapterModule86


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.ValidStageHistoryFormula -/
section CUAdapterModule87
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# A fixed validity formula for constructible-stage histories

The local rule combines the zero, successor, and nonzero-limit clauses in the
shared seventeen-coordinate layout

`(fixed13, history, index, stage, relation)`.

The global validity formula has layout `(fixed13, history, bound)`.  It says
that every index at most `bound` has exactly one history entry, and that its
stage and relation coordinates obey the appropriate local rule.  As in the
indexed-sequence validity predicate, irrelevant extra members of the history
set are permitted; every lookup uses only the total functional part below the
stated bound.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-! ## The unified local rule -/





























/-! ## Total functional validity through a bound -/













































end

end Constructible.Model
end CUAdapterModule87


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryOrdinal -/
section CUAdapterModule88
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Constructible ordinal indices for stage histories

Every ambient ordinal has a canonical von Neumann code in `L`.  Packaging
that code once keeps the history and Replacement interfaces on `LCarrier`.
-/


universe u

namespace Constructible.Model

noncomputable section



















end

end Constructible.Model
end CUAdapterModule88


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageStateAtFormula -/
section CUAdapterModule89
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Fixed output formulas for constructible-stage recursion

The formulas in this file hide a valid history witness and expose the forms
needed by Replacement.  Their thirteen leading coordinates are always the
fixed evaluator parameters.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

/-! ## A stage/relation state at one index -/































/-! ## A relation-only output for Replacement -/





















/-! ## A canonical triple output for Replacement -/



























end

end Constructible.Model
end CUAdapterModule89


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryOperations -/
section CUAdapterModule90
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal operations on constructible stage histories

A history is an actual member of `L`, not an external Lean set.  This file
constructs the internal operation which adjoins one canonical triple and
records its exact lookup behavior.
-/


universe u

namespace Constructible.Model

noncomputable section















end

end Constructible.Model
end CUAdapterModule90


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryReplacement -/
section CUAdapterModule91
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal replacement families for constructible-stage recursion

Assuming that every earlier ordinal index has a unique stage/relation state,
the fixed formulas from `StageStateAtFormula` turn the earlier history entries
and relation graphs into actual members of `L` by Replacement.
-/


universe u

namespace Constructible.Model

noncomputable section

local notation "LMem" => Model.lCarrierMem

























end

end Constructible.Model
end CUAdapterModule91


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageStateUniqueness -/
section CUAdapterModule92
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Uniqueness of ordinal-indexed stage states

The local history rule is deterministic on canonical ordinal indices.  This
file first normalizes the zero, successor, and limit cases, then uses ordinal
induction to compare states coming from different valid internal histories.
-/


universe u

namespace Constructible.Model

noncomputable section



























end

end Constructible.Model
end CUAdapterModule92


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryRecursion -/
section CUAdapterModule93
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Internal transfinite recursion of constructible-stage histories

At every ordinal this file constructs an actual `LCarrier` history together
with its top relation.  The history is valid through the canonical ordinal
index, and its top stage coordinate is exactly `stageLCarrier ordinal`.
-/


universe u

namespace Constructible.Model

noncomputable section











































end

end Constructible.Model
end CUAdapterModule93


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.CoherentLimitOrder -/
section CUAdapterModule94
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Coherent unions of internally represented stage orders

At a limit stage, a union of arbitrary external well-orders is not enough.
This file records the exact coherence and initial-segment hypotheses under
which the union relation well-orders the limit carrier.  If the family of
graphs is itself represented by a constructible set, its internal union is
then the required graph in `L`.
-/


open Set

universe u

namespace Constructible.Model

noncomputable section















/-! ## Internalizing the union graph -/







/-! ## Retaining coherence after the limit step -/







end

end Constructible.Model
end CUAdapterModule94


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageZeroInternalOrder -/
section CUAdapterModule95
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The internally represented order on the zero constructible stage

The carrier of `L_0` is empty, so the empty constructible set represents its
unique strict well-order.
-/


universe u

namespace Constructible.Model



end Constructible.Model
end CUAdapterModule95


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.CoherentStageGraphExtension -/
section CUAdapterModule96
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Adjoining one graph to a coherent stage system

Successor and limit constructions both produce a graph at one new ordinal,
together with support, agreement, and initial-segment facts relative to all
earlier stages.  This file packages that common interface and proves that
adjoining such a graph preserves the complete coherent-system invariant.
-/


open Set

universe u

namespace Constructible.Model

noncomputable section



















/-! ## The zero and successor extensions -/















end

end Constructible.Model
end CUAdapterModule96


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryCoherence -/
section CUAdapterModule97
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# Coherence of the internally recursive stage graphs

The relation coordinate of `stageHistoryData` is now assembled into a graph
system.  Successors use the canonical extension theorem and limits use the
internally represented relation family constructed by Replacement.
-/


universe u

namespace Constructible.Model

noncomputable section













end

end Constructible.Model
end CUAdapterModule97


/- Original module: ConstructibleUniverse.SetTheory.ZFC.Constructible.StageHistoryGraphSystem -/
section CUAdapterModule98
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/

/-!
# The coherent graph system generated by stage histories

The local extension theorem is iterated over all ordinals.  At a limit bound,
each required pair of graphs already occurs together in the coherent system
through the successor of the later index.
-/


open Set

universe u

namespace Constructible.Model

noncomputable section













end

end Constructible.Model
end CUAdapterModule98



/-! # Bridge to the existing Prove2Me constructible universe -/




end GCHSource_Work_ConstructibleGCH_ReuseBase

/- Source module: Solutions.Work_CUGCH_CondensationReflection -/
section GCHSource_Work_CUGCH_CondensationReflection
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Cofinal reflection levels for condensation

A condensation argument needs an ambient level at which the fixed internal
definition of the constructible hierarchy is correct.  This is separate from
the later requirement that a Skolem hull be elementary for *all* formulas.

The single formula below contains both the `V = L` core and, as a syntactic
subformula, the assertion that a stage exists at a supplied index.  Applying
the existing reflection construction to that formula gives arbitrarily high
limit levels at which both relevant subformulas are absolute to `L`.
-/

section

universe u

namespace Constructible

open Set

namespace Model

noncomputable section

local notation "LMem" => lCarrierMem























/-- At a condensation reflection level, the fixed `V = L` core has its
intended canonical assignment. -/
private theorem satisfiesIn_vEqualsLCore_of_condensationReflectionLevel
    {theta : Ordinal.{u}} (htheta : IsCondensationReflectionLevel theta) :
    SatisfiesIn (LStageZF theta : Set ZFSet.{u}) vEqualsLCoreFormula
      (fun i => (stageHistoryFixedParameters.{u} i).1) := by
  apply (satisfiesIn_stage_iff_L_of_closes vEqualsLCoreFormula theta
    htheta.2.2.1 (fun i => (stageHistoryFixedParameters.{u} i).1)
    htheta.2.1).mpr
  apply (satisfies_lCarrier_iff_satisfiesIn_L vEqualsLCoreFormula
    (stageHistoryFixedParameters.{u})).mp
  exact (satisfies_vEqualsLCoreFormula
    (stageHistoryFixedParameters.{u})).mpr rfl

/-- The stage-at-index subformula itself is absolute between a condensation
reflection level and the full constructible universe. -/
private theorem satisfiesIn_internalLStageAt_iff_L_of_condensationReflectionLevel
    {theta : Ordinal.{u}} (htheta : IsCondensationReflectionLevel theta)
    (s : Tuple ZFSet.{u} 15) (hs : ∀ i, s i ∈ LStageZF theta) :
    SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        internalLStageAtFormula s ↔
      SatisfiesIn L internalLStageAtFormula s := by
  exact satisfiesIn_stage_iff_L_of_closes internalLStageAtFormula theta
    htheta.2.2.2.1 s hs

/-- Every ordinal index belonging to a condensation reflection level has an
internally witnessed constructible stage in that same level. -/
private theorem exists_internalLStageIn_condensationReflectionLevel
    {theta : Ordinal.{u}} (htheta : IsCondensationReflectionLevel theta)
    (ordinal : Ordinal.{u}) (hordinal : ordinal.toZFSet ∈ LStageZF theta) :
    ∃ stage : ZFSet.{u}, stage ∈ LStageZF theta ∧
      SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        internalLStageAtFormula
        (snoc
          (snoc (fun i => (stageHistoryFixedParameters.{u} i).1)
            ordinal.toZFSet)
          stage) := by
  let indexL : LCarrier.{u} := ordinalLCarrier ordinal
  let stageL := stageLCarrier ordinal
  have hstageL :
      FOFormula.Satisfies LMem internalLStageAtFormula
        (internalLStageAtLAssignment indexL stageL) := by
    apply (satisfies_internalLStageAtFormula indexL stageL).mpr
    change ∃ relation : LCarrier.{u},
      StageStateAt (ordinalLCarrier ordinal) (stageLCarrier ordinal) relation
    exact exists_stageStateAt_ordinal ordinal
  have hstageRaw :
      SatisfiesIn L internalLStageAtFormula
        (snoc
          (snoc (fun i => (stageHistoryFixedParameters.{u} i).1)
            ordinal.toZFSet)
          (LStageZF ordinal)) := by
    have hbridge := satisfies_lCarrier_iff_satisfiesIn_L
      internalLStageAtFormula (internalLStageAtLAssignment indexL stageL)
    have hraw := hbridge.mp hstageL
    convert hraw using 1
    funext i
    refine Fin.lastCases ?_ (fun i13 => ?_) i
    · change LStageZF ordinal = (stageLCarrier ordinal).1
      rfl
    · refine Fin.lastCases ?_ (fun j => ?_) i13
      · change ordinal.toZFSet = (ordinalLCarrier ordinal).1
        rfl
      · simp [internalLStageAtLAssignment, indexL, stageL]
  have hexL :
      SatisfiesIn L (.ex internalLStageAtFormula)
        (snoc (fun i => (stageHistoryFixedParameters.{u} i).1)
          ordinal.toZFSet) := by
    exact ⟨LStageZF ordinal, LStageZF_mem_L ordinal, hstageRaw⟩
  have hparams : ∀ i,
      snoc (fun i => (stageHistoryFixedParameters.{u} i).1)
          ordinal.toZFSet i ∈ LStageZF theta := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [snoc_last] using hordinal
    · simpa only [snoc_castSucc] using htheta.2.1 j
  have hexStage :=
    (satisfiesIn_stage_iff_L_of_closes
      (.ex internalLStageAtFormula) theta htheta.2.2.2
      (snoc (fun i => (stageHistoryFixedParameters i).1)
        ordinal.toZFSet) hparams).mpr hexL
  exact hexStage

end

end Model

end Constructible

end
end GCHSource_Work_CUGCH_CondensationReflection

/- Source module: Solutions.Work_CUGCH_FiniteFragmentElementarity -/
section GCHSource_Work_CUGCH_FiniteFragmentElementarity
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Elementarity for a finite formula fragment

This file isolates the Tarski--Vaught argument needed by the later Skolem-hull
and condensation construction.  For one fixed formula, `ClosesWithin` asks a
smaller carrier to contain witnesses for every existential subformula, with
parameters from the smaller carrier.  This finite closure condition is enough
to make satisfaction of the formula absolute between the two carriers.

Unlike a full elementary-substructure predicate, this construction does not
quantify over or encode all first-order formulas.  That distinction matters
for the cardinality-controlled hull used in the proof of GCH in `L`.
-/

section

open Set

universe u

namespace Constructible

section ZFC







/-! ## The extensionality fragment -/





/--
Closure under the single distinguishing-member formula makes membership on
`small` extensional, provided `big` is transitive.  This is the exact
extensionality input required for the Mostowski collapse of a finite-fragment
Skolem hull.
-/
private theorem restricted_extensionality_of_closesWithin
    {small big : Set ZFSet.{u}}
    (hsubset : small ⊆ big)
    (htrans : forall x : ZFSet.{u}, x ∈ big ->
      forall z : ZFSet.{u}, z ∈ x -> z ∈ big)
    (hclose : ClosesWithin small big distinguishingMemberFormula)
    {x y : ZFSet.{u}} (hx : x ∈ small) (hy : y ∈ small)
    (hsame : forall z : ZFSet.{u}, z ∈ small -> (z ∈ x <-> z ∈ y)) :
    x = y := by
  by_contra hxy
  have hdifference :
      exists z : ZFSet.{u}, (z ∈ x /\ z ∉ y) \/ (z ∈ y /\ z ∉ x) := by
    by_contra hnone
    apply hxy
    apply ZFSet.ext
    intro z
    by_contra hnotIff
    apply hnone
    by_cases hzx : z ∈ x
    · exact ⟨z, Or.inl ⟨hzx, fun hzy => hnotIff (iff_of_true hzx hzy)⟩⟩
    · have hzy : z ∈ y := by
        by_contra hzy
        exact hnotIff (iff_of_false hzx hzy)
      exact ⟨z, Or.inr ⟨hzy, hzx⟩⟩
  rcases hdifference with ⟨z, hdiff⟩
  have hzBig : z ∈ big := by
    rcases hdiff with hleft | hright
    · exact htrans x (hsubset hx) z hleft.1
    · exact htrans y (hsubset hy) z hright.1
  have hbigExists :
      Model.SatisfiesIn big distinguishingMemberFormula ![x, y] := by
    rw [satisfiesIn_distinguishingMemberFormula]
    exact ⟨z, hzBig, hdiff⟩
  have hparams : forall i, ![x, y] i ∈ small := by
    intro i
    fin_cases i <;> assumption
  rcases hclose.2 ![x, y] hparams hbigExists with
    ⟨w, hwSmall, hwFormula⟩
  have hwdiff : (w ∈ x /\ w ∉ y) \/ (w ∈ y /\ w ∉ x) := by
    classical
    simp only [Model.SatisfiesIn,
      FOFormula.disj, snoc_last, snoc_castSucc,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hwFormula
    tauto
  rcases hwdiff with hleft | hright
  · exact hleft.2 ((hsame w hwSmall).mp hleft.1)
  · exact hright.2 ((hsame w hwSmall).mpr hright.1)

end ZFC

end Constructible

end
end GCHSource_Work_CUGCH_FiniteFragmentElementarity

/- Source module: Solutions.Work_CUGCH_FiniteFragmentSkolemHull -/
section GCHSource_Work_CUGCH_FiniteFragmentSkolemHull
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/







/-!
# Full elementarity and internally represented omega unions

The first part of this file upgrades the one-formula Tarski--Vaught interface
from `FiniteFragmentElementarity` to an external quantification over every
first-order formula.  This is the elementarity notion required by a genuine
Mostowski condensation theorem; closure under one fixed finite fragment is
not substituted for full elementarity.

The second part isolates the internal set construction used by a Skolem-hull
argument.  If one fixed first-order formula uniformly defines an omega-indexed
family of constructible sets, Replacement produces an actual member of `L`
whose members are precisely that family.  Its union is therefore an actual
`ZFSet` in `L`, rather than an external `Set ZFSet`.

This file deliberately does not assert that the full Skolem iteration has
already been constructed.  The implication from closure under all
rudimentary relation sets to elementarity is useful as a semantic comparison,
but that closure predicate is too strong for a cardinal-controlled hull:
nullary singleton relations force the smaller carrier to contain all of `U`.
Consequently a genuine Skolem construction must enumerate only the compiled
relations of first-order formulas; it must not iterate the unrestricted
predicate below.
-/

section

open Set

universe u

namespace Constructible

section ZFC

/-! ## Full Tarski--Vaught closure -/







/-- If satisfaction of every formula is absolute, then `small` contains the
required Tarski--Vaught witnesses for every existential subformula. -/
private theorem closesWithinAll_of_satisfactionAbsolute
    {small big : Set ZFSet.{u}}
    (habsolute : SatisfactionAbsolute small big) :
    ClosesWithinAll small big := by
  intro n phi
  induction phi with
  | mem i j => trivial
  | eq i j => trivial
  | neg phi ih => exact ih
  | conj phi psi ihPhi ihPsi => exact ⟨ihPhi, ihPsi⟩
  | ex phi ih =>
      refine ⟨ih, ?_⟩
      intro s hs hbig
      have hsmall : Model.SatisfiesIn small (.ex phi) s :=
        (habsolute (.ex phi) s hs).mpr hbig
      rcases hsmall with ⟨x, hxSmall, hxFormula⟩
      refine ⟨x, hxSmall, ?_⟩
      apply (habsolute phi (snoc s x) ?_).mp hxFormula
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxSmall
      · simpa using hs j



/-- Full witness closure supplies the extensionality needed for a Mostowski
collapse whenever the ambient carrier is transitive. -/
private theorem restricted_extensionality_of_closesWithinAll
    {small big : Set ZFSet.{u}}
    (hsubset : small ⊆ big)
    (htrans : forall x : ZFSet.{u}, x ∈ big ->
      forall z : ZFSet.{u}, z ∈ x -> z ∈ big)
    (hclose : ClosesWithinAll small big)
    {x y : ZFSet.{u}} (hx : x ∈ small) (hy : y ∈ small)
    (hsame : forall z : ZFSet.{u}, z ∈ small -> (z ∈ x <-> z ∈ y)) :
    x = y :=
  restricted_extensionality_of_closesWithin hsubset htrans
    (hclose distinguishingMemberFormula) hx hy hsame

/-! ## Full formula closure through rudimentary relation sets -/







/-! ## A uniform omega-indexed Replacement interface -/

namespace Model

open FiniteSequenceZF

local notation "LMem" => lCarrierMem























end Model

end ZFC

end Constructible

end
end GCHSource_Work_CUGCH_FiniteFragmentSkolemHull

/- Source module: Solutions.Work_CUGCH_MostowskiCollapse -/
section GCHSource_Work_CUGCH_MostowskiCollapse
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/



/-!
# Mostowski collapse for set-sized membership structures

This file develops the external collapse of membership restricted to a
`ZFSet`.  The recursion is along genuine well-founded membership, while each
recursive image is again packaged as a `ZFSet`.
-/

section

universe u

namespace Constructible.MostowskiCollapse

noncomputable section









/-- The range of the collapse is transitive, independently of
extensionality of the restricted structure. -/
private theorem range_isTransitive (domain : ZFSet.{u}) :
    (range domain).IsTransitive := by
  intro z hz w hw
  rcases mem_range_iff.mp hz with ⟨x, hxdomain, rfl⟩
  rcases mem_collapse_iff.mp hw with
    ⟨y, _hyx, hydomain, hvalue⟩
  exact mem_range_iff.mpr ⟨y, hydomain, hvalue⟩



























end

end Constructible.MostowskiCollapse

end
end GCHSource_Work_CUGCH_MostowskiCollapse

/- Source module: Solutions.Work_CUGCH_MostowskiElementarity -/
section GCHSource_Work_CUGCH_MostowskiElementarity
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Satisfaction through the Mostowski collapse

The Mostowski collapse is not used only as an extensional membership
isomorphism here.  This file proves, by induction on the complete independent
syntax `FOFormula`, that the collapse preserves satisfaction of every formula.
Consequently a fully elementary set-sized hull and its transitive collapse
have exactly the same first-order theory with corresponding parameters.
-/

section

universe u

namespace Constructible.MostowskiCollapse

noncomputable section

private theorem equivRange_comp_snoc
    {domain : ZFSet.{u}} (hextensional : IsExtensional domain)
    {n : Nat}
    (s : Tuple {x : ZFSet.{u} // x ∈ domain} n)
    (x : {x : ZFSet.{u} // x ∈ domain}) :
    (fun i => equivRange hextensional (snoc s x i)) =
      snoc (fun i => equivRange hextensional (s i))
        (equivRange hextensional x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [snoc_last]
  · simp only [snoc_castSucc]

/-- The Mostowski equivalence preserves satisfaction of every first-order
formula, not merely atomic membership. -/
private theorem satisfies_equivRange_iff
    {domain : ZFSet.{u}} (hextensional : IsExtensional domain)
    {n : Nat} (phi : FOFormula n)
    (s : Tuple {x : ZFSet.{u} // x ∈ domain} n) :
    FOFormula.Satisfies
        (fun x y : {x : ZFSet.{u} // x ∈ domain} => x.1 ∈ y.1)
        phi s ↔
      FOFormula.Satisfies
        (fun x y : {x : ZFSet.{u} // x ∈ range domain} => x.1 ∈ y.1)
        phi (fun i => equivRange hextensional (s i)) := by
  induction phi with
  | mem i j =>
      exact (equivRange_mem_iff hextensional (s i) (s j)).symm
  | eq i j =>
      constructor
      · intro h
        exact congrArg (equivRange hextensional) h
      · intro h
        exact (equivRange hextensional).injective h
  | neg phi ih =>
      exact not_congr (ih s)
  | conj phi psi ihPhi ihPsi =>
      exact and_congr (ihPhi s) (ihPsi s)
  | ex phi ih =>
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨equivRange hextensional x, ?_⟩
        have hmapped := (ih (snoc s x)).mp hx
        simpa only [equivRange_comp_snoc] using hmapped
      · rintro ⟨z, hz⟩
        let x := (equivRange hextensional).symm z
        refine ⟨x, ?_⟩
        apply (ih (snoc s x)).mpr
        have hmapX : equivRange hextensional x = z := by
          exact (equivRange hextensional).apply_symm_apply z
        simpa only [equivRange_comp_snoc, hmapX] using hz

/-- Raw-value form of `satisfies_equivRange_iff`.  The tuple on the right is
obtained by applying the collapse to every entry of the tuple on the left. -/
private theorem satisfiesIn_collapse_iff
    {domain : ZFSet.{u}} (hextensional : IsExtensional domain)
    {n : Nat} (phi : FOFormula n)
    (s : Tuple {x : ZFSet.{u} // x ∈ domain} n) :
    Model.SatisfiesIn (domain : Set ZFSet.{u}) phi
        (fun i => (s i).1) ↔
      Model.SatisfiesIn (range domain : Set ZFSet.{u}) phi
        (fun i => collapse domain (s i).1) := by
  have hdomain := Model.satisfies_subtype_iff_satisfiesIn
    (domain : Set ZFSet.{u}) phi s
  let mapped : Tuple {z : ZFSet.{u} // z ∈ range domain} n :=
    fun i => equivRange hextensional (s i)
  have hrange := Model.satisfies_subtype_iff_satisfiesIn
    (range domain : Set ZFSet.{u}) phi mapped
  have hisomorphism := satisfies_equivRange_iff hextensional phi s
  constructor
  · intro h
    have hsource := hdomain.mpr h
    have htarget := hisomorphism.mp hsource
    have hraw := hrange.mp htarget
    simpa only [mapped, equivRange_apply] using hraw
  · intro h
    apply hdomain.mp
    apply hisomorphism.mpr
    apply hrange.mpr
    simpa only [mapped, equivRange_apply] using h



end

end Constructible.MostowskiCollapse

end
end GCHSource_Work_CUGCH_MostowskiElementarity

/- Source module: Solutions.Work_CUGCH_DefZFCollapse -/
section GCHSource_Work_CUGCH_DefZFCollapse
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Definability and the Mostowski collapse

This file proves the successor-step compatibility needed by constructible
condensation.  If a set-sized membership structure is fully elementary in a
transitive ambient set, then its Mostowski collapse commutes with `DefZF` on
every argument for which both the argument and its definable powerset belong
to the small structure.

The finite tuple of parameters occurring in the definition of a subset is
not assumed to lie in the small structure.  Instead it is bound in one
first-order formula.  Full elementarity pulls witnesses into the small
structure, after which invariance of satisfaction under the collapse applies.
-/

section

open Set

universe u

namespace Constructible

noncomputable section

namespace Model











/-- Relativizing every quantifier to `a` inside a class `M` is satisfaction
over the external intersection `M ∩ a`. -/
private theorem satisfiesIn_toFO_relativize_iff (M : Set ZFSet.{u})
    (a : ZFSet.{u}) {n : Nat} (phi : FOFormula n)
    (s : Tuple ZFSet.{u} n) :
    SatisfiesIn M (Delta0Formula.relativize phi).toFO
        (tupleCons a s) <->
      SatisfiesIn (M ∩ (a : Set ZFSet.{u})) phi s := by
  induction phi with
  | mem i j => rfl
  | eq i j => rfl
  | neg phi ih =>
      simpa [Delta0Formula.relativize, Delta0Formula.toFO] using
        not_congr (ih s)
  | conj phi psi ihPhi ihPsi =>
      simpa [Delta0Formula.relativize, Delta0Formula.toFO] using
        and_congr (ihPhi s) (ihPsi s)
  | ex phi ih =>
      simp only [Delta0Formula.relativize, Delta0Formula.toFO,
        FOFormula.boundedEx, SatisfiesIn, snoc_tupleCons, ih,
        tupleCons_zero, snoc_last, snoc_castSucc]
      constructor
      · rintro ⟨x, hxM, hxa, hx⟩
        exact ⟨x, ⟨hxM, hxa⟩, hx⟩
      · rintro ⟨x, ⟨hxM, hxa⟩, hx⟩
        exact ⟨x, hxM, hxa, hx⟩

/-- In a transitive ambient set containing `a`, the intersection in the
previous theorem is exactly the genuine carrier of `a`. -/
private theorem satisfiesIn_toFO_relativize_of_isTransitive
    {M a : ZFSet.{u}} (hM : M.IsTransitive) (ha : a ∈ M)
    {n : Nat} (phi : FOFormula n) (s : Tuple (ZFCarrier a) n) :
    SatisfiesIn (M : Set ZFSet.{u})
        (Delta0Formula.relativize phi).toFO
        (tupleCons a (Delta0Formula.val s)) <->
      FOFormula.Satisfies (zfCarrierMem a) phi s := by
  rw [satisfiesIn_toFO_relativize_iff]
  have hinter : (M : Set ZFSet.{u}) ∩ (a : Set ZFSet.{u}) =
      (a : Set ZFSet.{u}) := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hxa
      exact ⟨hM.mem_trans hxa ha, hxa⟩
  rw [hinter]
  exact (satisfies_subtype_iff_satisfiesIn
    (a : Set ZFSet.{u}) phi s).symm

end Model

/-! ## One formula saying that a set is a definable section -/



private theorem sectionRelativizeRename_assignment {n : Nat}
    (a y x : ZFSet.{u}) (s : Tuple ZFSet.{u} n) :
    (fun i =>
      snoc (tupleCons a (tupleCons y s)) x
        (sectionRelativizeRename i)) =
      tupleCons a (snoc s x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sectionRelativizeRename]
  · simp [sectionRelativizeRename]



/-- Exact semantics of `subsetDefinitionFormula` in a transitive ambient
set. -/
private theorem satisfiesIn_subsetDefinitionFormula_iff
    {M a y : ZFSet.{u}} (hM : M.IsTransitive) (ha : a ∈ M)
    {n : Nat} (phi : FOFormula (n + 1))
    (s : Tuple (ZFCarrier a) n) :
    Model.SatisfiesIn (M : Set ZFSet.{u})
        (subsetDefinitionFormula phi)
        (tupleCons a (tupleCons y (Delta0Formula.val s))) <->
      ∀ x : ZFCarrier a,
        x.1 ∈ y <->
          FOFormula.Satisfies (zfCarrierMem a) phi (snoc s x) := by
  classical
  simp only [subsetDefinitionFormula, Model.satisfiesIn_boundedAll_iff,
    Model.satisfiesIn_biimp_iff, Model.SatisfiesIn,
    snoc_last, snoc_castSucc, tupleCons_zero,
    Model.satisfiesIn_rename, sectionRelativizeRename_assignment]
  constructor
  · intro h x
    have hxM : x.1 ∈ M := hM.mem_trans x.2 ha
    have hx := h x.1 hxM x.2
    change x.1 ∈ y <->
      Model.SatisfiesIn (M : Set ZFSet.{u})
        (Delta0Formula.relativize phi).toFO
        (tupleCons a (snoc (Delta0Formula.val s) x.1)) at hx
    have hrel := Model.satisfiesIn_toFO_relativize_of_isTransitive
      hM ha phi (snoc s x)
    have hrel' :
        Model.SatisfiesIn (M : Set ZFSet.{u})
          (Delta0Formula.relativize phi).toFO
          (tupleCons a (snoc (Delta0Formula.val s) x.1)) <->
        FOFormula.Satisfies (zfCarrierMem a) phi (snoc s x) := by
      simpa only [Delta0Formula.val_snoc] using hrel
    exact hx.trans hrel'
  · intro h x hxM hxa
    let xa : ZFCarrier a := ⟨x, hxa⟩
    change x ∈ y <->
      Model.SatisfiesIn (M : Set ZFSet.{u})
        (Delta0Formula.relativize phi).toFO
        (tupleCons a (snoc (Delta0Formula.val s) x))
    have hrel := Model.satisfiesIn_toFO_relativize_of_isTransitive
      hM ha phi (snoc s xa)
    have hrel' :
        Model.SatisfiesIn (M : Set ZFSet.{u})
          (Delta0Formula.relativize phi).toFO
          (tupleCons a (snoc (Delta0Formula.val s) x)) <->
        FOFormula.Satisfies (zfCarrierMem a) phi (snoc s xa) := by
      simpa only [xa, Delta0Formula.val_snoc] using hrel
    exact (h xa).trans hrel'.symm

/-! ## Binding all finite parameters in one object-language formula -/



private theorem tuple_snoc_eta {A : Type u} {n : Nat}
    (s : Tuple A (n + 1)) :
    snoc (fun i => s i.castSucc) (s (Fin.last n)) = s := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Semantics of binding a finite tail of parameters. -/
private theorem satisfiesIn_boundedExistsTail_iff
    (M : Set ZFSet.{u}) (a y : ZFSet.{u}) {n : Nat}
    (phi : FOFormula (n + 2)) :
    Model.SatisfiesIn M (boundedExistsTail n phi) ![a, y] <->
      ∃ s : Tuple ZFSet.{u} n,
        (∀ i, s i ∈ M ∧ s i ∈ a) ∧
        Model.SatisfiesIn M phi
          (tupleCons a (tupleCons y s)) := by
  induction n with
  | zero =>
      rw [boundedExistsTail]
      constructor
      · intro h
        refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
        · intro i
          exact Fin.elim0 i
        · convert h using 1
          funext i
          fin_cases i <;> rfl
      · rintro ⟨s, _hs, h⟩
        convert h using 1
        funext i
        fin_cases i <;> rfl
  | succ n ih =>
      rw [boundedExistsTail]
      rw [ih]
      simp only [Model.satisfiesIn_boundedEx_iff, tupleCons_zero]
      constructor
      · rintro ⟨s, hs, x, hxM, hxa, hx⟩
        refine ⟨snoc s x, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using And.intro hxM hxa
          · simpa using hs j
        · simpa only [snoc_tupleCons] using hx
      · rintro ⟨s, hs, hphi⟩
        let pref : Tuple ZFSet.{u} n := fun i => s i.castSucc
        let x : ZFSet.{u} := s (Fin.last n)
        refine ⟨pref, ?_, x, ?_, ?_, ?_⟩
        · intro i
          exact hs i.castSucc
        · exact (hs (Fin.last n)).1
        · exact (hs (Fin.last n)).2
        · have heta : snoc pref x = s := tuple_snoc_eta s
          simpa only [snoc_tupleCons, heta, pref, x] using hphi



/-! ## Asking for a defined subset inside `DefZF a` -/



private theorem definedSubsetWitnessRename_assignment {n : Nat}
    (a d y : ZFSet.{u}) (s : Tuple ZFSet.{u} n) :
    (fun i =>
      snoc (tupleCons a (tupleCons d s)) y
        (definedSubsetWitnessRename i)) =
      tupleCons a (tupleCons y s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [definedSubsetWitnessRename]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [definedSubsetWitnessRename, Fin.cases_succ,
        Fin.cases_zero, snoc_last, tupleCons_succ, tupleCons_zero]
    · simp [definedSubsetWitnessRename]



private theorem satisfiesIn_existsDefinedSubsetFormula_iff
    (M : Set ZFSet.{u}) (a d : ZFSet.{u}) {n : Nat}
    (phi : FOFormula (n + 1)) (s : Tuple ZFSet.{u} n) :
    Model.SatisfiesIn M (existsDefinedSubsetFormula phi)
        (tupleCons a (tupleCons d s)) <->
      ∃ y : ZFSet.{u}, y ∈ M ∧ y ∈ d ∧
        Model.SatisfiesIn M (subsetDefinitionFormula phi)
          (tupleCons a (tupleCons y s)) := by
  simp only [existsDefinedSubsetFormula,
    Model.satisfiesIn_boundedEx_iff, Model.satisfiesIn_rename,
    definedSubsetWitnessRename_assignment]
  change (∃ y : ZFSet.{u}, y ∈ M ∧ y ∈ d ∧
      Model.SatisfiesIn M (subsetDefinitionFormula phi)
        (tupleCons a (tupleCons y s))) <-> _
  rfl

namespace MostowskiCollapse

/-- Raw-tuple form of satisfaction invariance under the collapse. -/
private theorem satisfiesIn_collapse_iff_raw {domain : ZFSet.{u}}
    (hextensional : IsExtensional domain) {n : Nat}
    (phi : FOFormula n) (s : Tuple ZFSet.{u} n)
    (hs : ∀ i, s i ∈ domain) :
    Model.SatisfiesIn (domain : Set ZFSet.{u}) phi s <->
      Model.SatisfiesIn (range domain : Set ZFSet.{u}) phi
        (fun i => collapse domain (s i)) := by
  let sDomain : Tuple {x : ZFSet.{u} // x ∈ domain} n :=
    fun i => ⟨s i, hs i⟩
  simpa only [sDomain] using
    (satisfiesIn_collapse_iff hextensional phi sDomain)

/-- A section definition whose parameters belong to the collapse domain
transports to the corresponding section definition over the collapsed bound.
-/
private theorem exists_collapsedParameters_section
    {domain a y : ZFSet.{u}} (hextensional : IsExtensional domain)
    (ha : a ∈ domain) (hy : y ∈ domain)
    {n : Nat} (phi : FOFormula (n + 1))
    (s : Tuple (ZFCarrier a) n)
    (hs : ∀ i, (s i).1 ∈ domain)
    (hsection :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        (subsetDefinitionFormula phi)
        (tupleCons a (tupleCons y (Delta0Formula.val s)))) :
    ∃ collapsedParams : Tuple (ZFCarrier (collapse domain a)) n,
      (∀ i, (collapsedParams i).1 = collapse domain (s i).1) ∧
      (∀ x : ZFCarrier (collapse domain a),
        x.1 ∈ collapse domain y <->
          FOFormula.Satisfies
            (zfCarrierMem (collapse domain a)) phi
            (snoc collapsedParams x)) := by
  let collapsedParams : Tuple (ZFCarrier (collapse domain a)) n :=
    fun i => ⟨collapse domain (s i).1,
      mem_collapse_iff.mpr ⟨(s i).1, (s i).2, hs i, rfl⟩⟩
  have hentries :
      ∀ i, tupleCons a (tupleCons y (Delta0Formula.val s)) i ∈ domain := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [tupleCons_zero] using ha
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [tupleCons_succ, tupleCons_zero] using hy
      · simp only [tupleCons_succ]
        exact hs k
  have hcollapsed :=
    (satisfiesIn_collapse_iff_raw hextensional
      (subsetDefinitionFormula phi)
      (tupleCons a (tupleCons y (Delta0Formula.val s))) hentries).mp
      hsection
  have hassignment :
      (fun i => collapse domain
        (tupleCons a (tupleCons y (Delta0Formula.val s)) i)) =
      tupleCons (collapse domain a)
        (tupleCons (collapse domain y)
          (Delta0Formula.val collapsedParams)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · rfl
  rw [hassignment] at hcollapsed
  have haRange : collapse domain a ∈ range domain :=
    mem_range_iff.mpr ⟨a, ha, rfl⟩
  have hsemantic :=
    (satisfiesIn_subsetDefinitionFormula_iff
      (range_isTransitive domain) haRange phi collapsedParams).mp
      hcollapsed
  exact ⟨collapsedParams, fun i => rfl, hsemantic⟩

/-- The restricted collapse is monotone in its second argument. -/
private theorem collapse_mono {domain x y : ZFSet.{u}} (hxy : x ⊆ y) :
    collapse domain x ⊆ collapse domain y := by
  intro z hz
  rcases mem_collapse_iff.mp hz with ⟨w, hwx, hwDomain, rfl⟩
  exact mem_collapse_iff.mpr ⟨w, hxy hwx, hwDomain, rfl⟩

/--
The successor step of condensation: a fully elementary set-sized membership
structure inside a transitive ambient set commutes with `DefZF` under its
Mostowski collapse.

The hypotheses that both `a` and `DefZF a` belong to `domain` are essential:
they make the relevant section-existence statements available as formulas
with parameters from the elementary substructure.
-/
private theorem collapse_DefZF_eq_DefZF_collapse
    {domain ambient a : ZFSet.{u}}
    (hsubset : (domain : Set ZFSet.{u}) ⊆
      (ambient : Set ZFSet.{u}))
    (hambient : ambient.IsTransitive)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (ambient : Set ZFSet.{u}))
    (ha : a ∈ domain) (hDef : DefZF a ∈ domain) :
    collapse domain (DefZF a) = DefZF (collapse domain a) := by
  classical
  have haAmbient : a ∈ ambient := hsubset ha
  have hDefAmbient : DefZF a ∈ ambient := hsubset hDef
  have hclose : ClosesWithinAll
      (domain : Set ZFSet.{u}) (ambient : Set ZFSet.{u}) :=
    closesWithinAll_of_satisfactionAbsolute habsolute
  have hextensional : IsExtensional domain := by
    intro x hx y hy hsame
    exact restricted_extensionality_of_closesWithinAll hsubset
      (fun w hw z hzw => hambient.mem_trans hzw hw)
      hclose hx hy hsame
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rcases mem_collapse_iff.mp hz with
      ⟨y, hyDef, hyDomain, hyCollapse⟩
    rcases mem_DefZF_iff_exists_satisfies.mp hyDef with
      ⟨hya, n, s, phi, hphi⟩
    have hsectionAmbient :
        Model.SatisfiesIn (ambient : Set ZFSet.{u})
          (subsetDefinitionFormula phi)
          (tupleCons a
            (tupleCons y (Delta0Formula.val s))) :=
      (satisfiesIn_subsetDefinitionFormula_iff
        hambient haAmbient phi s).mpr hphi
    have hparameterAmbient :
        ∀ i, Delta0Formula.val s i ∈ (ambient : Set ZFSet.{u}) ∧
          Delta0Formula.val s i ∈ a := by
      intro i
      exact ⟨hambient.mem_trans (s i).2 haAmbient, (s i).2⟩
    have hexAmbient :
        Model.SatisfiesIn (ambient : Set ZFSet.{u})
          (existsParametersDefinitionFormula phi) ![a, y] :=
      (satisfiesIn_boundedExistsTail_iff
        (ambient : Set ZFSet.{u}) a y
        (subsetDefinitionFormula phi)).mpr
        ⟨Delta0Formula.val s, hparameterAmbient, hsectionAmbient⟩
    have hpairDomain : ∀ i, ![a, y] i ∈ domain := by
      intro i
      fin_cases i
      · exact ha
      · exact hyDomain
    have hexDomain :
        Model.SatisfiesIn (domain : Set ZFSet.{u})
          (existsParametersDefinitionFormula phi) ![a, y] :=
      (habsolute (existsParametersDefinitionFormula phi)
        ![a, y] hpairDomain).mpr hexAmbient
    rcases (satisfiesIn_boundedExistsTail_iff
      (domain : Set ZFSet.{u}) a y
      (subsetDefinitionFormula phi)).mp hexDomain with
      ⟨rawParams, hrawParams, hsectionDomain⟩
    let params : Tuple (ZFCarrier a) n :=
      fun i => ⟨rawParams i, (hrawParams i).2⟩
    have hparamsDomain : ∀ i, (params i).1 ∈ domain :=
      fun i => (hrawParams i).1
    have hparamsVal : Delta0Formula.val params = rawParams := by
      funext i
      rfl
    rw [← hparamsVal] at hsectionDomain
    rcases exists_collapsedParameters_section hextensional ha hyDomain
      phi params hparamsDomain hsectionDomain with
      ⟨collapsedParams, _hcollapsedParams, hcollapsedSection⟩
    rw [← hyCollapse]
    apply mem_DefZF_iff_exists_satisfies.mpr
    refine ⟨collapse_mono hya, n, collapsedParams, phi, ?_⟩
    exact hcollapsedSection
  · intro hz
    rcases mem_DefZF_iff_exists_satisfies.mp hz with
      ⟨hza, n, collapsedParams, phi, hphi⟩
    have hpreimages : ∀ i,
        ∃ x : ZFSet.{u}, x ∈ a ∧ x ∈ domain ∧
          collapse domain x = (collapsedParams i).1 := by
      intro i
      exact mem_collapse_iff.mp (collapsedParams i).2
    choose rawParams hrawParamsA hrawParamsDomain
      hrawParamsCollapse using hpreimages
    let params : Tuple (ZFCarrier a) n :=
      fun i => ⟨rawParams i, hrawParamsA i⟩
    let definingClass : Set (ZFCarrier a) :=
      {x | FOFormula.Satisfies (zfCarrierMem a) phi (snoc params x)}
    let y0 : ZFSet.{u} := representZFSubset a definingClass
    have hy0Section : ∀ x : ZFCarrier a,
        x.1 ∈ y0 <->
          FOFormula.Satisfies (zfCarrierMem a) phi (snoc params x) := by
      intro x
      change x.1 ∈ representZFSubset a definingClass <-> _
      rw [mem_representZFSubset_iff]
      constructor
      · rintro ⟨_hxa, hx⟩
        exact hx
      · intro hx
        exact ⟨x.2, hx⟩
    have hy0Def : y0 ∈ DefZF a :=
      mem_DefZF_iff_exists_satisfies.mpr
        ⟨representZFSubset_subset a definingClass,
          n, params, phi, hy0Section⟩
    have hy0Ambient : y0 ∈ ambient :=
      hambient.mem_trans hy0Def hDefAmbient
    have hsectionAmbient :
        Model.SatisfiesIn (ambient : Set ZFSet.{u})
          (subsetDefinitionFormula phi)
          (tupleCons a
            (tupleCons y0 (Delta0Formula.val params))) :=
      (satisfiesIn_subsetDefinitionFormula_iff
        hambient haAmbient phi params).mpr hy0Section
    have hexAmbient :
        Model.SatisfiesIn (ambient : Set ZFSet.{u})
          (existsDefinedSubsetFormula phi)
          (tupleCons a
            (tupleCons (DefZF a) (Delta0Formula.val params))) :=
      (satisfiesIn_existsDefinedSubsetFormula_iff
        (ambient : Set ZFSet.{u}) a (DefZF a) phi
        (Delta0Formula.val params)).mpr
        ⟨y0, hy0Ambient, hy0Def, hsectionAmbient⟩
    have hallDomain : ∀ i,
        tupleCons a (tupleCons (DefZF a)
          (Delta0Formula.val params)) i ∈ domain := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [tupleCons_zero] using ha
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [tupleCons_succ, tupleCons_zero] using hDef
        · simp only [tupleCons_succ]
          exact hrawParamsDomain k
    have hexDomain :
        Model.SatisfiesIn (domain : Set ZFSet.{u})
          (existsDefinedSubsetFormula phi)
          (tupleCons a
            (tupleCons (DefZF a) (Delta0Formula.val params))) :=
      (habsolute (existsDefinedSubsetFormula phi)
        (tupleCons a
          (tupleCons (DefZF a) (Delta0Formula.val params)))
        hallDomain).mpr hexAmbient
    rcases (satisfiesIn_existsDefinedSubsetFormula_iff
      (domain : Set ZFSet.{u}) a (DefZF a) phi
      (Delta0Formula.val params)).mp hexDomain with
      ⟨y, hyDomain, hyDef, hsectionDomain⟩
    rcases exists_collapsedParameters_section hextensional ha hyDomain
      phi params hrawParamsDomain hsectionDomain with
      ⟨transportedParams, htransportedParams, htransportedSection⟩
    have hparamsEq : transportedParams = collapsedParams := by
      funext i
      apply Subtype.ext
      exact (htransportedParams i).trans (hrawParamsCollapse i)
    apply mem_collapse_iff.mpr
    refine ⟨y, hyDef, hyDomain, ?_⟩
    apply ZFSet.ext
    intro w
    by_cases hwa : w ∈ collapse domain a
    · let wa : ZFCarrier (collapse domain a) := ⟨w, hwa⟩
      have hleft := htransportedSection wa
      have hright := hphi wa
      rw [hparamsEq] at hleft
      exact hleft.trans hright.symm
    · constructor
      · intro hwy
        exact (hwa (collapse_mono
          (mem_DefZF_iff_exists_satisfies.mp hyDef).1 hwy)).elim
      · intro hwz
        exact (hwa (hza hwz)).elim

end MostowskiCollapse

end

end Constructible

end
end GCHSource_Work_CUGCH_DefZFCollapse

/- Source module: Solutions.Work_CUGCH_CondensationCore -/
section GCHSource_Work_CUGCH_CondensationCore
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/



/-!
# An abstract core for constructible condensation

This file isolates the final order-theoretic step of a condensation argument.
For a transitive set `M`, `ordinalHeight M` is the supremum of the successors
of the ranks of the ordinal members of `M`.  Consequently, the ordinals in
`M` are exactly the von Neumann codes below this height.

The final theorem identifies `M` with the constructible level at its ordinal
height, under three explicit closure hypotheses:

* ordinal successors of members remain in `M`;
* every member of `M` occurs in a constructible level indexed by an ordinal
  belonging to `M`;
* every constructible level indexed by an ordinal belonging to `M` is itself
  an element of `M`.

These hypotheses are the interface that a later Skolem-hull and Mostowski
collapse development must establish.  No elementarity or collapse theorem is
asserted in this file.
-/

section

open Set

universe u

namespace Constructible

section ZFC



/-- Every ordinal member of `M` has index below `ordinalHeight M`. -/
private theorem lt_ordinalHeight_of_mem {M : ZFSet.{u}} {alpha : Ordinal.{u}}
    (halpha : alpha.toZFSet ∈ M) :
    alpha < ordinalHeight M := by
  classical
  let x : ZFCarrier M := ⟨alpha.toZFSet, halpha⟩
  have hx := Ordinal.le_iSup
    (fun y : ZFCarrier M =>
      if y.1.IsOrdinal then Order.succ y.1.rank else 0) x
  have hsucc : Order.succ alpha ≤ ordinalHeight M := by
    simpa [ordinalHeight, x, ZFSet.isOrdinal_toZFSet] using hx
  exact (Order.lt_succ alpha).trans_le hsucc

/--
For a transitive `M`, every index below its ordinal height is represented by
an ordinal member of `M`.
-/
private theorem ordinal_toZFSet_mem_of_lt_ordinalHeight {M : ZFSet.{u}}
    (htrans : M.IsTransitive) {alpha : Ordinal.{u}}
    (halpha : alpha < ordinalHeight M) :
    alpha.toZFSet ∈ M := by
  classical
  rw [ordinalHeight, Ordinal.lt_iSup_iff] at halpha
  rcases halpha with ⟨x, hx⟩
  by_cases hord : x.1.IsOrdinal
  · simp only [if_pos hord] at hx
    have hle : alpha ≤ x.1.rank := Order.lt_succ_iff.mp hx
    rcases hle.eq_or_lt with heq | hlt
    · have hcode : alpha.toZFSet = x.1 := by
        rw [heq, hord.toZFSet_rank_eq]
      simpa only [hcode] using x.2
    · have hmem : alpha.toZFSet ∈ x.1 := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      exact htrans.mem_trans hmem x.2
  · simp only [if_neg hord] at hx
    exact (not_lt_of_ge bot_le hx).elim

/-- In a transitive set, ordinal membership is exactly boundedness by height. -/
private theorem ordinal_toZFSet_mem_iff_lt_ordinalHeight {M : ZFSet.{u}}
    (htrans : M.IsTransitive) (alpha : Ordinal.{u}) :
    alpha.toZFSet ∈ M ↔ alpha < ordinalHeight M := by
  constructor
  · exact lt_ordinalHeight_of_mem
  · exact ordinal_toZFSet_mem_of_lt_ordinalHeight htrans







/--
Successor closure makes every nonzero ordinal height a limit ordinal.  The
zero case is deliberately excluded: it is needed when `M` has no ordinal
members at all.
-/
private theorem ordinalHeight_isSuccLimit_of_ne_zero {M : ZFSet.{u}}
    (htrans : M.IsTransitive) (hsucc : OrdinalSuccessorClosed M)
    (hne : ordinalHeight M ≠ 0) :
    Order.IsSuccLimit (ordinalHeight M) := by
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨hne, Order.isSuccPrelimit_of_succ_lt ?_⟩
  intro alpha halpha
  have halphaM : alpha.toZFSet ∈ M :=
    (ordinal_toZFSet_mem_iff_lt_ordinalHeight htrans alpha).mpr halpha
  exact (ordinal_toZFSet_mem_iff_lt_ordinalHeight htrans
    (Order.succ alpha)).mp (hsucc alpha halphaM)

/-- Stage coverage gives the easy inclusion `M ⊆ L_(ordinalHeight M)`. -/
private theorem subset_LStageZF_ordinalHeight_of_internallyStageCovered
    {M : ZFSet.{u}} (htrans : M.IsTransitive)
    (hcover : InternallyStageCovered M) :
    M ⊆ LStageZF (ordinalHeight M) := by
  intro x hx
  rcases hcover x hx with ⟨alpha, halphaM, hxStage⟩
  exact LStageZF_mono
    ((ordinal_toZFSet_mem_iff_lt_ordinalHeight htrans alpha).mp
      halphaM).le hxStage

/--
If `M` is successor closed and contains all of its internally indexed
constructible levels, then `L_(ordinalHeight M) ⊆ M`.
-/
private theorem LStageZF_ordinalHeight_subset_of_containsInternalLStages
    {M : ZFSet.{u}} (htrans : M.IsTransitive)
    (hsucc : OrdinalSuccessorClosed M)
    (hstages : ContainsInternalLStages M) :
    LStageZF (ordinalHeight M) ⊆ M := by
  intro x hx
  by_cases hzero : ordinalHeight M = 0
  · rw [hzero, LStageZF_zero] at hx
    exact (ZFSet.notMem_empty x hx).elim
  · have hlimit :=
      ordinalHeight_isSuccLimit_of_ne_zero htrans hsucc hzero
    rcases (mem_LStageZF_limit_iff hlimit).mp hx with
      ⟨alpha, halpha, hxStage⟩
    have halphaM : alpha.toZFSet ∈ M :=
      (ordinal_toZFSet_mem_iff_lt_ordinalHeight htrans alpha).mpr halpha
    exact htrans.mem_trans hxStage (hstages alpha halphaM)

/--
Abstract condensation core.  A transitive set satisfying the three explicit
closure conditions above is exactly the constructible level at its ordinal
height.

This is only the last step of condensation.  Applying it to a Mostowski
collapse still requires separate proofs that the collapse satisfies each of
the three hypotheses.
-/
private theorem eq_LStageZF_ordinalHeight_of_condensationCore
    {M : ZFSet.{u}} (htrans : M.IsTransitive)
    (hsucc : OrdinalSuccessorClosed M)
    (hcover : InternallyStageCovered M)
    (hstages : ContainsInternalLStages M) :
    M = LStageZF (ordinalHeight M) := by
  apply SetLike.coe_injective
  exact Set.Subset.antisymm
    (subset_LStageZF_ordinalHeight_of_internallyStageCovered htrans hcover)
    (LStageZF_ordinalHeight_subset_of_containsInternalLStages
      htrans hsucc hstages)

end ZFC

end Constructible

end
end GCHSource_Work_CUGCH_CondensationCore

/- Source module: Solutions.Work_CUGCH_MostowskiCollapseOrdinals -/
section GCHSource_Work_CUGCH_MostowskiCollapseOrdinals
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/





/-!
# Ordinals through the Mostowski collapse

This file records the order-theoretic part of constructible condensation.
Restricting membership to an arbitrary domain and collapsing an ambient von
Neumann ordinal still produces a von Neumann ordinal.  If the ordinal itself
belongs to the domain, collapse also commutes with ordinal successor.

The final part packages these structural facts for the three hypotheses used
by `CondensationCore`.  Full satisfaction absoluteness is used only to reflect
the assertion that a preimage is an ordinal; no external cardinal or choice
argument occurs here.
-/

section

open Set
open Constructible.ContinuumFormula

universe u

namespace Constructible.MostowskiCollapse

noncomputable section









/-- Collapse commutes with adjoining a domain element to itself.  This is the
set-theoretic operation underlying ordinal successor. -/
private theorem collapse_insert_self {domain x : ZFSet.{u}}
    (hxdomain : x ∈ domain) :
    collapse domain (insert x x) =
      insert (collapse domain x) (collapse domain x) := by
  apply ZFSet.ext
  intro z
  rw [mem_collapse_iff]
  simp only [ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨y, hy, hydomain, rfl⟩
    rcases hy with rfl | hyx
    · exact Or.inl rfl
    · exact Or.inr (mem_collapse_iff.mpr
        ⟨y, hyx, hydomain, rfl⟩)
  · intro hz
    rcases hz with rfl | hz
    · exact ⟨x, Or.inl rfl, hxdomain, rfl⟩
    · rcases mem_collapse_iff.mp hz with
        ⟨y, hyx, hydomain, rfl⟩
      exact ⟨y, Or.inr hyx, hydomain, rfl⟩

/-- If an ordinal belongs to the restricting domain, collapse commutes with
its von Neumann successor. -/
private theorem collapse_toZFSet_succ {domain : ZFSet.{u}}
    {alpha : Ordinal.{u}} (halpha : alpha.toZFSet ∈ domain) :
    collapse domain (Order.succ alpha).toZFSet =
      (Order.succ (collapseOrdinal domain alpha)).toZFSet := by
  calc
    collapse domain (Order.succ alpha).toZFSet =
        collapse domain (insert alpha.toZFSet alpha.toZFSet) := by
      rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
    _ = insert (collapse domain alpha.toZFSet)
        (collapse domain alpha.toZFSet) := collapse_insert_self halpha
    _ = insert (collapseOrdinal domain alpha).toZFSet
        (collapseOrdinal domain alpha).toZFSet := by
      rw [collapseOrdinal_toZFSet]
    _ = ((collapseOrdinal domain alpha) + 1).toZFSet := by
      rw [Ordinal.toZFSet_add_one]
    _ = (Order.succ (collapseOrdinal domain alpha)).toZFSet := by
      rw [Order.succ_eq_add_one]

/-- Ordinal-valued formulation of `collapse_toZFSet_succ`. -/
private theorem collapseOrdinal_succ {domain : ZFSet.{u}}
    {alpha : Ordinal.{u}} (halpha : alpha.toZFSet ∈ domain) :
    collapseOrdinal domain (Order.succ alpha) =
      Order.succ (collapseOrdinal domain alpha) := by
  apply Ordinal.toZFSet_injective
  rw [collapseOrdinal_toZFSet, collapse_toZFSet_succ halpha]



/-! ## Ordinal reflection through full elementarity -/

/-- Raw restricted satisfaction of the ordinal formula in a transitive set
has its ambient von Neumann meaning. -/
private theorem satisfiesIn_isOrdinal_iff {U : ZFSet.{u}}
    (htransitive : U.IsTransitive) {x : ZFSet.{u}}
    (hxU : x ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u})
        OrdinalFormula.isOrdinal ![x] ↔ x.IsOrdinal := by
  let xU : ZFCarrier U := ⟨x, hxU⟩
  have hbridge := Model.satisfies_subtype_iff_satisfiesIn
    (U : Set ZFSet.{u}) OrdinalFormula.isOrdinal ![xU]
  have hsemantic := OrdinalFormula.satisfies_isOrdinal htransitive xU
  have hvalues : (fun i => (![(xU : ZFCarrier U)] i).1) = ![x] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  rw [hvalues] at hbridge
  exact hbridge.symm.trans hsemantic

/-- Full elementarity identifies ambient ordinals in the source hull with
ambient ordinals in its transitive collapse. -/
private theorem isOrdinal_iff_collapse_isOrdinal_of_satisfactionAbsolute
    {domain big : ZFSet.{u}}
    (hextensional : IsExtensional domain)
    (hsubset : domain ⊆ big)
    (hbigTransitive : big.IsTransitive)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (big : Set ZFSet.{u}))
    {x : ZFSet.{u}} (hxdomain : x ∈ domain) :
    x.IsOrdinal ↔ (collapse domain x).IsOrdinal := by
  let sx : Tuple {y : ZFSet.{u} // y ∈ domain} 1 :=
    ![⟨x, hxdomain⟩]
  have hcollapse := satisfiesIn_collapse_iff hextensional
    OrdinalFormula.isOrdinal sx
  have hsourceValues : (fun i => (sx i).1) = ![x] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  have htargetValues :
      (fun i => collapse domain (sx i).1) =
        ![collapse domain x] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  rw [hsourceValues, htargetValues] at hcollapse
  have hparams : ∀ i, ![x] i ∈ (domain : Set ZFSet.{u}) := by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hxdomain
  have habs := habsolute OrdinalFormula.isOrdinal ![x] hparams
  have hbigSem := satisfiesIn_isOrdinal_iff hbigTransitive
    (hsubset hxdomain)
  have hrangeSem := satisfiesIn_isOrdinal_iff
    (range_isTransitive domain)
    (mem_range_iff.mpr ⟨x, hxdomain, rfl⟩)
  exact hbigSem.symm.trans
    (habs.symm.trans (hcollapse.trans hrangeSem))





/-- In a transitive carrier, the generic successor-set formula has its
ambient set-theoretic meaning. -/
private theorem satisfiesIn_successorSetAt_iff {U : ZFSet.{u}}
    (htransitive : U.IsTransitive) {x y : ZFSet.{u}}
    (hxU : x ∈ U) (hyU : y ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u})
        (successorSetAt (1 : Fin 2) (0 : Fin 2)) ![x, y] ↔
      y = insert x x := by
  let xU : ZFCarrier U := ⟨x, hxU⟩
  let yU : ZFCarrier U := ⟨y, hyU⟩
  have hbridge := Model.satisfies_subtype_iff_satisfiesIn
    (U : Set ZFSet.{u})
    (successorSetAt (1 : Fin 2) (0 : Fin 2)) ![xU, yU]
  have hvalues :
      (fun i => (![(xU : ZFCarrier U), yU] i).1) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hvalues] at hbridge
  have hsemantic := satisfies_successorSetAt
    (fun a b : ZFCarrier U => a.1 ∈ b.1)
    (1 : Fin 2) (0 : Fin 2) ![xU, yU]
  have hmeaning :
      IsSuccessorSetOf
          (fun a b : ZFCarrier U => a.1 ∈ b.1) yU xU ↔
        y = insert x x := by
    constructor
    · intro h
      apply ZFSet.ext
      intro z
      constructor
      · intro hzy
        have hzU : z ∈ U := htransitive.mem_trans hzy hyU
        have hz : z ∈ y ↔ z ∈ x ∨ z = x := by
          simpa only [xU, yU, Subtype.ext_iff] using h ⟨z, hzU⟩
        exact ZFSet.mem_insert_iff.mpr (Or.comm.mp (hz.mp hzy))
      · intro hzsucc
        rcases ZFSet.mem_insert_iff.mp hzsucc with hzx | hzx
        · subst z
          have hz : x ∈ y ↔ x ∈ x ∨ x = x := by
            simpa only [xU, yU, Subtype.ext_iff] using h xU
          exact hz.mpr (Or.inr rfl)
        · have hzU : z ∈ U := htransitive.mem_trans hzx hxU
          have hz : z ∈ y ↔ z ∈ x ∨ z = x := by
            simpa only [xU, yU, Subtype.ext_iff] using h ⟨z, hzU⟩
          exact hz.mpr (Or.inl hzx)
    · intro hyEq
      subst y
      intro z
      simp only [xU, yU, Subtype.ext_iff]
      rw [ZFSet.mem_insert_iff, or_comm]
  exact hbridge.symm.trans (hsemantic.trans hmeaning)

/-- The von Neumann successor operation on well-founded sets is injective. -/
private theorem insert_self_injective :
    Function.Injective (fun x : ZFSet.{u} => insert x x) := by
  intro x y hxy
  change insert x x = insert y y at hxy
  have hx : x ∈ insert y y := by
    rw [← hxy]
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have hy : y ∈ insert x x := by
    rw [hxy]
    exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  rcases ZFSet.mem_insert_iff.mp hx with h | h
  · exact h
  · rcases ZFSet.mem_insert_iff.mp hy with h' | h'
    · exact h'.symm
    · exact (ZFSet.mem_wf.asymmetric x y h h').elim

/-- Swapped-coordinate form of `satisfiesIn_successorSetAt_iff`. -/
private theorem satisfiesIn_successorSetAt_swap_iff {U : ZFSet.{u}}
    (htransitive : U.IsTransitive) {successor x : ZFSet.{u}}
    (hsuccessorU : successor ∈ U) (hxU : x ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u})
        (successorSetAt (0 : Fin 2) (1 : Fin 2)) ![successor, x] ↔
      successor = insert x x := by
  let successorU : ZFCarrier U := ⟨successor, hsuccessorU⟩
  let xU : ZFCarrier U := ⟨x, hxU⟩
  have hbridge := Model.satisfies_subtype_iff_satisfiesIn
    (U : Set ZFSet.{u})
    (successorSetAt (0 : Fin 2) (1 : Fin 2)) ![successorU, xU]
  have hvalues :
      (fun i => (![(successorU : ZFCarrier U), xU] i).1) =
        ![successor, x] := by
    funext i
    fin_cases i <;> rfl
  rw [hvalues] at hbridge
  have hsemantic := satisfies_successorSetAt
    (fun a b : ZFCarrier U => a.1 ∈ b.1)
    (0 : Fin 2) (1 : Fin 2) ![successorU, xU]
  have hmeaning :
      IsSuccessorSetOf
          (fun a b : ZFCarrier U => a.1 ∈ b.1) successorU xU ↔
        successor = insert x x := by
    constructor
    · intro h
      apply ZFSet.ext
      intro z
      constructor
      · intro hzSuccessor
        have hzU : z ∈ U :=
          htransitive.mem_trans hzSuccessor hsuccessorU
        have hz : z ∈ successor ↔ z ∈ x ∨ z = x := by
          simpa only [successorU, xU, Subtype.ext_iff] using
            h ⟨z, hzU⟩
        exact ZFSet.mem_insert_iff.mpr
          (Or.comm.mp (hz.mp hzSuccessor))
      · intro hzSucc
        rcases ZFSet.mem_insert_iff.mp hzSucc with hzx | hzx
        · subst z
          have hz : x ∈ successor ↔ x ∈ x ∨ x = x := by
            simpa only [successorU, xU, Subtype.ext_iff] using h xU
          exact hz.mpr (Or.inr rfl)
        · have hzU : z ∈ U := htransitive.mem_trans hzx hxU
          have hz : z ∈ successor ↔ z ∈ x ∨ z = x := by
            simpa only [successorU, xU, Subtype.ext_iff] using
              h ⟨z, hzU⟩
          exact hz.mpr (Or.inl hzx)
    · intro hEq
      subst successor
      intro z
      simp only [successorU, xU, Subtype.ext_iff]
      rw [ZFSet.mem_insert_iff, or_comm]
  exact hbridge.symm.trans (hsemantic.trans hmeaning)



/-- Full elementarity pulls the predecessor of an ordinal successor back
into the source domain. -/
private theorem ordinalPredecessor_mem_of_succ_mem
    {domain big : ZFSet.{u}}
    (hsubset : domain ⊆ big)
    (hbigTransitive : big.IsTransitive)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (big : Set ZFSet.{u}))
    {alpha : Ordinal.{u}}
    (hsuccDomain : (Order.succ alpha).toZFSet ∈ domain) :
    alpha.toZFSet ∈ domain := by
  let successor := (Order.succ alpha).toZFSet
  have hsuccessorBig : successor ∈ big := hsubset hsuccDomain
  have halphaSucc : alpha.toZFSet ∈ successor := by
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ alpha)
  have halphaBig : alpha.toZFSet ∈ big :=
    hbigTransitive.mem_trans halphaSucc hsuccessorBig
  have hcanonical : successor = insert alpha.toZFSet alpha.toZFSet := by
    simp only [successor, Order.succ_eq_add_one,
      Ordinal.toZFSet_add_one]
  have hbigSat : Model.SatisfiesIn (big : Set ZFSet.{u})
      predecessorExistsFormula ![successor] := by
    simp only [predecessorExistsFormula, Model.SatisfiesIn]
    refine ⟨alpha.toZFSet, halphaBig, ?_⟩
    have hbody := (satisfiesIn_successorSetAt_swap_iff
      hbigTransitive hsuccessorBig halphaBig).mpr hcanonical
    have hsnoc : snoc ![successor] alpha.toZFSet =
        ![successor, alpha.toZFSet] := by
      funext i
      fin_cases i <;> rfl
    rw [hsnoc]
    exact hbody
  have hparams : ∀ i, ![successor] i ∈
      (domain : Set ZFSet.{u}) := by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hsuccDomain
  have hdomainSat : Model.SatisfiesIn (domain : Set ZFSet.{u})
      predecessorExistsFormula ![successor] :=
    (habsolute predecessorExistsFormula ![successor] hparams).mpr hbigSat
  rcases hdomainSat with ⟨x, hxdomain, hxDomainSat⟩
  have hbodyDomain : Model.SatisfiesIn (domain : Set ZFSet.{u})
      (successorSetAt (0 : Fin 2) (1 : Fin 2)) ![successor, x] := by
    have hsnoc : snoc ![successor] x = ![successor, x] := by
      funext i
      fin_cases i <;> rfl
    rw [← hsnoc]
    exact hxDomainSat
  have hbodyParams : ∀ i, ![successor, x] i ∈
      (domain : Set ZFSet.{u}) := by
    intro i
    fin_cases i
    · exact hsuccDomain
    · exact hxdomain
  have hbodyBig : Model.SatisfiesIn (big : Set ZFSet.{u})
      (successorSetAt (0 : Fin 2) (1 : Fin 2)) ![successor, x] :=
    (habsolute (successorSetAt (0 : Fin 2) (1 : Fin 2))
      ![successor, x] hbodyParams).mp hbodyDomain
  have hxSuccessor : successor = insert x x :=
    (satisfiesIn_successorSetAt_swap_iff hbigTransitive
      hsuccessorBig (hsubset hxdomain)).mp hbodyBig
  have hxAlpha : x = alpha.toZFSet :=
    insert_self_injective (hxSuccessor.symm.trans hcanonical)
  simpa only [SetLike.mem_coe, hxAlpha] using hxdomain

/-- In a transitive carrier, existential successor satisfaction is exactly
closure under the actual von Neumann successor. -/
private theorem satisfiesIn_successorExistsFormula_iff
    {U : ZFSet.{u}} (htransitive : U.IsTransitive)
    {x : ZFSet.{u}} (hxU : x ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u})
        successorExistsFormula ![x] ↔ insert x x ∈ U := by
  simp only [successorExistsFormula, Model.SatisfiesIn]
  constructor
  · rintro ⟨y, hyU, hy⟩
    have heq := (satisfiesIn_successorSetAt_iff
      htransitive hxU hyU).mp hy
    simpa only [SetLike.mem_coe, heq] using hyU
  · intro hsuccU
    refine ⟨insert x x, hsuccU, ?_⟩
    exact (satisfiesIn_successorSetAt_iff
      htransitive hxU hsuccU).mpr rfl

/-- Full satisfaction absoluteness pulls ambient successor witnesses into
the source domain.  The ambient carrier need only be transitive and closed
under successors of the relevant source ordinals. -/
private theorem sourceOrdinalSuccessorClosed_of_satisfactionAbsolute
    {domain big : ZFSet.{u}}
    (hsubset : domain ⊆ big)
    (hbigTransitive : big.IsTransitive)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (big : Set ZFSet.{u}))
    (hbigSucc : ∀ ⦃x : ZFSet.{u}⦄, x ∈ domain → x.IsOrdinal →
      insert x x ∈ big) :
    SourceOrdinalSuccessorClosed domain := by
  intro x hxdomain hxOrdinal
  have hparams : ∀ i, ![x] i ∈ (domain : Set ZFSet.{u}) := by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hxdomain
  have hbigSat : Model.SatisfiesIn (big : Set ZFSet.{u})
      successorExistsFormula ![x] :=
    (satisfiesIn_successorExistsFormula_iff hbigTransitive
      (hsubset hxdomain)).mpr (hbigSucc hxdomain hxOrdinal)
  have hdomainSat : Model.SatisfiesIn (domain : Set ZFSet.{u})
      successorExistsFormula ![x] :=
    (habsolute successorExistsFormula ![x] hparams).mpr hbigSat
  rcases hdomainSat with ⟨y, hydomain, hySat⟩
  have hxyParams : ∀ i, ![x, y] i ∈ (domain : Set ZFSet.{u}) := by
    intro i
    fin_cases i
    · exact hxdomain
    · exact hydomain
  have hyBigSat : Model.SatisfiesIn (big : Set ZFSet.{u})
      (successorSetAt (1 : Fin 2) (0 : Fin 2)) ![x, y] :=
    (habsolute (successorSetAt (1 : Fin 2) (0 : Fin 2))
      ![x, y] hxyParams).mp hySat
  have hyEq : y = insert x x :=
    (satisfiesIn_successorSetAt_iff hbigTransitive
      (hsubset hxdomain) (hsubset hydomain)).mp hyBigSat
  simpa only [SetLike.mem_coe, ← hyEq] using hydomain

/-- Adjoining a member of a transitive set to itself is a definable subset
of that set. -/
private theorem insert_self_mem_DefZF {a x : ZFSet.{u}}
    (ha : a.IsTransitive) (hx : x ∈ a) :
    insert x x ∈ DefZF a := by
  rw [mem_DefZF_iff_exists_satisfies]
  let xA : ZFCarrier a := ⟨x, hx⟩
  let params : Tuple (ZFCarrier a) 1 := ![xA]
  let phi : FOFormula 2 :=
    FOFormula.disj
      (.mem (Fin.last 1) (Fin.castSucc (0 : Fin 1)))
      (.eq (Fin.last 1) (Fin.castSucc (0 : Fin 1)))
  refine ⟨?_, 1, params, phi, ?_⟩
  · intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzx
    · exact hx
    · exact ha.mem_trans hzx hx
  · intro z
    change z.1 ∈ insert x x ↔
      FOFormula.Satisfies (zfCarrierMem a) phi (snoc params z)
    simp only [phi, FOFormula.satisfies_disj, FOFormula.Satisfies,
      snoc_last, snoc_castSucc, params, Matrix.cons_val_zero, xA,
      zfCarrierMem, Subtype.ext_iff]
    rw [ZFSet.mem_insert_iff, or_comm]

/-- Every nonzero limit constructible level is closed under adjoining one of
its members to itself. -/
private theorem insert_self_mem_LStageZF_of_isSuccLimit
    {theta : Ordinal.{u}} (htheta : Order.IsSuccLimit theta)
    {x : ZFSet.{u}} (hx : x ∈ LStageZF theta) :
    insert x x ∈ LStageZF theta := by
  rcases (mem_LStageZF_limit_iff htheta).mp hx with
    ⟨alpha, halpha, hxalpha⟩
  apply (mem_LStageZF_limit_iff htheta).mpr
  refine ⟨Order.succ alpha, htheta.succ_lt halpha, ?_⟩
  rw [LStageZF_succ]
  exact insert_self_mem_DefZF (LStageZF_isTransitive alpha) hxalpha

/-- Source closure under ordinal successors descends to the transitive
collapse, provided full elementarity reflects which source elements are
ordinals. -/
private theorem ordinalSuccessorClosed_range_of_satisfactionAbsolute
    {domain big : ZFSet.{u}}
    (hextensional : IsExtensional domain)
    (hsubset : domain ⊆ big)
    (hbigTransitive : big.IsTransitive)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (big : Set ZFSet.{u}))
    (hsucc : SourceOrdinalSuccessorClosed domain) :
    OrdinalSuccessorClosed (range domain) := by
  intro alpha halphaRange
  rcases mem_range_iff.mp halphaRange with
    ⟨x, hxdomain, hcollapse⟩
  have hxOrdinal : x.IsOrdinal :=
    (isOrdinal_iff_collapse_isOrdinal_of_satisfactionAbsolute
      hextensional hsubset hbigTransitive habsolute hxdomain).mpr
      (hcollapse ▸ ZFSet.isOrdinal_toZFSet alpha)
  have hxSuccDomain : insert x x ∈ domain :=
    hsucc hxdomain hxOrdinal
  apply mem_range_iff.mpr
  refine ⟨insert x x, hxSuccDomain, ?_⟩
  rw [collapse_insert_self hxdomain, hcollapse,
    Order.succ_eq_add_one, Ordinal.toZFSet_add_one]

/-- Specialized closure theorem used by constructible condensation: a fully
elementary substructure of a limit `L`-level has a collapse whose ordinals
are closed under successor. -/
private theorem ordinalSuccessorClosed_range_of_elementary_LStage
    {domain : ZFSet.{u}} {theta : Ordinal.{u}}
    (htheta : Order.IsSuccLimit theta)
    (hextensional : IsExtensional domain)
    (hsubset : domain ⊆ LStageZF theta)
    (habsolute : SatisfactionAbsolute
      (domain : Set ZFSet.{u}) (LStageZF theta : Set ZFSet.{u})) :
    OrdinalSuccessorClosed (range domain) := by
  apply ordinalSuccessorClosed_range_of_satisfactionAbsolute
    hextensional hsubset (LStageZF_isTransitive theta) habsolute
  apply sourceOrdinalSuccessorClosed_of_satisfactionAbsolute
    hsubset (LStageZF_isTransitive theta) habsolute
  intro x hxdomain _hxOrdinal
  exact insert_self_mem_LStageZF_of_isSuccLimit htheta
    (hsubset hxdomain)

/-- A source limit ordinal remains a nonzero limit after collapse whenever
the source contains zero and is closed under ordinal successor. -/
private theorem collapseOrdinal_isSuccLimit_of_source_closed
    {domain : ZFSet.{u}} {limit : Ordinal.{u}}
    (hlimit : Order.IsSuccLimit limit)
    (hempty : (∅ : ZFSet.{u}) ∈ domain)
    (hsucc : SourceOrdinalSuccessorClosed domain) :
    Order.IsSuccLimit (collapseOrdinal domain limit) := by
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · have hlimitNe : limit ≠ 0 :=
      (Ordinal.isSuccLimit_iff.mp hlimit).1
    have hzeroLimit : (0 : Ordinal.{u}) < limit :=
      (bot_lt_iff_ne_bot.mpr hlimitNe)
    have hzeroDomain : (0 : Ordinal.{u}).toZFSet ∈ domain := by
      simpa only [Ordinal.toZFSet_zero] using hempty
    have hzeroMem :
        collapse domain (0 : Ordinal.{u}).toZFSet ∈
          collapse domain limit.toZFSet :=
      mem_collapse_iff.mpr
        ⟨(0 : Ordinal.{u}).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hzeroLimit,
          hzeroDomain, rfl⟩
    have hcollapseZero :
        collapse domain (0 : Ordinal.{u}).toZFSet =
          (0 : Ordinal.{u}).toZFSet := by
      rw [Ordinal.toZFSet_zero]
      apply ZFSet.ext
      intro z
      rw [mem_collapse_iff]
      simp
    have hpositive : (0 : Ordinal.{u}) < collapseOrdinal domain limit := by
      apply Ordinal.toZFSet_mem_toZFSet_iff.mp
      rw [collapseOrdinal_toZFSet]
      rw [← hcollapseZero]
      exact hzeroMem
    exact ne_of_gt hpositive
  · apply Order.isSuccPrelimit_of_succ_lt
    intro gamma hgamma
    have hgammaMem :
        gamma.toZFSet ∈ collapse domain limit.toZFSet := by
      rw [← collapseOrdinal_toZFSet]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgamma
    rcases mem_collapse_iff.mp hgammaMem with
      ⟨betaCode, hbetaCodeLimit, hbetaCodeDomain,
        hbetaCodeCollapse⟩
    rcases Ordinal.mem_toZFSet_iff.mp hbetaCodeLimit with
      ⟨beta, hbetaLimit, rfl⟩
    have hbetaGamma : collapseOrdinal domain beta = gamma := by
      apply Ordinal.toZFSet_injective
      rw [collapseOrdinal_toZFSet]
      exact hbetaCodeCollapse
    have hbetaSuccDomain : (Order.succ beta).toZFSet ∈ domain := by
      rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
      exact hsucc hbetaCodeDomain (ZFSet.isOrdinal_toZFSet beta)
    have hbetaSuccLimit : Order.succ beta < limit :=
      hlimit.succ_lt hbetaLimit
    have hcollapsedSuccLt :
        collapseOrdinal domain (Order.succ beta) <
          collapseOrdinal domain limit := by
      apply Ordinal.toZFSet_mem_toZFSet_iff.mp
      rw [collapseOrdinal_toZFSet, collapseOrdinal_toZFSet]
      exact mem_collapse_iff.mpr
        ⟨(Order.succ beta).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hbetaSuccLimit,
          hbetaSuccDomain, rfl⟩
    rw [collapseOrdinal_succ hbetaCodeDomain, hbetaGamma] at hcollapsedSuccLt
    exact hcollapsedSuccLt

/-! ## Constructible stages at limit indices -/









/-- Collapse is compatible with the zeroth constructible stage. -/
private theorem collapseStageCompatibleAt_zero (domain : ZFSet.{u}) :
    CollapseStageCompatibleAt domain 0 := by
  simp [CollapseStageCompatibleAt]

/-- Limit step for constructible-stage collapse.

The forward inclusion uses bounded internal stage witnesses.  For the reverse
inclusion, every ordinal below the collapsed index is automatically the
collapse of a unique domain ordinal below the source index; this follows
directly from `mem_collapse_iff` and needs no choice principle. -/
private theorem collapseStageCompatibleAt_limit
    {domain : ZFSet.{u}} {limit : Ordinal.{u}}
    (himageLimit : Order.IsSuccLimit (collapseOrdinal domain limit))
    (hwitness : HasSmallerInternalLStageWitnesses domain limit)
    (hbelow : ∀ (beta : Ordinal.{u}), beta < limit →
      beta.toZFSet ∈ domain → CollapseStageCompatibleAt domain beta) :
    CollapseStageCompatibleAt domain limit := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rcases mem_collapse_iff.mp hz with
      ⟨x, hxLimit, hxdomain, rfl⟩
    rcases hwitness hxdomain hxLimit with
      ⟨beta, hbetaLimit, hbetaDomain, hxBeta⟩
    have hxCollapsedBeta :
        collapse domain x ∈ collapse domain (LStageZF beta) :=
      mem_collapse_iff.mpr ⟨x, hxBeta, hxdomain, rfl⟩
    have hxTargetBeta :
        collapse domain x ∈ LStageZF (collapseOrdinal domain beta) := by
      rw [← hbelow beta hbetaLimit hbetaDomain]
      exact hxCollapsedBeta
    apply (mem_LStageZF_limit_iff himageLimit).mpr
    refine ⟨collapseOrdinal domain beta, ?_, hxTargetBeta⟩
    apply Ordinal.toZFSet_mem_toZFSet_iff.mp
    rw [collapseOrdinal_toZFSet, collapseOrdinal_toZFSet]
    exact mem_collapse_iff.mpr
      ⟨beta.toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hbetaLimit,
        hbetaDomain, rfl⟩
  · intro hz
    rcases (mem_LStageZF_limit_iff himageLimit).mp hz with
      ⟨gamma, hgamma, hzGamma⟩
    have hgammaCollapse :
        gamma.toZFSet ∈ collapse domain limit.toZFSet := by
      rw [← collapseOrdinal_toZFSet]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hgamma
    rcases mem_collapse_iff.mp hgammaCollapse with
      ⟨betaCode, hbetaCodeLimit, hbetaCodeDomain,
        hbetaCodeCollapse⟩
    rcases Ordinal.mem_toZFSet_iff.mp hbetaCodeLimit with
      ⟨beta, hbetaLimit, rfl⟩
    have hbetaGamma : collapseOrdinal domain beta = gamma := by
      apply Ordinal.toZFSet_injective
      rw [collapseOrdinal_toZFSet]
      exact hbetaCodeCollapse
    have hzCollapsedBeta :
        z ∈ collapse domain (LStageZF beta) := by
      rw [hbelow beta hbetaLimit hbetaCodeDomain, hbetaGamma]
      exact hzGamma
    rcases mem_collapse_iff.mp hzCollapsedBeta with
      ⟨x, hxBeta, hxdomain, hcollapse⟩
    exact mem_collapse_iff.mpr
      ⟨x, LStageZF_mono hbetaLimit.le hxBeta, hxdomain, hcollapse⟩



end

end Constructible.MostowskiCollapse

end
end GCHSource_Work_CUGCH_MostowskiCollapseOrdinals

/- Source module: Solutions.Work_CUGCH_Condensation -/
section GCHSource_Work_CUGCH_Condensation
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/





/-!
# Condensation for constructible levels

This file assembles the order-theoretic condensation core with full
elementarity and the Mostowski collapse.  The only set-recursion input is the
explicit predicate `CollapseDefZFCommutes`: it records that collapse commutes
with one successor step of the constructible hierarchy.  The corresponding
theorem is proved separately from the definability of `DefZF` and is not
silently assumed here.
-/

section

open Set

universe u

namespace Constructible

namespace MostowskiCollapse

noncomputable section





namespace CondensationHull

variable {theta : Ordinal.{u}} {domain : ZFSet.{u}}





/-- The bounded ordinal formula has its ambient meaning in every transitive
set. -/
private theorem satisfiesIn_isOrdinal_iff {U : ZFSet.{u}} (hU : U.IsTransitive)
    (x : ZFSet.{u}) (hx : x ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u})
        OrdinalFormula.isOrdinal ![x] ↔ x.IsOrdinal := by
  let xU : ZFCarrier U := ⟨x, hx⟩
  have hbridge := Model.satisfies_subtype_iff_satisfiesIn
    (U : Set ZFSet.{u}) OrdinalFormula.isOrdinal ![xU]
  have hsemantic := OrdinalFormula.satisfies_isOrdinal hU xU
  have hraw : (fun i => (![xU] i).1) = ![x] := by
    funext i
    fin_cases i
    rfl
  rw [hraw] at hbridge
  exact hbridge.symm.trans hsemantic

/-- Coordinate form of `satisfiesIn_isOrdinal_iff`. -/
private theorem satisfiesIn_ordinalAt_iff {U : ZFSet.{u}} (hU : U.IsTransitive)
    {n : Nat} (i : Fin n) (s : Tuple ZFSet.{u} n)
    (hs : forall j, s j ∈ U) :
    Model.SatisfiesIn (U : Set ZFSet.{u}) (Model.ordinalAt i) s ↔
      (s i).IsOrdinal := by
  rw [Model.ordinalAt,
    Model.satisfiesIn_rename (U : Set ZFSet.{u})]
  have hone : (fun _ : Fin 1 => s i) = ![s i] := by
    funext j
    fin_cases j
    rfl
  rw [hone, satisfiesIn_isOrdinal_iff hU (s i) (hs i)]

/-- Full elementarity in a transitive level gives the extensionality required
by the Mostowski collapse. -/
private theorem isExtensional (h : CondensationHull theta domain) :
    IsExtensional domain := by
  intro x hx y hy hsame
  apply restricted_extensionality_of_closesWithinAll
    h.subset_stage (LStageZF_isTransitive theta)
    (closesWithinAll_of_satisfactionAbsolute h.satisfactionAbsolute)
    hx hy
  intro z hz
  exact hsame z hz









/-- At a reflection level, a raw witness for the internal stage formula is
the actual external constructible level. -/
private theorem stage_eq_of_satisfiesIn
    (h : CondensationHull theta domain) (alpha : Ordinal.{u})
    (halpha : alpha.toZFSet ∈ LStageZF theta)
    (stage : ZFSet.{u}) (hstage : stage ∈ LStageZF theta)
    (hsat : Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
      Model.internalLStageAtFormula
      (stageAssignment alpha.toZFSet stage)) :
    stage = LStageZF alpha := by
  have hparams : forall i,
      stageAssignment alpha.toZFSet stage i ∈ LStageZF theta := by
    intro i
    refine Fin.lastCases ?_ (fun i14 => ?_) i
    · rw [show Fin.last 14 = (14 : Fin 15) by rfl,
        stageAssignment_stage]
      exact hstage
    · refine Fin.lastCases ?_ (fun i13 => ?_) i14
      · rw [show (Fin.last 13).castSucc = (13 : Fin 15) by rfl,
          stageAssignment_index]
        exact halpha
      · simpa [stageAssignment] using h.reflection.2.1 i13
  have hsatL :=
    (Model.satisfiesIn_internalLStageAt_iff_L_of_condensationReflectionLevel
      h.reflection (stageAssignment alpha.toZFSet stage) hparams).mp hsat
  let indexL : Model.LCarrier.{u} :=
    ⟨alpha.toZFSet, ordinal_toZFSet_mem_L alpha⟩
  let stageL : Model.LCarrier.{u} :=
    ⟨stage, mem_L_of_mem hstage (LStageZF_mem_L theta)⟩
  have htyped :
      FOFormula.Satisfies Model.lCarrierMem Model.internalLStageAtFormula
        (Model.internalLStageAtLAssignment indexL stageL) := by
    apply (Model.satisfies_lCarrier_iff_satisfiesIn_L
      Model.internalLStageAtFormula
      (Model.internalLStageAtLAssignment indexL stageL)).mpr
    convert hsatL using 1
    funext i
    refine Fin.lastCases ?_ (fun i14 => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun i13 => ?_) i14
      · rfl
      · simp [Model.internalLStageAtLAssignment, stageAssignment,
          indexL, stageL]
  have hinternal :=
    (Model.satisfies_internalLStageAtFormula indexL stageL).mp htyped
  have heq := (Model.internalLStageAt_ordinal_iff alpha stageL).mp hinternal
  exact congrArg Subtype.val heq

/-- Every constructible stage whose ordinal index belongs to the hull is
itself an element of the hull.  This lemma uses the full-elementarity field
at the fixed stage formula; the later bounded-stage theorem uses a further
formula instance at every limit index. -/
private theorem stage_mem (h : CondensationHull theta domain)
    (alpha : Ordinal.{u}) (halpha : alpha.toZFSet ∈ domain) :
    LStageZF alpha ∈ domain := by
  let params : Tuple ZFSet.{u} 14 :=
    snoc (fun i => (Model.stageHistoryFixedParameters.{u} i).1)
      alpha.toZFSet
  have hparamsDomain : forall i, params i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last 13 = (13 : Fin 14) by rfl]
      change alpha.toZFSet ∈ domain
      exact halpha
    · simpa [params] using h.fixed_mem j
  have hordinalStage : alpha.toZFSet ∈ LStageZF theta :=
    h.subset_stage halpha
  rcases Model.exists_internalLStageIn_condensationReflectionLevel
      h.reflection alpha hordinalStage with ⟨stage, hstageTheta, hstageSat⟩
  have hexTheta :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        (.ex Model.internalLStageAtFormula) params := by
    refine ⟨stage, hstageTheta, ?_⟩
    simpa [params, stageAssignment] using hstageSat
  have hexDomain :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        (.ex Model.internalLStageAtFormula) params :=
    (h.satisfactionAbsolute (.ex Model.internalLStageAtFormula)
      params hparamsDomain).mpr hexTheta
  rcases hexDomain with ⟨stage', hstage'Domain, hstage'DomainSat⟩
  have hfullParamsDomain : forall i, snoc params stage' i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [show Fin.last 14 = (14 : Fin 15) by rfl]
      change stage' ∈ domain
      exact hstage'Domain
    · simpa using hparamsDomain j
  have hstage'ThetaSat :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        Model.internalLStageAtFormula (snoc params stage') :=
    (h.satisfactionAbsolute Model.internalLStageAtFormula
      (snoc params stage') hfullParamsDomain).mp hstage'DomainSat
  have hstageEq : stage' = LStageZF alpha :=
    stage_eq_of_satisfiesIn h alpha (h.subset_stage halpha) stage'
      (h.subset_stage hstage'Domain) (by
        simpa [params, stageAssignment] using hstage'ThetaSat)
  rw [← hstageEq]
  exact hstage'Domain

/-- The raw assignment selected by the stage subformula of
`constructibleWithParametersFormula`. -/
private theorem constructibleStageRename_assignment
    (x index stage : ZFSet.{u}) :
    (fun i =>
      snoc
        (snoc
          (snoc
            (fun j => (Model.stageHistoryFixedParameters.{u} j).1) x)
          index)
        stage (Model.constructibleInternalStageRename i)) =
      stageAssignment index stage := by
  funext i
  refine Fin.lastCases ?_ (fun i14 => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun i13 => ?_) i14
    · rfl
    · have hrename :
          Model.constructibleInternalStageRename
              i13.castSucc.castSucc =
            i13.castSucc.castSucc.castSucc := by
          simp only [Model.constructibleInternalStageRename,
            Fin.lastCases_castSucc]
          apply Fin.ext
          rfl
      rw [hrename]
      simp [stageAssignment]

/-- Every element of the hull is covered by a constructible stage whose
ordinal index also belongs to the hull. -/
private theorem internallyStageCovered
    (h : CondensationHull theta domain) :
    InternallyStageCovered domain := by
  classical
  let fixed : Tuple ZFSet.{u} 13 :=
    fun i => (Model.stageHistoryFixedParameters.{u} i).1
  have hfixedDomain : forall i, fixed i ∈ domain := by
    intro i
    exact h.fixed_mem i
  have hcoreTheta :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        Model.vEqualsLCoreFormula fixed := by
    simpa only [fixed] using
      Model.satisfiesIn_vEqualsLCore_of_condensationReflectionLevel
        h.reflection
  have hcoreDomain :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        Model.vEqualsLCoreFormula fixed :=
    (h.satisfactionAbsolute Model.vEqualsLCoreFormula fixed
      hfixedDomain).mpr hcoreTheta
  have hall : forall x : ZFSet.{u}, x ∈ domain ->
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        Model.constructibleWithParametersFormula (snoc fixed x) := by
    have hraw := hcoreDomain.2
    intro x hx
    by_contra hnot
    exact hraw ⟨x, hx, hnot⟩
  intro x hx
  rcases hall x hx with
    ⟨index, hindexDomain, stage, hstageDomain,
      hindexFormula, hstageFormula, hxStage⟩
  change index ∈ domain at hindexDomain
  change stage ∈ domain at hstageDomain
  change x ∈ stage at hxStage
  let full : Tuple ZFSet.{u} 16 :=
    snoc (snoc (snoc fixed x) index) stage
  have hfullDomain : forall i, full i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun i15 => ?_) i
    · change stage ∈ domain
      exact hstageDomain
    · refine Fin.lastCases ?_ (fun i14 => ?_) i15
      · change index ∈ domain
        exact hindexDomain
      · refine Fin.lastCases ?_ (fun i13 => ?_) i14
        · change x ∈ domain
          exact hx
        · simpa [full, fixed] using hfixedDomain i13
  have hindexThetaFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        (Model.ordinalAt (14 : Fin 16)) full :=
    (h.satisfactionAbsolute (Model.ordinalAt (14 : Fin 16)) full
      hfullDomain).mp (by simpa only [full] using hindexFormula)
  have hindexRaw :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        OrdinalFormula.isOrdinal ![index] := by
    have hrenamed :=
      (Model.satisfiesIn_rename (LStageZF theta : Set ZFSet.{u})
        OrdinalFormula.isOrdinal (fun _ : Fin 1 => (14 : Fin 16))
        full).mp hindexThetaFormula
    convert hrenamed using 1
    funext i
    fin_cases i
    rfl
  let indexTheta : ZFCarrier (LStageZF theta) :=
    ⟨index, h.subset_stage hindexDomain⟩
  have hindexTyped :
      FOFormula.Satisfies (zfCarrierMem (LStageZF theta))
        OrdinalFormula.isOrdinal ![indexTheta] := by
    apply (Model.satisfies_subtype_iff_satisfiesIn
      (LStageZF theta : Set ZFSet.{u}) OrdinalFormula.isOrdinal
      ![indexTheta]).mpr
    convert hindexRaw using 1
    funext i
    fin_cases i
    rfl
  have hindexOrdinal : index.IsOrdinal :=
    (OrdinalFormula.satisfies_isOrdinal
      (LStageZF_isTransitive theta) indexTheta).mp hindexTyped
  let alpha : Ordinal.{u} := index.rank
  have hindexEq : index = alpha.toZFSet :=
    hindexOrdinal.toZFSet_rank_eq.symm
  have hstageDirectDomain :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        Model.internalLStageAtFormula (stageAssignment index stage) := by
    have hrenamed :=
      (Model.satisfiesIn_rename (domain : Set ZFSet.{u})
        Model.internalLStageAtFormula
        Model.constructibleInternalStageRename
        (snoc (snoc (snoc fixed x) index) stage)).mp hstageFormula
    rw [constructibleStageRename_assignment x index stage] at hrenamed
    exact hrenamed
  have hstageParamsDomain : forall i,
      stageAssignment index stage i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun i14 => ?_) i
    · rw [show Fin.last 14 = (14 : Fin 15) by rfl,
        stageAssignment_stage]
      exact hstageDomain
    · refine Fin.lastCases ?_ (fun i13 => ?_) i14
      · rw [show (Fin.last 13).castSucc = (13 : Fin 15) by rfl,
          stageAssignment_index]
        exact hindexDomain
      · simpa [stageAssignment, fixed] using hfixedDomain i13
  have hstageThetaFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        Model.internalLStageAtFormula (stageAssignment index stage) :=
    (h.satisfactionAbsolute Model.internalLStageAtFormula
      (stageAssignment index stage) hstageParamsDomain).mp
      hstageDirectDomain
  have hstageEq : stage = LStageZF alpha := by
    apply stage_eq_of_satisfiesIn h alpha
      (h.subset_stage (by simpa only [← hindexEq] using hindexDomain)) stage
      (h.subset_stage hstageDomain)
    simpa only [← hindexEq] using hstageThetaFormula
  refine ⟨alpha, ?_, ?_⟩
  · simpa only [← hindexEq] using hindexDomain
  · simpa only [← hstageEq] using hxStage

/-! ## Bounded stage witnesses for the limit step -/







private theorem boundedStageInternalRename_assignment
    (x bound index stage : ZFSet.{u}) :
    (fun i => boundedStageWitnessAssignment x bound index stage
      (boundedStageInternalRename i)) =
      stageAssignment index stage := by
  funext i
  refine Fin.lastCases ?_ (fun i14 => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun i13 => ?_) i14
    · rfl
    · have hrename :
          boundedStageInternalRename i13.castSucc.castSucc =
            i13.castSucc.castSucc.castSucc.castSucc := by
          simp only [boundedStageInternalRename, Fin.lastCases_castSucc]
          apply Fin.ext
          rfl
      rw [hrename]
      simp [boundedStageWitnessAssignment, boundedStageParameters,
        stageAssignment]



/-- At a limit index in the hull, every hull element of that level already
belongs to an earlier level whose index and level are both in the hull. -/
private theorem exists_bounded_stage
    (h : CondensationHull theta domain)
    {gamma : Ordinal.{u}} (hgammaLimit : Order.IsSuccLimit gamma)
    (hgamma : gamma.toZFSet ∈ domain)
    {x : ZFSet.{u}} (hxDomain : x ∈ domain)
    (hxStage : x ∈ LStageZF gamma) :
    exists delta : Ordinal.{u},
      delta < gamma ∧ delta.toZFSet ∈ domain ∧
        LStageZF delta ∈ domain ∧ x ∈ LStageZF delta := by
  classical
  rcases (mem_LStageZF_limit_iff hgammaLimit).mp hxStage with
    ⟨delta, hdeltaGamma, hxDelta⟩
  have hgammaTheta : gamma.toZFSet ∈ LStageZF theta :=
    h.subset_stage hgamma
  have hgammaLtTheta : gamma < theta := by
    have hrank := (ordinal_stage_invariants theta).1
      (ZFSet.isOrdinal_toZFSet gamma) hgammaTheta
    have heq : gamma.toZFSet.rank = gamma := by
      apply Ordinal.toZFSet_injective
      exact (ZFSet.isOrdinal_toZFSet gamma).toZFSet_rank_eq
    simpa only [heq] using hrank
  have hdeltaTheta : delta.toZFSet ∈ LStageZF theta := by
    apply (ordinal_stage_invariants theta).2
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (hdeltaGamma.trans hgammaLtTheta)
  have hLDeltaTheta : LStageZF delta ∈ LStageZF theta :=
    LStageZF_mem_of_lt (hdeltaGamma.trans hgammaLtTheta)
  rcases Model.exists_internalLStageIn_condensationReflectionLevel
      h.reflection delta hdeltaTheta with
    ⟨stage, hstageTheta, hstageSat⟩
  have hstageEq : stage = LStageZF delta :=
    stage_eq_of_satisfiesIn h delta hdeltaTheta stage hstageTheta
      (by simpa [stageAssignment] using hstageSat)
  subst stage
  let params := boundedStageParameters x gamma.toZFSet
  let full :=
    boundedStageWitnessAssignment x gamma.toZFSet
      delta.toZFSet (LStageZF delta)
  have hfullTheta : forall i, full i ∈ LStageZF theta := by
    intro i
    refine Fin.lastCases ?_ (fun i16 => ?_) i
    · change LStageZF delta ∈ LStageZF theta
      exact hLDeltaTheta
    · refine Fin.lastCases ?_ (fun i15 => ?_) i16
      · change delta.toZFSet ∈ LStageZF theta
        exact hdeltaTheta
      · refine Fin.lastCases ?_ (fun i14 => ?_) i15
        · change gamma.toZFSet ∈ LStageZF theta
          exact hgammaTheta
        · refine Fin.lastCases ?_ (fun i13 => ?_) i14
          · change x ∈ LStageZF theta
            exact h.subset_stage hxDomain
          · simpa [full, boundedStageWitnessAssignment,
              boundedStageParameters] using h.reflection.2.1 i13
  have hordinalFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        (Model.ordinalAt (15 : Fin 17)) full :=
    (satisfiesIn_ordinalAt_iff (LStageZF_isTransitive theta)
      (15 : Fin 17) full hfullTheta).mpr
      (ZFSet.isOrdinal_toZFSet delta)
  have hstageFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        (FOFormula.rename boundedStageInternalRename
          Model.internalLStageAtFormula) full := by
    rw [Model.satisfiesIn_rename,
      boundedStageInternalRename_assignment]
    simpa [stageAssignment] using hstageSat
  have hformulaTheta :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        boundedStageContainsFormula params := by
    refine ⟨delta.toZFSet, hdeltaTheta,
      LStageZF delta, hLDeltaTheta, ?_, hordinalFormula,
      hstageFormula, ?_⟩
    · change delta.toZFSet ∈ gamma.toZFSet
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hdeltaGamma
    · exact hxDelta
  have hparamsDomain : forall i, params i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun i14 => ?_) i
    · change gamma.toZFSet ∈ domain
      exact hgamma
    · refine Fin.lastCases ?_ (fun i13 => ?_) i14
      · change x ∈ domain
        exact hxDomain
      · simpa [params, boundedStageParameters] using h.fixed_mem i13
  have hformulaDomain :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        boundedStageContainsFormula params :=
    (h.satisfactionAbsolute boundedStageContainsFormula params
      hparamsDomain).mpr hformulaTheta
  rcases hformulaDomain with
    ⟨index, hindexDomain, stage, hstageDomain,
      hindexBound, hindexFormula, hstageFormulaDomain, hxStage'⟩
  change index ∈ domain at hindexDomain
  change stage ∈ domain at hstageDomain
  change index ∈ gamma.toZFSet at hindexBound
  change x ∈ stage at hxStage'
  let full' :=
    boundedStageWitnessAssignment x gamma.toZFSet index stage
  have hfull'Domain : forall i, full' i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun i16 => ?_) i
    · change stage ∈ domain
      exact hstageDomain
    · refine Fin.lastCases ?_ (fun i15 => ?_) i16
      · change index ∈ domain
        exact hindexDomain
      · refine Fin.lastCases ?_ (fun i14 => ?_) i15
        · change gamma.toZFSet ∈ domain
          exact hgamma
        · refine Fin.lastCases ?_ (fun i13 => ?_) i14
          · change x ∈ domain
            exact hxDomain
          · simpa [full', boundedStageWitnessAssignment,
              boundedStageParameters] using h.fixed_mem i13
  have hindexThetaFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        (Model.ordinalAt (15 : Fin 17)) full' :=
    (h.satisfactionAbsolute (Model.ordinalAt (15 : Fin 17)) full'
      hfull'Domain).mp (by
        simpa [full', params, boundedStageWitnessAssignment] using
          hindexFormula)
  have hindexOrdinal : index.IsOrdinal :=
    (satisfiesIn_ordinalAt_iff (LStageZF_isTransitive theta)
      (15 : Fin 17) full'
      (fun i => h.subset_stage (hfull'Domain i))).mp
      hindexThetaFormula
  let delta' : Ordinal.{u} := index.rank
  have hindexEq : index = delta'.toZFSet :=
    hindexOrdinal.toZFSet_rank_eq.symm
  have hstageDirectDomain :
      Model.SatisfiesIn (domain : Set ZFSet.{u})
        Model.internalLStageAtFormula (stageAssignment index stage) := by
    have hrenamed :=
      (Model.satisfiesIn_rename (domain : Set ZFSet.{u})
        Model.internalLStageAtFormula boundedStageInternalRename
        full').mp (by
          simpa [full', params, boundedStageWitnessAssignment] using
            hstageFormulaDomain)
    rw [boundedStageInternalRename_assignment] at hrenamed
    exact hrenamed
  have hstageParamsDomain : forall i,
      stageAssignment index stage i ∈ domain := by
    intro i
    refine Fin.lastCases ?_ (fun i14 => ?_) i
    · rw [show Fin.last 14 = (14 : Fin 15) by rfl,
        stageAssignment_stage]
      exact hstageDomain
    · refine Fin.lastCases ?_ (fun i13 => ?_) i14
      · rw [show (Fin.last 13).castSucc = (13 : Fin 15) by rfl,
          stageAssignment_index]
        exact hindexDomain
      · simpa [stageAssignment] using h.fixed_mem i13
  have hstageThetaFormula :
      Model.SatisfiesIn (LStageZF theta : Set ZFSet.{u})
        Model.internalLStageAtFormula (stageAssignment index stage) :=
    (h.satisfactionAbsolute Model.internalLStageAtFormula
      (stageAssignment index stage) hstageParamsDomain).mp
      hstageDirectDomain
  have hstageEq' : stage = LStageZF delta' := by
    apply stage_eq_of_satisfiesIn h delta'
      (h.subset_stage (by simpa only [← hindexEq] using hindexDomain))
      stage (h.subset_stage hstageDomain)
    simpa only [← hindexEq] using hstageThetaFormula
  refine ⟨delta', ?_, ?_, ?_, ?_⟩
  · exact Ordinal.toZFSet_mem_toZFSet_iff.mp
      (by simpa only [← hindexEq] using hindexBound)
  · simpa only [← hindexEq] using hindexDomain
  · simpa only [← hstageEq'] using hstageDomain
  · simpa only [← hstageEq'] using hxStage'

/-- The bounded formula construction supplies exactly the witness interface
used by the abstract limit-collapse theorem. -/
private theorem hasSmallerInternalLStageWitnesses
    (h : CondensationHull theta domain)
    {limit : Ordinal.{u}} (hlimit : Order.IsSuccLimit limit)
    (hlimitDomain : limit.toZFSet ∈ domain) :
    HasSmallerInternalLStageWitnesses domain limit := by
  intro x hxDomain hxLimit
  rcases exists_bounded_stage h hlimit hlimitDomain hxDomain hxLimit with
    ⟨beta, hbetaLimit, hbetaDomain, _hstageDomain, hxBeta⟩
  exact ⟨beta, hbetaLimit, hbetaDomain, hxBeta⟩

/-- Assembly lemma for stage compatibility.  Its three functional inputs are
proved from full elementarity and from the separate `DefZF`-collapse theorem;
the final condensation theorem below does not expose them as assumptions. -/
private theorem collapseStageCompatibleAt_of_interfaces
    (h : CondensationHull theta domain)
    (hcommutes : CollapseDefZFCommutes domain)
    (hpredecessor : forall alpha : Ordinal.{u},
      (Order.succ alpha).toZFSet ∈ domain -> alpha.toZFSet ∈ domain)
    (hlimitImage : forall limit : Ordinal.{u},
      Order.IsSuccLimit limit -> limit.toZFSet ∈ domain ->
        Order.IsSuccLimit (collapseOrdinal domain limit)) :
    forall alpha : Ordinal.{u}, alpha.toZFSet ∈ domain ->
      CollapseStageCompatibleAt domain alpha := by
  intro alpha
  induction alpha using Ordinal.limitRecOn with
  | zero =>
      intro _hzero
      exact collapseStageCompatibleAt_zero domain
  | add_one alpha ih =>
      intro hsuccessor
      have halphaDomain : alpha.toZFSet ∈ domain :=
        hpredecessor alpha hsuccessor
      have hstageDomain : LStageZF alpha ∈ domain :=
        h.stage_mem alpha halphaDomain
      have hnextStageDomain : DefZF (LStageZF alpha) ∈ domain := by
        rw [← LStageZF_succ]
        exact h.stage_mem (Order.succ alpha) hsuccessor
      change collapse domain (LStageZF (Order.succ alpha)) =
        LStageZF (collapseOrdinal domain (Order.succ alpha))
      rw [LStageZF_succ, hcommutes hstageDomain hnextStageDomain,
        ih halphaDomain, collapseOrdinal_succ halphaDomain,
        LStageZF_succ]
  | limit limit hlimit ih =>
      intro hlimitDomain
      apply collapseStageCompatibleAt_limit
        (hlimitImage limit hlimit hlimitDomain)
        (h.hasSmallerInternalLStageWitnesses hlimit hlimitDomain)
      intro beta hbeta hbetaDomain
      exact ih beta hbeta hbetaDomain

/-- Stage compatibility transports the hull's stage coverage to its
transitive collapse. -/
private theorem internallyStageCovered_range_of_stageCompatible
    (h : CondensationHull theta domain)
    (hstage : forall alpha : Ordinal.{u}, alpha.toZFSet ∈ domain ->
      CollapseStageCompatibleAt domain alpha) :
    InternallyStageCovered (range domain) := by
  intro z hzRange
  rcases mem_range_iff.mp hzRange with ⟨x, hxDomain, hcollapse⟩
  rcases h.internallyStageCovered x hxDomain with
    ⟨alpha, halphaDomain, hxStage⟩
  refine ⟨collapseOrdinal domain alpha, ?_, ?_⟩
  · apply mem_range_iff.mpr
    refine ⟨alpha.toZFSet, halphaDomain, ?_⟩
    exact (collapseOrdinal_toZFSet domain alpha).symm
  · have hmemCollapse :
        collapse domain x ∈ collapse domain (LStageZF alpha) :=
      mem_collapse_iff.mpr ⟨x, hxStage, hxDomain, rfl⟩
    rw [hstage alpha halphaDomain] at hmemCollapse
    simpa only [hcollapse] using hmemCollapse

/-- Stage compatibility also shows that every stage indexed by an ordinal of
the transitive collapse is itself an element of that collapse. -/
private theorem containsInternalLStages_range_of_stageCompatible
    (h : CondensationHull theta domain)
    (hstage : forall alpha : Ordinal.{u}, alpha.toZFSet ∈ domain ->
      CollapseStageCompatibleAt domain alpha) :
    ContainsInternalLStages (range domain) := by
  intro alpha halphaRange
  rcases mem_range_iff.mp halphaRange with
    ⟨index, hindexDomain, hindexCollapse⟩
  have hindexOrdinal : index.IsOrdinal :=
    (isOrdinal_iff_collapse_isOrdinal_of_satisfactionAbsolute
      h.isExtensional h.subset_stage (LStageZF_isTransitive theta)
      h.satisfactionAbsolute hindexDomain).mpr
      (hindexCollapse ▸ ZFSet.isOrdinal_toZFSet alpha)
  let beta : Ordinal.{u} := index.rank
  have hindexEq : index = beta.toZFSet :=
    hindexOrdinal.toZFSet_rank_eq.symm
  have hbetaDomain : beta.toZFSet ∈ domain := by
    simpa only [← hindexEq] using hindexDomain
  have hcollapsedBeta : collapseOrdinal domain beta = alpha := by
    apply Ordinal.toZFSet_injective
    rw [collapseOrdinal_toZFSet, ← hindexEq]
    exact hindexCollapse
  have hstageDomain : LStageZF beta ∈ domain :=
    h.stage_mem beta hbetaDomain
  apply mem_range_iff.mpr
  refine ⟨LStageZF beta, hstageDomain, ?_⟩
  rw [hstage beta hbetaDomain, hcollapsedBeta]

/-- Once stage compatibility is available, the abstract condensation core
identifies the collapse range with the level at its ordinal height. -/
private theorem range_eq_LStageZF_ordinalHeight_of_stageCompatible
    (h : CondensationHull theta domain)
    (hstage : forall alpha : Ordinal.{u}, alpha.toZFSet ∈ domain ->
      CollapseStageCompatibleAt domain alpha) :
    range domain = LStageZF (ordinalHeight (range domain)) := by
  apply eq_LStageZF_ordinalHeight_of_condensationCore
  · exact range_isTransitive domain
  · exact ordinalSuccessorClosed_range_of_elementary_LStage
      h.reflection.1 h.isExtensional h.subset_stage
        h.satisfactionAbsolute
  · exact h.internallyStageCovered_range_of_stageCompatible hstage
  · exact h.containsInternalLStages_range_of_stageCompatible hstage

/-- Full elementarity supplies all interfaces in the transfinite stage
compatibility proof.  In particular, successor compatibility is the theorem
`collapse_DefZF_eq_DefZF_collapse`, not an additional assumption. -/
private theorem collapseStageCompatible
    (h : CondensationHull theta domain) :
    forall alpha : Ordinal.{u}, alpha.toZFSet ∈ domain ->
      CollapseStageCompatibleAt domain alpha := by
  have hcommutes : CollapseDefZFCommutes domain := by
    intro a ha hDef
    exact collapse_DefZF_eq_DefZF_collapse h.subset_stage
      (LStageZF_isTransitive theta) h.satisfactionAbsolute ha hDef
  have hpredecessor : forall alpha : Ordinal.{u},
      (Order.succ alpha).toZFSet ∈ domain -> alpha.toZFSet ∈ domain := by
    intro alpha hsuccessor
    exact ordinalPredecessor_mem_of_succ_mem h.subset_stage
      (LStageZF_isTransitive theta) h.satisfactionAbsolute hsuccessor
  have hsourceSuccessor : SourceOrdinalSuccessorClosed domain := by
    apply sourceOrdinalSuccessorClosed_of_satisfactionAbsolute
      h.subset_stage (LStageZF_isTransitive theta)
        h.satisfactionAbsolute
    intro x hxDomain _hxOrdinal
    exact insert_self_mem_LStageZF_of_isSuccLimit h.reflection.1
      (h.subset_stage hxDomain)
  have hempty : (∅ : ZFSet.{u}) ∈ domain := by
    have hfixed := h.fixed_mem (2 : Fin 13)
    rw [Model.stageHistoryFixedParameters_empty] at hfixed
    change (∅ : ZFSet.{u}) ∈ domain at hfixed
    exact hfixed
  have hlimitImage : forall limit : Ordinal.{u},
      Order.IsSuccLimit limit -> limit.toZFSet ∈ domain ->
        Order.IsSuccLimit (collapseOrdinal domain limit) := by
    intro limit hlimit _hlimitDomain
    exact collapseOrdinal_isSuccLimit_of_source_closed
      hlimit hempty hsourceSuccessor
  exact h.collapseStageCompatibleAt_of_interfaces hcommutes
    hpredecessor hlimitImage

/-- The full constructible Condensation Lemma for a set-sized fully
elementary hull of a condensation reflection level. -/
private theorem condensation
    (h : CondensationHull theta domain) :
    range domain = LStageZF (ordinalHeight (range domain)) :=
  h.range_eq_LStageZF_ordinalHeight_of_stageCompatible
    h.collapseStageCompatible





end CondensationHull

end

end MostowskiCollapse

end Constructible

end
end GCHSource_Work_CUGCH_Condensation

/- Source module: Solutions.Work_CUGCH_Hartogs -/
section GCHSource_Work_CUGCH_Hartogs
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/






/-!
# Internal injections and Hartogs numbers

This file formulates Hartogs' construction entirely inside a membership
structure.  Injections are represented by sets of Kuratowski pairs, so an
injection in `LCarrier` is required to have a graph which itself belongs to
`L`.  Ambient cardinal comparison is used only to show that the search for
an obstruction is nonempty; the least obstruction and its specification use
only internally represented injection graphs.
-/

section

universe u

open scoped Cardinal

namespace Constructible.ContinuumFormula

/-! ## Semantic relations -/













/-- Internal equinumerosity gives an internal injection. -/
private theorem Equinumerous.injects {A : Type u} {E : A → A → Prop}
    {domain codomain : A} (h : Equinumerous E domain codomain) :
    Injects E domain codomain := by
  rcases h with ⟨graph, hgraph⟩
  exact ⟨graph, hgraph.toIsInjection⟩









private theorem Injects.cardinalMk_le
    {A : Type u} {E : A → A → Prop} {domain codomain : A}
    (h : Injects E domain codomain) :
    #(RelationCarrier E domain) ≤ #(RelationCarrier E codomain) := by
  rcases h with ⟨graph, hgraph⟩
  exact Cardinal.mk_le_of_injective hgraph.toFun_injective





/-! ## The internal Hartogs number of a constructible set -/







private theorem ordinalLCarrier_isVonNeumannOrdinal (alpha : Ordinal.{u}) :
    IsVonNeumannOrdinal Constructible.Model.lCarrierMem
      (Constructible.Model.ordinalLCarrier alpha) :=
  (isVonNeumannOrdinal_lCarrier_iff _).mpr
    (ZFSet.isOrdinal_toZFSet alpha)

private theorem not_injects_externalHartogsBound
    (base : Constructible.Model.LCarrier.{u}) :
    ¬Injects Constructible.Model.lCarrierMem
      (Constructible.Model.ordinalLCarrier (externalHartogsBound base))
      base := by
  intro hinjects
  have hinternal := hinjects.cardinalMk_le
  change
    #(Constructible.Model.InternalCarrier
        (Constructible.Model.ordinalLCarrier (externalHartogsBound base))) ≤
      #(Constructible.Model.InternalCarrier base) at hinternal
  have hraw :
      #(ZFCarrier
          (Constructible.Model.ordinalLCarrier
            (externalHartogsBound base)).1) ≤
        #(ZFCarrier base.1) := by
    calc
      #(ZFCarrier
          (Constructible.Model.ordinalLCarrier
            (externalHartogsBound base)).1) =
          #(Constructible.Model.InternalCarrier
            (Constructible.Model.ordinalLCarrier
              (externalHartogsBound base))) :=
        Cardinal.mk_congr
          (Constructible.Godel.RudimentaryTerm.zfCarrierInternalEquiv
            (Constructible.Model.ordinalLCarrier
              (externalHartogsBound base)))
      _ ≤ #(Constructible.Model.InternalCarrier base) := hinternal
      _ = #(ZFCarrier base.1) :=
        Cardinal.mk_congr
          (Constructible.Godel.RudimentaryTerm.zfCarrierInternalEquiv base).symm
  have hlift :
      Cardinal.lift
          ((externalHartogsBound base).toZFSet.card) ≤
        Cardinal.lift (base.1.card) := by
    simpa only [Constructible.Model.ordinalLCarrier_val,
      ZFSet.cardinalMk_coe_sort] using hraw
  have hcard :
      (externalHartogsBound base).card ≤ base.1.card := by
    rw [Ordinal.card_toZFSet] at hlift
    exact Cardinal.lift_le.mp hlift
  rw [externalHartogsBound, Cardinal.card_ord] at hcard
  exact (Order.lt_succ base.1.card).2 hcard



private theorem internalHartogsObstructions_nonempty
    (base : Constructible.Model.LCarrier.{u}) :
    (internalHartogsObstructions base).Nonempty := by
  exact ⟨externalHartogsBound base,
    not_injects_externalHartogsBound base⟩





private theorem internalHartogsOrdinal_is_obstruction
    (base : Constructible.Model.LCarrier.{u}) :
    internalHartogsOrdinal base ∈ internalHartogsObstructions base := by
  exact csInf_mem (internalHartogsObstructions_nonempty base)

/-- The least obstruction has exactly the internal Hartogs property. -/
private theorem internalHartogsLCarrier_isHartogsNumber
    (base : Constructible.Model.LCarrier.{u}) :
    IsHartogsNumber Constructible.Model.lCarrierMem base
      (internalHartogsLCarrier base) := by
  refine ⟨ordinalLCarrier_isVonNeumannOrdinal _, ?_, ?_⟩
  · exact internalHartogsOrdinal_is_obstruction base
  · intro alpha halpha
    obtain ⟨beta, hbeta, hvalue⟩ :=
      Ordinal.mem_toZFSet_iff.mp halpha
    have halphaEq :
        alpha = Constructible.Model.ordinalLCarrier beta := by
      apply Subtype.ext
      exact hvalue.symm
    rw [halphaEq]
    by_contra hnotInjects
    have hle : internalHartogsOrdinal base ≤ beta :=
      csInf_le' hnotInjects
    exact (not_le_of_gt hbeta) hle



/-! ## Object-language formulas -/

















end Constructible.ContinuumFormula

end
end GCHSource_Work_CUGCH_Hartogs

/- Source module: Solutions.Work_CUGCH_InternalInjections -/
section GCHSource_Work_CUGCH_InternalInjections
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Internally represented injections in the constructible universe

This file develops the elementary algebra of injection graphs whose graph is
itself an element of `L`.  In particular, inverse and composite graphs are
obtained by Separation from fixed first-order definitions.  No ambient
function is used as a witness for an internal injection.
-/

section

universe u

namespace Constructible.ContinuumFormula

/-! ## Absoluteness of Kuratowski graph semantics -/







/-! ## Definable identity, converse, and composition graphs -/

























private theorem exists_identityGraph_lCarrier
    (domain : Constructible.Model.LCarrier.{u}) :
    ∃ graph : Constructible.Model.LCarrier.{u},
      IsGraphBetween Constructible.Model.lCarrierMem graph domain domain ∧
        ∀ x y : Constructible.Model.LCarrier.{u},
          GraphValue Constructible.Model.lCarrierMem graph x y ↔
            x.1 ∈ domain.1 ∧ y = x := by
  rcases Constructible.Model.exists_definableRelationGraph_with_support
      identityGraphPredicate
      (fun i : Fin 0 => Fin.elim0 i) domain with
    ⟨graph, hsupport, hrelation⟩
  have hvalue : ∀ x y : Constructible.Model.LCarrier.{u},
      GraphValue Constructible.Model.lCarrierMem graph x y ↔
        x.1 ∈ domain.1 ∧ y = x := by
    intro x y
    rw [graphValue_lCarrier_iff_graphRel, hrelation]
    constructor
    · rintro ⟨hx, _hy, hxy⟩
      exact ⟨hx, (satisfies_identityGraphPredicate x y).mp hxy |>.symm⟩
    · rintro ⟨hx, hxy⟩
      subst y
      exact ⟨hx, hx, (satisfies_identityGraphPredicate x x).mpr rfl⟩
  refine ⟨graph, ?_, hvalue⟩
  intro pair hpair
  rcases hsupport pair hpair with
    ⟨x, y, hx, hy, hpairEq, hxy⟩
  refine ⟨x, hx, y, hy, ?_⟩
  exact (isKuratowskiPairOf_lCarrier_iff pair x y).mpr hpairEq



private theorem injects_of_subset_lCarrier
    {domain codomain : Constructible.Model.LCarrier.{u}}
    (hsubset : ∀ x : Constructible.Model.LCarrier.{u},
      x.1 ∈ domain.1 → x.1 ∈ codomain.1) :
    Injects Constructible.Model.lCarrierMem domain codomain := by
  rcases exists_identityGraph_lCarrier domain with
    ⟨graph, hbetween, hvalue⟩
  refine ⟨graph, ?_, ?_, ?_⟩
  · intro pair hpair
    rcases hbetween pair hpair with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hsubset y hy, hxy⟩
  · intro x hx
    refine ⟨x, hsubset x hx, (hvalue x x).mpr ⟨hx, rfl⟩, ?_⟩
    intro z _hz hzValue
    exact (hvalue x z).mp hzValue |>.2
  · intro y _hy x hx hxy z hz hzy
    have hyx : y = x := (hvalue x y).mp hxy |>.2
    have hyz : y = z := (hvalue z y).mp hzy |>.2
    exact hyz.symm.trans hyx

private theorem exists_compositionGraph_lCarrier
    {first second domain middle codomain :
      Constructible.Model.LCarrier.{u}}
    (hfirst : IsGraphBetween Constructible.Model.lCarrierMem
      first domain middle)
    (hsecond : IsGraphBetween Constructible.Model.lCarrierMem
      second middle codomain) :
    ∃ graph : Constructible.Model.LCarrier.{u},
      IsGraphBetween Constructible.Model.lCarrierMem
        graph domain codomain ∧
      ∀ x y : Constructible.Model.LCarrier.{u},
        GraphValue Constructible.Model.lCarrierMem graph x y ↔
          ∃ z : Constructible.Model.LCarrier.{u},
            GraphValue Constructible.Model.lCarrierMem first x z ∧
              GraphValue Constructible.Model.lCarrierMem second z y := by
  let container := unionLCarrier domain codomain
  rcases Constructible.Model.exists_definableRelationGraph_with_support
      compositionGraphPredicate ![first, second] container with
    ⟨graph, hsupport, hrelation⟩
  have hvalue : ∀ x y : Constructible.Model.LCarrier.{u},
      GraphValue Constructible.Model.lCarrierMem graph x y ↔
        ∃ z : Constructible.Model.LCarrier.{u},
          GraphValue Constructible.Model.lCarrierMem first x z ∧
            GraphValue Constructible.Model.lCarrierMem second z y := by
    intro x y
    rw [graphValue_lCarrier_iff_graphRel, hrelation]
    constructor
    · rintro ⟨_hx, _hy, hformula⟩
      exact (satisfies_compositionGraphPredicate first second x y).mp
        hformula
    · rintro ⟨z, hxz, hzy⟩
      have hx := (hfirst.graphValue_mem_lCarrier hxz).1
      have hy := (hsecond.graphValue_mem_lCarrier hzy).2
      refine ⟨?_, ?_, ?_⟩
      · exact (mem_unionLCarrier_iff domain codomain x).mpr (Or.inl hx)
      · exact (mem_unionLCarrier_iff domain codomain y).mpr (Or.inr hy)
      · exact (satisfies_compositionGraphPredicate first second x y).mpr
          ⟨z, hxz, hzy⟩
  refine ⟨graph, ?_, hvalue⟩
  intro pair hpair
  rcases hsupport pair hpair with
    ⟨x, y, _hxContainer, _hyContainer, hpairEq, hformula⟩
  rcases (satisfies_compositionGraphPredicate first second x y).mp
      hformula with ⟨z, hxz, hzy⟩
  have hx := (hfirst.graphValue_mem_lCarrier hxz).1
  have hy := (hsecond.graphValue_mem_lCarrier hzy).2
  exact ⟨x, hx, y, hy,
    (isKuratowskiPairOf_lCarrier_iff pair x y).mpr hpairEq⟩

private theorem Injects.trans_lCarrier
    {domain middle codomain : Constructible.Model.LCarrier.{u}}
    (hfirst : Injects Constructible.Model.lCarrierMem domain middle)
    (hsecond : Injects Constructible.Model.lCarrierMem middle codomain) :
    Injects Constructible.Model.lCarrierMem domain codomain := by
  rcases hfirst with ⟨first, hfirst⟩
  rcases hsecond with ⟨second, hsecond⟩
  rcases exists_compositionGraph_lCarrier hfirst.1 hsecond.1 with
    ⟨graph, hbetween, hvalue⟩
  refine ⟨graph, hbetween, ?_, ?_⟩
  · intro x hx
    rcases hfirst.2.1 x hx with ⟨y, hy, hxy, hyUnique⟩
    rcases hsecond.2.1 y hy with ⟨z, hz, hyz, hzUnique⟩
    refine ⟨z, hz, (hvalue x z).mpr ⟨y, hxy, hyz⟩, ?_⟩
    intro z' hz' hxz'
    rcases (hvalue x z').mp hxz' with ⟨y', hxy', hy'z'⟩
    have hy' := (hfirst.1.graphValue_mem_lCarrier hxy').2
    have hyEq : y' = y := hyUnique y' hy' hxy'
    subst y'
    exact hzUnique z' hz' hy'z'
  · intro z hz x hx hxz x' hx' hx'z
    rcases (hvalue x z).mp hxz with ⟨y, hxy, hyz⟩
    rcases (hvalue x' z).mp hx'z with ⟨y', hx'y', hy'z⟩
    have hy := (hfirst.1.graphValue_mem_lCarrier hxy).2
    have hy' := (hfirst.1.graphValue_mem_lCarrier hx'y').2
    have hyEq : y' = y :=
      hsecond.2.2 z hz y hy hyz y' hy' hy'z
    subst y'
    exact hfirst.2.2 y hy x hx hxy x' hx' hx'y'

private theorem exists_converseGraph_lCarrier
    {graph domain codomain : Constructible.Model.LCarrier.{u}}
    (hgraph : IsGraphBetween Constructible.Model.lCarrierMem
      graph domain codomain) :
    ∃ converse : Constructible.Model.LCarrier.{u},
      IsGraphBetween Constructible.Model.lCarrierMem
        converse codomain domain ∧
      ∀ x y : Constructible.Model.LCarrier.{u},
        GraphValue Constructible.Model.lCarrierMem converse x y ↔
          GraphValue Constructible.Model.lCarrierMem graph y x := by
  let container := unionLCarrier codomain domain
  rcases Constructible.Model.exists_definableRelationGraph_with_support
      converseGraphPredicate ![graph] container with
    ⟨converse, hsupport, hrelation⟩
  have hvalue : ∀ x y : Constructible.Model.LCarrier.{u},
      GraphValue Constructible.Model.lCarrierMem converse x y ↔
        GraphValue Constructible.Model.lCarrierMem graph y x := by
    intro x y
    rw [graphValue_lCarrier_iff_graphRel, hrelation]
    constructor
    · rintro ⟨_hx, _hy, hformula⟩
      exact (satisfies_converseGraphPredicate graph x y).mp hformula
    · intro hyx
      have hmem := hgraph.graphValue_mem_lCarrier hyx
      refine ⟨?_, ?_, ?_⟩
      · exact (mem_unionLCarrier_iff codomain domain x).mpr
          (Or.inl hmem.2)
      · exact (mem_unionLCarrier_iff codomain domain y).mpr
          (Or.inr hmem.1)
      · exact (satisfies_converseGraphPredicate graph x y).mpr hyx
  refine ⟨converse, ?_, hvalue⟩
  intro pair hpair
  rcases hsupport pair hpair with
    ⟨x, y, _hxContainer, _hyContainer, hpairEq, hformula⟩
  have hyx := (satisfies_converseGraphPredicate graph x y).mp hformula
  have hmem := hgraph.graphValue_mem_lCarrier hyx
  exact ⟨x, hmem.2, y, hmem.1,
    (isKuratowskiPairOf_lCarrier_iff pair x y).mpr hpairEq⟩

private theorem Equinumerous.symm_lCarrier
    {domain codomain : Constructible.Model.LCarrier.{u}}
    (h : Equinumerous Constructible.Model.lCarrierMem domain codomain) :
    Equinumerous Constructible.Model.lCarrierMem codomain domain := by
  rcases h with ⟨graph, hgraph⟩
  rcases exists_converseGraph_lCarrier hgraph.1 with
    ⟨converse, hbetween, hvalue⟩
  refine ⟨converse, hbetween, ?_, ?_⟩
  · intro x hx
    rcases hgraph.2.2 x hx with ⟨y, hy, hyx, hyUnique⟩
    refine ⟨y, hy, (hvalue x y).mpr hyx, ?_⟩
    intro z hz hxz
    exact hyUnique z hz ((hvalue x z).mp hxz)
  · intro y hy
    rcases hgraph.2.1 y hy with ⟨x, hx, hyx, hxUnique⟩
    refine ⟨x, hx, (hvalue x y).mpr hyx, ?_⟩
    intro z hz hzy
    exact hxUnique z hz ((hvalue z y).mp hzy)

/-! ## Hartogs numbers are internal cardinals -/



end Constructible.ContinuumFormula

end
end GCHSource_Work_CUGCH_InternalInjections

/- Source module: Solutions.Work_CUGCH_InternalMostowskiCollapse -/
section GCHSource_Work_CUGCH_InternalMostowskiCollapse
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/




/-!
# Internalizing a set-sized Mostowski collapse

`MostowskiCollapse.collapse` is an external well-founded recursion on actual
`ZFSet`s.  Consequently its range and graph are actual `ZFSet`s, but that fact
alone does not show that either set belongs to `L`.

This file isolates the exact bridge needed for that internalization.  A
`CollapseFormulaSpec` records a fixed first-order formula which is sound for
the external collapse and has an output in `L` for every member of the
domain.  Replacement then constructs the range in `L`, and Separation
constructs the Kuratowski-pair graph in `L`.

The remaining obligation in a full condensation proof is therefore explicit:
one must prove the `complete` field of `CollapseFormulaSpec`, normally from
the well-founded-recursion theorem of ZF.  No form of Condensation is assumed
in this file.
-/

section

universe u

namespace Constructible

namespace MostowskiCollapse

noncomputable section









end

end MostowskiCollapse

namespace Model

noncomputable section

local notation "LMem" => lCarrierMem

/-! ## The first-order internalization interface -/



/-! A fully explicit sanity-check instance: collapse of a transitive set. -/













/-! ## Packaged internal range and graph -/













/-! ## Consequences of an internalized collapse -/







private theorem InternalizedCollapse.isGraphBetween
    {domain : LCarrier.{u}} (w : InternalizedCollapse domain) :
    Constructible.ContinuumFormula.IsGraphBetween LMem
      w.graphCarrier domain w.rangeCarrier := by
  intro pair hpair
  have hraw : pair.1 ∈ MostowskiCollapse.graph domain.1 := by
    change pair.1 ∈ w.graphCarrier.1 at hpair
    rw [w.graph_val] at hpair
    exact hpair
  rcases MostowskiCollapse.mem_graph_iff.mp hraw with
    ⟨x, hx, hpairEq⟩
  let xL : LCarrier.{u} := ⟨x, mem_L_of_mem hx domain.2⟩
  have hcollapseRange :
      MostowskiCollapse.collapse domain.1 x ∈ w.rangeCarrier.1 := by
    rw [w.range_val]
    exact MostowskiCollapse.mem_range_iff.mpr ⟨x, hx, rfl⟩
  let yL : LCarrier.{u} :=
    ⟨MostowskiCollapse.collapse domain.1 x,
      mem_L_of_mem hcollapseRange w.rangeCarrier.2⟩
  refine ⟨xL, hx, yL, hcollapseRange, ?_⟩
  apply (Constructible.ContinuumFormula.isKuratowskiPairOf_lCarrier_iff
    pair xL yL).mpr
  exact hpairEq.symm

/-- The internal collapse graph is a bijection onto the internal range. -/
private theorem InternalizedCollapse.isBijection
    {domain : LCarrier.{u}} (w : InternalizedCollapse domain)
    (hextensional : MostowskiCollapse.IsExtensional domain.1) :
    Constructible.ContinuumFormula.IsBijection LMem
      w.graphCarrier domain w.rangeCarrier := by
  refine ⟨w.isGraphBetween, ?_, ?_⟩
  · intro x hx
    have hcollapseRange :
        MostowskiCollapse.collapse domain.1 x.1 ∈ w.rangeCarrier.1 := by
      rw [w.range_val]
      exact MostowskiCollapse.mem_range_iff.mpr ⟨x.1, hx, rfl⟩
    let y : LCarrier.{u} :=
      ⟨MostowskiCollapse.collapse domain.1 x.1,
        mem_L_of_mem hcollapseRange w.rangeCarrier.2⟩
    refine ⟨y, hcollapseRange, (w.graphValue_iff x y).mpr ⟨hx, rfl⟩, ?_⟩
    intro z _hz hvalue
    apply Subtype.ext
    exact (w.graphValue_iff x z).mp hvalue |>.2
  · intro y hy
    have hyRaw : y.1 ∈ MostowskiCollapse.range domain.1 := by
      change y.1 ∈ w.rangeCarrier.1 at hy
      rw [w.range_val] at hy
      exact hy
    rcases MostowskiCollapse.mem_range_iff.mp hyRaw with
      ⟨x, hx, hcollapse⟩
    let xL : LCarrier.{u} := ⟨x, mem_L_of_mem hx domain.2⟩
    refine ⟨xL, hx, (w.graphValue_iff xL y).mpr
      ⟨hx, hcollapse.symm⟩, ?_⟩
    intro z hz hvalue
    have hzCollapse := (w.graphValue_iff z y).mp hvalue |>.2
    have hcollapseEq :
        MostowskiCollapse.collapse domain.1 x =
          MostowskiCollapse.collapse domain.1 z.1 :=
      hcollapse.trans hzCollapse
    have hxz := MostowskiCollapse.collapse_eq_imp_eq_of_mem
      hextensional x hx z.1 hz hcollapseEq
    exact Subtype.ext hxz.symm

/-- The internal graph witnesses internal equinumerosity with the range. -/
private theorem InternalizedCollapse.equinumerous
    {domain : LCarrier.{u}} (w : InternalizedCollapse domain)
    (hextensional : MostowskiCollapse.IsExtensional domain.1) :
    Constructible.ContinuumFormula.Equinumerous LMem
      domain w.rangeCarrier :=
  ⟨w.graphCarrier, w.isBijection hextensional⟩

/-! ## The membership isomorphism -/











end

end Model

end Constructible

end
end GCHSource_Work_CUGCH_InternalMostowskiCollapse

/- Source module: Solutions.Work_CUGCH_CondensationGCHBridge -/
section GCHSource_Work_CUGCH_CondensationGCHBridge
set_option autoImplicit false
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/






/-!
# The condensation-to-GCH bridge

This file isolates the exact use of Condensation in the usual proof of GCH
in `L`.  A cardinal-controlled elementary hull containing a subset `x` of an
internal cardinal `kappa` collapses to a level `L_beta`.  If the hull contains
every member of `kappa`, then the collapse fixes `x`; if the hull internally
injects into `kappa`, then `beta` is below the internal Hartogs successor of
`kappa`.  Consequently `x` belongs to that successor-indexed level.

The construction of the full all-formula Skolem hull and the cardinal bound
on the successor-indexed level are deliberately exposed as interfaces.  No
ambient `ZFSet.card` comparison is used as an internal graph witness.
-/

section

open Set

universe u

namespace Constructible

namespace MostowskiCollapse

noncomputable section





end

end MostowskiCollapse

namespace ContinuumFormula

open Constructible.Model
open Constructible.MostowskiCollapse

noncomputable section

local notation "LMem" => Constructible.Model.lCarrierMem

/-! ## Choosing the ambient reflection level -/



/-! ## Cardinal-controlled hulls -/



namespace CardinalControlledHull

variable {kappa x : LCarrier.{u}}







/-- The collapse range internally injects into the controlling cardinal. -/
private theorem range_injects_cardinal
    (h : CardinalControlledHull kappa x) :
    Injects LMem h.collapseData.rangeCarrier kappa := by
  have hcollapse : Equinumerous LMem
      h.domain h.collapseData.rangeCarrier :=
    h.collapseData.equinumerous h.hull.isExtensional
  exact (hcollapse.symm_lCarrier.injects).trans_lCarrier h.small

/-- The height `beta` of the collapsed level internally injects into
`kappa`. -/
private theorem height_injects_cardinal
    (h : CardinalControlledHull kappa x) :
    Injects LMem (ordinalLCarrier h.collapsedHeight) kappa := by
  have hheightRange : Injects LMem
      (ordinalLCarrier h.collapsedHeight)
      h.collapseData.rangeCarrier := by
    apply injects_of_subset_lCarrier
    intro z hz
    rw [h.collapseData.range_val, h.hull.condensation]
    exact (ordinal_stage_invariants h.collapsedHeight).2 hz
  exact hheightRange.trans_lCarrier h.range_injects_cardinal

/-- The height of a cardinal-controlled collapse is below the internal
Hartogs successor. -/
private theorem collapsedHeight_lt_internalHartogsOrdinal_gchProof01
    (h : CardinalControlledHull kappa x) :
    h.collapsedHeight < internalHartogsOrdinal kappa := by
  let hartogs := internalHartogsLCarrier kappa
  have hhartogs : IsHartogsNumber LMem kappa hartogs :=
    internalHartogsLCarrier_isHartogsNumber kappa
  by_contra hnot
  have hle : internalHartogsOrdinal kappa ≤ h.collapsedHeight :=
    le_of_not_gt hnot
  have hhartogsHeight : Injects LMem hartogs
      (ordinalLCarrier h.collapsedHeight) := by
    apply injects_of_subset_lCarrier
    intro z hz
    change z.1 ∈ h.collapsedHeight.toZFSet
    apply (Ordinal.toZFSet_subset_toZFSet_iff.mpr hle)
    simpa only [hartogs, internalHartogsLCarrier,
      ordinalLCarrier_val] using hz
  exact hhartogs.2.1
    (hhartogsHeight.trans_lCarrier h.height_injects_cardinal)





end CardinalControlledHull







/-! ## The two remaining cardinal interfaces -/













end

end ContinuumFormula

end Constructible

end
end GCHSource_Work_CUGCH_CondensationGCHBridge

universe u

theorem solution : ∀ {kappa x : Constructible.Model.LCarrier.{u}} (h : Constructible.ContinuumFormula.CardinalControlledHull.{u} kappa x),
  @LT.lt.{u + 1} Ordinal.{u}
    (@Preorder.toLT.{u + 1} Ordinal.{u} (@PartialOrder.toPreorder.{u + 1} Ordinal.{u} Ordinal.partialOrder.{u}))
    (@Constructible.ContinuumFormula.CardinalControlledHull.collapsedHeight.{u} kappa x h)
    (Constructible.ContinuumFormula.internalHartogsOrdinal.{u} kappa) :=
  @Constructible.ContinuumFormula.CardinalControlledHull.collapsedHeight_lt_internalHartogsOrdinal_gchProof01.{u}
