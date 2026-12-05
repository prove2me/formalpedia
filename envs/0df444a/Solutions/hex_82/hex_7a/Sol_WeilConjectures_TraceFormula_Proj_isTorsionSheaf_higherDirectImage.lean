-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.isTorsionSheaf_higherDirectImage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:27.780463+00:00
-- url     : https://prove2.me/submissions/92cb9f18-baff-4977-ba87-f2dd7f3e9336

import Mathlib
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.isTorsionSheaf_higherDirectImage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : Y ⟶ X) [QuasiCompact f]
  [QuasiSeparated f]

/-- Higher direct images of torsion sheaves are torsion -/
theorem _root_.solution (q : ℕ) {F : SmallEtaleAbelianSheaf Y}
    (hF : HenselPair.IsTorsionSheaf F) :
    HenselPair.IsTorsionSheaf ((higherDirectImage f q).obj F) := by
  let G := (higherDirectImage f q).obj F
  intro U s
  let R : Sieve U :=
    { arrows := fun V a ↦ ∃ n : ℕ, 0 < n ∧ n • G.obj.map a.op s = 0
      downward_closed := by
        rintro V W a ⟨n, hn, hn'⟩ k
        refine ⟨n, hn, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hn', map_zero] }
  refine ⟨R, ?_, fun V a ha ↦ ha⟩
  have : Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (toHigherDirectImage f q F) :=
    Presheaf.isLocallySurjective_toSheafify' (Scheme.smallEtaleTopology X) (relHPre f q F)
  refine TorsionColim.mem_of_affine_of_mem (Presheaf.imageSieve_mem (Scheme.smallEtaleTopology X)
    (toHigherDirectImage f q F) (U := op U) s) R fun W a hW ⟨t, ht⟩ ↦ ?_
  have : CompactSpace ↥((𝟭 Scheme.{u}).obj W.left) := inferInstanceAs (CompactSpace W.left)
  have : QuasiSeparatedSpace ↥((𝟭 Scheme.{u}).obj W.left) :=
    inferInstanceAs (QuasiSeparatedSpace W.left)
  have : CompactSpace ((smallEtaleBaseChange f).obj W).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst W.hom f)
  have : QuasiSeparatedSpace ((smallEtaleBaseChange f).obj W).left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst W.hom f)
  obtain ⟨n, hn, hnt⟩ := exists_nsmul_ext_eq_zero _ hF (q := q) t
  exact ⟨n, hn, by rw [← ht, ← map_nsmul, hnt, map_zero]⟩

end WeilConjectures.TraceFormula.Proj
end

end
