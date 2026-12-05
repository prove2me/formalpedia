-- Prove2me | solution 1 for WeilConjectures.Etale.TorsionColim.locallyKilled_cocone
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:54.794804+00:00
-- url     : https://prove2.me/submissions/e6d4e5b1-3a7c-4163-9644-debc12462d14

import Mathlib
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_9e.hex_e9.Def_WeilConjectures_Etale_FilteredColimitSections
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TorsionColim.locallyKilled_cocone`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.TorsionColim.hasFiniteBiproducts_sheaf'

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X : Scheme.{u}}

variable (F : SmallEtaleAbelianSheaf X)

variable {F}

/-- Relations of a sheaf are locally killed in its presentation diagram -/
theorem _root_.solution : LocallyKilled (cocone F) := by
  intro k U hU y hy
  have hls : Sheaf.IsLocallySurjective (cokernel.π (ρ k)) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := cokernel.π (ρ k))).2 inferInstance
  let S : Sieve U :=
    { arrows V f := ∃ (k' : Idx F) (g : k ⟶ k'),
        ((diagram F).map g).hom.app (op V) ((Dobj k).obj.map f.op y) = 0
      downward_closed := by
        rintro V W f ⟨k', g, hg⟩ h
        refine ⟨k', g, ?_⟩
        have := NatTrans.naturality_apply ((diagram F).map g).hom h.op ((Dobj k).obj.map f.op y)
        rw [hg] at this
        rw [FilteredColim.presheaf_map_comp_apply]
        exact this.trans (map_zero _) }
  refine ⟨S, mem_of_affine_of_mem (Presheaf.imageSieve_mem _ (cokernel.π (ρ k)).hom y) S
    fun W a hW ha ↦ ?_, fun V f hf ↦ hf⟩
  obtain ⟨t, ht⟩ := ha
  have hzero : (genTot k.gens).hom.app (op W) t = 0 := by
    rw [← π_coconeι, comp_app_apply, ht]
    have := NatTrans.naturality_apply (coconeι k).hom a.op y
    rw [show (coconeι k).hom.app (op U) y = 0 from hy, map_zero] at this
    exact this
  let r : Rel F := ⟨W, hW, k.gens, _, prod_pos k.gens, t, nsmul_C_apply _ _ t, hzero⟩
  classical
  let k' : Idx F := ⟨k.gens, insert r k.rels⟩
  have hk : k ≤ k' := Idx.le_iff.2 ⟨subset_refl _, Finset.subset_insert _ _⟩
  have hr : r ∈ relSet k' := mem_relSet.2 ⟨Finset.mem_insert_self _ _, subset_refl _⟩
  refine ⟨k', homOfLE hk, ?_⟩
  change (Dmap hk).hom.app (op W) ((Dobj k).obj.map a.op y) = 0
  rw [← ht, ← comp_app_apply, π_Dmap]
  have e : (relMap (A := k'.gens) r (subset_refl _)).hom.app (op W) (eSec W r.N) =
      (incl (Idx.le_iff.1 hk).1).hom.app (op W) t := by
    rw [relMap, comp_app_apply, gen_app_eSec]
  rw [comp_app_apply, ← e, ← comp_app_apply, relMap_π r hr, zero_hom_apply]

variable [IsLocallyNoetherian X]

end WeilConjectures.Etale.TorsionColim
end

end
