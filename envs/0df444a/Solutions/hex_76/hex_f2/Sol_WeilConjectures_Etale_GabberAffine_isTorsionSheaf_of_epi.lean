-- Prove2me | solution 1 for WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:43.860874+00:00
-- url     : https://prove2.me/submissions/8d237a35-9eb4-4fce-84e4-1d253eab8d54

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.GabberAffine.isTorsionSheaf_of_epi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Z : Scheme.{u}}

/-- Quotients of torsion étale sheaves are torsion -/
theorem _root_.solution {F Q : SmallEtaleAbelianSheaf X} (π : F ⟶ Q) [Epi π]
    (hF : HenselPair.IsTorsionSheaf F) : HenselPair.IsTorsionSheaf Q := by
  have : Sheaf.IsLocallySurjective π := (Sheaf.isLocallySurjective_iff_epi' (φ := π)).2 inferInstance
  intro U s
  have hI : Presheaf.imageSieve π.hom s ∈ Scheme.smallEtaleTopology X U :=
    Presheaf.imageSieve_mem (Scheme.smallEtaleTopology X) π.hom s
  refine ⟨Sieve.bind (Presheaf.imageSieve π.hom s)
    (fun V f hf ↦ (hF V (Presheaf.localPreimage π.hom s f hf)).choose), ?_, ?_⟩
  · exact (Scheme.smallEtaleTopology X).bind_covering hI
      (fun V f hf ↦ (hF V (Presheaf.localPreimage π.hom s f hf)).choose_spec.1)
  · rintro W h ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨n, hn, hn'⟩ := (hF V (Presheaf.localPreimage π.hom s f hf)).choose_spec.2 W g hg
    refine ⟨n, hn, ?_⟩
    have e := Presheaf.app_localPreimage π.hom s f hf
    have e2 := NatTrans.naturality_apply π.hom g.op (Presheaf.localPreimage π.hom s f hf)
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← e, ← e2, ← map_nsmul, hn',
      map_zero]

end WeilConjectures.Etale.GabberAffine
end

end
