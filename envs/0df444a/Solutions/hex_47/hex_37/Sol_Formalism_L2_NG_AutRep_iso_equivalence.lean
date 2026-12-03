-- Prove2me | solution 1 for Formalism.L2.NG.AutRep.iso_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:21.97188+00:00
-- url     : https://prove2.me/submissions/67e31a0e-b003-4a4e-a492-8b2a3aa523d6

import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open NumberField Formalism.L2.NG

variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem solution : Equivalence (AutRep.Iso (L := L) (n := n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π
    constructor
    · refine ⟨LinearEquiv.refl ℂ π.W, ?_⟩
      intro γ x
      rfl
    · refine ⟨LinearEquiv.refl ℂ π.S, ?_⟩
      intro h f f' hh
      exact hh
  · intro π π' hπ
    obtain ⟨⟨T, hT⟩, ⟨U, hU⟩⟩ := hπ
    constructor
    · refine ⟨T.symm, ?_⟩
      intro γ x
      apply T.injective
      rw [T.apply_symm_apply, hT, T.apply_symm_apply]
    · refine ⟨U.symm, ?_⟩
      intro h f f' hh
      let g : π.S := ⟨rt L n h (U.symm f).val,
        π.irrS.1.stable h _ (U.symm f).property⟩
      have hg : U g = f' := by
        apply Subtype.ext
        have he : (U g).val = rt L n h f.val := by
          simpa only [U.apply_symm_apply] using hU h (U.symm f) g rfl
        exact he.trans hh.symm
      have hback : U.symm f' = g := by
        rw [← hg, U.symm_apply_apply]
      exact congrArg Subtype.val hback
  · intro π π' π'' hπ hπ'
    obtain ⟨⟨T, hT⟩, ⟨U, hU⟩⟩ := hπ
    obtain ⟨⟨T', hT'⟩, ⟨U', hU'⟩⟩ := hπ'
    constructor
    · refine ⟨T.trans T', ?_⟩
      intro γ x
      change T' (T (π.ρ γ x)) = π''.ρ γ (T' (T x))
      rw [hT, hT']
    · refine ⟨U.trans U', ?_⟩
      intro h f f' hh
      exact hU' h (U f) (U f') (hU h f f' hh)
