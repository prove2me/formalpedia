-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.univEtaleLocalLiftHyp_of_isFiniteRadicialExt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:29:04.254836+00:00
-- url     : https://prove2.me/submissions/267da3b1-61af-4c1a-bcb9-99c4d3a2f6c3

import Mathlib
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Theorems.hex_8a.hex_7c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frobSandwich
import Theorems.hex_2d.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_isFrobPow_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.univEtaleLocalLiftHyp_of_isFiniteRadicialExt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

variable (p)

variable {p}

/-- Finite radicial extensions have universal étale-local lifting -/
theorem _root_.solution {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    UnivEtaleLocalLiftHyp (specExt R B) := by
  intro T T' a b c hP
  have hR : ExpChar R (ringExpChar R) := ringExpChar.of_eq rfl
  rcases expChar_is_prime_or_one R (ringExpChar R) with hp | h1
  · obtain ⟨N, φ, hφ1, hφ2⟩ := exists_frobSandwich hE
    generalize hq : ringExpChar R = q at hp hφ1 hφ2 hE
    have : Fact q.Prime := ⟨hp⟩
    have : CharP R q := by
      rcases (ringExpChar.of_eq hq : ExpChar R q) with _ | ⟨_⟩
      · exact absurd hp Nat.not_prime_one
      · infer_instance
    have : CharP B q := charP_of_injective_algebraMap hE.2.1 q
    let ψ : ZMod q →+* R := ZMod.castHom (dvd_refl q) R
    let fV : Spec (.of R) ⟶ Spec (.of (ZMod q)) := Spec.map (CommRingCat.ofHom ψ)
    have hfV' : specExt R B ≫ fV = Spec.map (CommRingCat.ofHom ((algebraMap R B).comp ψ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hV := isFrobPow_spec q N R ψ
    have hV' := isFrobPow_spec q N B ((algebraMap R B).comp ψ)
    rw [← hfV'] at hV'
    refine etaleLocalLiftHyp_of_isPullback_sandwich (specExt R B) fV
      (Spec.map (CommRingCat.ofHom φ)) _ _ hV hV' ?_ ?_ hP
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      simp only [RingHom.coe_comp, Function.comp_apply, hφ1, iterateFrobenius_def]
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext y
      simp only [RingHom.coe_comp, Function.comp_apply, hφ2, iterateFrobenius_def]
  · have := isIso_spec_of_ringExpChar_eq_one hE h1
    have : IsIso b := hP.isIso_snd_of_isIso
    exact etaleLocalLiftHyp_of_isIso b

end WeilConjectures.TraceFormula.Finiteness
end

end
