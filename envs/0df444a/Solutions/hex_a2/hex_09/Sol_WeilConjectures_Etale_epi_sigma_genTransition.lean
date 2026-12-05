-- Prove2me | solution 1 for WeilConjectures.Etale.epi_sigma_genTransition
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:26.397554+00:00
-- url     : https://prove2.me/submissions/6fd93506-66e8-4376-affe-25b50f884161

import Mathlib
import Definitions.hex_dd.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionMate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.epi_sigma_genTransition`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false in

private lemma v9ge_restr_faithful {V : Scheme.{0}} {I : Type 1} (W : I → Scheme.{0}) (b : ∀ i, W i ⟶ V)
    [∀ i, Etale (b i)] (hsurj : ⋃ i, Set.range (b i).base = Set.univ)
    {F G : SmallEtaleAbelianSheaf V} (m : F ⟶ G) (h : ∀ i, (restr (b i)).map m = 0) : m = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun Y₀ ↦ ?_))
  ext x
  let E : I → V.Etale := fun i ↦ (etaleMap (b i)).obj ((smallEtaleBaseChange (b i)).obj Y₀.unop)
  let c : ∀ i, E i ⟶ Y₀.unop := fun i ↦ (etaleMapAdj (b i)).counit.app Y₀.unop
  have hS : Sieve.ofArrows E c ∈ Scheme.smallEtaleTopology V Y₀.unop := by
    refine TorsionColim.mem_of_jointly_surjective _ E c (fun i ↦ Sieve.ofArrows_mk _ _ i) ?_
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 (hsurj ▸ Set.mem_univ (Y₀.unop.hom y))
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback y w hw.symm
    exact Set.mem_iUnion.2 ⟨i, z, hz⟩
  refine eq_of_locally G _ hS _ _ fun Z f hf ↦ ?_
  obtain ⟨_, g, _, ⟨i⟩, rfl⟩ := hf
  have hi : m.hom.app (op (E i)) = 0 := by
    have := congrArg (fun φ : (restr (b i)).obj F ⟶ (restr (b i)).obj G ↦
      φ.hom.app (op ((smallEtaleBaseChange (b i)).obj Y₀.unop))) (h i)
    dsimp [restr, Functor.sheafPushforwardContinuous] at this
    rw [this]
  have hn : G.obj.map (c i).op (m.hom.app Y₀ x) = m.hom.app (op (E i)) (F.obj.map (c i).op x) := by
    rw [← ConcreteCategory.comp_apply, ← m.hom.naturality, ConcreteCategory.comp_apply]
  have hz : ((0 : F ⟶ G).hom.app Y₀) x = 0 := by simp
  rw [hz, map_zero, op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, hn, hi]
  simp

/-- The transitions from a jointly surjective étale family form an epimorphism -/
theorem _root_.solution {U V : Scheme.{0}} (a : V ⟶ U) [Etale a] {I : Type 1}
    (W : I → Scheme.{0}) (b : ∀ i, W i ⟶ V) [∀ i, Etale (b i)]
    (hsurj : ⋃ i, Set.range (b i).base = Set.univ) (A : Ab.{1})
    [HasCoproduct fun i ↦ (shriek (b i ≫ a)).obj (const (W i) A)] :
    Epi (Sigma.desc fun i ↦ genTransition a (b i) A) := by
  refine Preadditive.epi_of_cancel_zero _ fun {T} t ht ↦ ?_
  have hi : ∀ i, genTransition a (b i) A ≫ t = 0 := fun i ↦ by
    rw [← Sigma.ι_desc (fun i ↦ genTransition a (b i) A) i, Category.assoc, ht, comp_zero]
  let m := (shriekAdj a).homEquiv _ _ t
  have hm : m = 0 := by
    refine v9ge_restr_faithful W b hsurj m fun i ↦ ?_
    have h := genTransition_mate a (b i) A t
    rw [hi i] at h
    have h0 : (shriekAdj (b i ≫ a)).homEquiv _ _ (0 : (shriek (b i ≫ a)).obj (const (W i) A) ⟶ T) = 0 := by
      simp [Adjunction.homEquiv_unit]
    rw [h0] at h
    have h' := congrArg (fun φ ↦ (((restrIsoPullback (b i)).app (const V A)) ≪≫ constIso (b i) A).hom ≫ φ ≫
      (restrCompIso (b i) a).hom.app T) h
    simpa using h'.symm
  have : t = ((shriekAdj a).homEquiv _ _).symm m := by simp [m]
  rw [this, hm]
  simp [Adjunction.homEquiv_counit]

end WeilConjectures.Etale
end

end
