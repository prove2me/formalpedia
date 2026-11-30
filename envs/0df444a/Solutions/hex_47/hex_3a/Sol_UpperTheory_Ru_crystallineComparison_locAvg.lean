-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.locAvg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:25.140575+00:00
-- url     : https://prove2.me/submissions/699a2932-9d90-4448-b011-975345bcccae

import Definitions.hex_ae.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AddIff
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_EvalExact
import Definitions.hex_d7.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransport
import Theorems.hex_81.hex_46.Thm_UpperTheory_Ru_crystallineComparison_emb
import Theorems.hex_d3.hex_83.Thm_UpperTheory_Ru_crystallineComparison_quotAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace UpperTheory.Ru.crystallineComparison
variable {C : Type 1} [Category.{0} C]
private lemma avg_apply (Pa : Parts C) {K : Coef C} (hK : Pa.Add K) {Q P : C ⥤ Type} {p : Q ⟶ P}
    {I : Type} [Fintype I] {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (c : Sec Q K) (A : C)
    (y : P.obj A) :
    (avg Pa hK h c).1 A y = ∑ i, c.1 A ((g i).app A (lift Pa h A y)) := rfl
private lemma avg_pull (Pa : Parts C) {K : Coef C} (hK : Pa.Add K) {Q P : C ⥤ Type} {p : Q ⟶ P}
    {I : Type} [Fintype I] {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g) (s : Sec P K) (c : Sec Q K)
    (hc : ∀ (A : C) (q : Q.obj A), c.1 A q = s.1 A (p.app A q)) :
    avg Pa hK h c = Fintype.card I • s := by
  apply Subtype.ext
  funext A y
  have hg : ∀ (i : I) (w : Q.obj A), p.app A ((g i).app A w) = p.app A w := fun i w => by
    have hgi : g i ≫ p = p := (show ∀ i, g i ≫ p = p from h.1) i
    have : (g i ≫ p).app A w = p.app A w := by rw [hgi]
    exact this
  rw [avg_apply]
  simp only [hc, hg, lift_spec]
  simp
private lemma avg_map (Pa : Parts C) {K L : Coef C} (hK : Pa.Add K) (hL : Pa.Add L)
    {Q P : C ⥤ Type} {p : Q ⟶ P} {I : Type} [Fintype I] {g : I → (Q ⟶ Q)} (h : Pa.LocTrans p g)
    (α : K ⟶ L) (c : Sec Q K) (c' : Sec Q L)
    (hc : ∀ (A : C) (q : Q.obj A), c'.1 A q = (α.app A).hom (c.1 A q)) (A : C) (y : P.obj A) :
    (avg Pa hL h c').1 A y = (α.app A).hom ((avg Pa hK h c).1 A y) := by
  rw [avg_apply, avg_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hc _ _
private lemma zero_case (Pa : Parts C) (T : Theory C) {K L : Coef C} (hK : Pa.Add K)
    (hL : Pa.Add L) {Q P : C ⥤ Type} {p : Q ⟶ P} {I : Type} [Fintype I] {g : I → (Q ⟶ Q)}
    (h : Pa.LocTrans p g) (π : K ⟶ L) (x' : T.H P L 0) (k : T.H Q K 0)
    (hk : T.map Q π 0 k = T.pull p L 0 x') :
    Fintype.card I • x' ∈ Set.range (T.map P π 0) := by
  refine ⟨(T.zero P K).symm (avg Pa hK h (T.zero Q K k)), ?_⟩
  apply (T.zero P L).injective
  apply Subtype.ext
  funext A y
  have e1 : avg Pa hL h (T.zero Q L (T.pull p L 0 x')) = Fintype.card I • T.zero P L x' :=
    avg_pull Pa hL h _ _ fun A q => T.zero_pull p L x' A q
  have e2 := avg_map Pa hK hL h π (T.zero Q K k) (T.zero Q L (T.map Q π 0 k))
    (fun A q => T.zero_map Q π k A q) A y
  rw [T.zero_map, map_nsmul, ← e1, ← hk, e2, AddEquiv.apply_symm_apply]
private lemma step (Pa : Parts C) (T : Theory C) {Q P : C ⥤ Type} (p : Q ⟶ P) (n : ℕ)
    (S : ShortComplex (Coef C)) (hS : S.ShortExact) (hK : Injective S.X₂) (j : ℕ)
    (hr : ∀ (x' : T.H P S.X₃ j) (k : T.H Q S.X₂ j), T.map Q S.g j k = T.pull p S.X₃ j x' →
      n • x' ∈ Set.range (T.map P S.g j))
    (x : T.H P S.X₁ (j + 1)) (hx : T.pull p S.X₁ (j + 1) x = 0) : n • x = 0 := by
  have h0 : T.map P S.f (j + 1) x = 0 := (T.inj P S.X₂ hK j).elim _ _
  obtain ⟨x', rfl⟩ := (T.ex₁ P S hS j x).1 h0
  have hpull : T.δ Q S hS j (T.pull p S.X₃ j x') = 0 := by
    rw [← T.pull_δ]
    exact hx
  obtain ⟨k, hk⟩ := (T.ex₃ Q S hS j _).1 hpull
  obtain ⟨k', hk'⟩ := hr x' k hk
  rw [← map_nsmul, ← hk']
  exact (T.ex₃ P S hS j _).2 ⟨k', rfl⟩
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open CategoryTheory CategoryTheory.Limits UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.LocAvg := by
  intro C _ Pa T F hF Q P p I _ g h j
  induction j generalizing F with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by
      apply (T.zero P F).injective
      rw [map_zero]
      apply Subtype.ext
      funext A y
      obtain ⟨w, rfl⟩ := h.2.1 A y
      rw [← T.zero_pull p F x A w, hx, map_zero]
      rfl
    rw [hx0, smul_zero]
  | succ j ih =>
    intro x hx
    obtain ⟨K, ι, hm, hi, hK⟩ := emb C Pa F hF
    have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
      { exact := ShortComplex.exact_cokernel ι, mono_f := hm, epi_g := inferInstance }
    have hL : Pa.Add (cokernel ι) := quotAdd C Pa _ hS hF hK
    refine step Pa T p _ _ hS hi j ?_ x hx
    intro x' k hk
    cases j with
    | zero =>
      exact zero_case Pa T hK hL h _ x' k hk
    | succ j =>
      have hk0 : k = 0 := (T.inj Q K hi j).elim _ _
      rw [hk0, map_zero] at hk
      exact ⟨0, by rw [map_zero, ih _ hL x' hk.symm]⟩
end UpperTheory.Ru.crystallineComparison
