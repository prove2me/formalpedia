-- Prove2me | solution 1 for CoupledLayerProduct.coupled_layer_balanced_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:41:00.954481+00:00
-- url     : https://prove2.me/submissions/b9ae3a29-7868-4146-acfc-4a8b1a8b411a

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor
import Definitions.hex_92.hex_37.Def_CoupledLayerProduct_Balanced
namespace CoupledLayerProduct

open scoped BigOperators

private theorem coupled_Xsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Xop (∑ i, f i) = ∑ i, Xop (f i) :=
  map_sum (AddMonoidHom.inl (Ω → ZMod 2) (Ω → ZMod 2)) f _

private theorem coupled_Zsum {T Ω : Type*} [Fintype T] (f : T → Ω → ZMod 2) :
    Zop (∑ i, f i) = ∑ i, Zop (f i) :=
  map_sum (AddMonoidHom.inr (Ω → ZMod 2) (Ω → ZMod 2)) f _

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem coupled_alpha_check (q : Q1) (a : A2) :
    alpha C1 C2 q a = Xop (tensorXCheck C1 C2 (Sum.inr (q,a))) := by
  apply Prod.ext
  rotate_left
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [alpha, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_beta_check (q : Q1) (b : B2) :
    beta C1 C2 q b = Zop (tensorZCheck C1 C2 (Sum.inr (q,b))) := by
  apply Prod.ext
  · rfl
  funext u
  rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
  all_goals simp [beta, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
    Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_xi_check (a : A1) (q : Q2) :
    xi C1 C2 a q = Xop (tensorXCheck C1 C2 (Sum.inl (a,q))) := by
  apply Prod.ext
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [xi, layerX, Xop, tensorXCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)
  · simp [xi, layerX, Xop]

private theorem coupled_zeta_check (b : B1) (q : Q2) :
    zeta C1 C2 b q = Zop (tensorZCheck C1 C2 (Sum.inl (b,q))) := by
  apply Prod.ext
  · simp [zeta, layerZ, Zop]
  · funext u
    rcases u with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩)
    all_goals simp [zeta, layerZ, Zop, tensorZCheck, eAB, eQQ, eBA, Pi.single_apply, Prod.ext_iff,
      Finset.sum_apply, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, ite_and] <;>
      try (split_ifs <;> simp_all)

private theorem coupled_x_z_comm (x : XChecks A1 Q1 A2 Q2) (z : ZChecks Q1 B1 Q2 B2) :
    symp (Xop (tensorXCheck C1 C2 x)) (Zop (tensorZCheck C1 C2 z)) = 0 := by
  rcases x with ⟨a,q⟩ | ⟨q,a⟩ <;> rcases z with ⟨b,s⟩ | ⟨s,b⟩
  all_goals
    simp [symp, Xop, Zop, tensorXCheck, Fintype.sum_sum_type, Fintype.sum_prod_type, C1.comm,
      C2.comm, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel]
    simp [tensorZCheck, ite_mul, mul_ite, Finset.sum_ite_irrel, C1.comm, C2.comm,
      Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm]
    all_goals exact CharTwo.add_self_eq_zero _
  
end CoupledLayerProduct

set_option maxHeartbeats 1200000

namespace CoupledLayerProduct
open scoped BigOperators
variable {A1 B1 : Type*}
private theorem concat_metaX_eq {Ω : Type*} [Fintype A1]
    (f : A1 → ZMod 2) (v : A1 → Ω → ZMod 2) :
    Xop (∑ i, f i • v i) = ∑ i, f i • Xop (v i) := by
  rw [coupled_Xsum]
  exact Finset.sum_congr rfl (fun i _ => by simp [Xop])

private theorem concat_metaZ_eq {Ω : Type*} [Fintype B1]
    (f : B1 → ZMod 2) (v : B1 → Ω → ZMod 2) :
    Zop (∑ i, f i • v i) = ∑ i, f i • Zop (v i) := by
  rw [coupled_Zsum]
  exact Finset.sum_congr rfl (fun i _ => by simp [Zop])

end CoupledLayerProduct
noncomputable section

namespace CoupledLayerProduct

open scoped BigOperators

private def switchPairing {Ω : Type*} [Fintype Ω] (P : Pauli Ω) :
    Pauli Ω →ₗ[ZMod 2] ZMod 2 where
  toFun Q := symp Q P
  map_add' Q R := symp_add_left Q R P
  map_smul' a Q := symp_smul_left a Q P

private theorem switch_span_comm {Ω : Type*} [Fintype Ω] {M W : Set (Pauli Ω)}
    (hW : ∀ w ∈ W, ∀ m ∈ M, symp w m = 0)
    {w : Pauli Ω} (hw : w ∈ Submodule.span (ZMod 2) W) {m : Pauli Ω} (hm : m ∈ M) :
    symp w m = 0 := by
  have hi : Submodule.span (ZMod 2) W ≤ LinearMap.ker (switchPairing m) :=
    Submodule.span_le.mpr (fun a ha => hW a ha m hm)
  exact hi hw

private theorem switch_core
    {Ω Aa Bb Q A B : Type*} [Fintype Ω] [Fintype Aa] [Fintype Bb] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (a : Q → A → Pauli Ω) (b : Q → B → Pauli Ω)
    (X : Aa → B → Pauli Ω) (Z : Bb → A → Pauli Ω)
    (hX : Aa → Q → ZMod 2) (hZ : Bb → Q → ZMod 2)
    (W : Set (Pauli Ω)) (S : Submodule (ZMod 2) (Pauli Ω))
    (Xcomp : ∀ i j q r, symp (X i j) (a q r) = 0)
    (Zcomp : ∀ i j q r, symp (Z i j) (b q r) = 0)
    (Xmatch : ∀ i j q r, symp (X i j) (b q r) = if j = r then hX i q else 0)
    (Zmatch : ∀ i j q r, symp (Z i j) (a q r) = if j = r then hZ i q else 0)
    (hW : ∀ w ∈ W, ∀ m ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪
        Set.range (fun p : Q × B => b p.1 p.2), symp w m = 0)
    (hM : ∀ m ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2),
        ∀ m' ∈ Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2),
          symp m m' = 0) :
    let M := Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2)
    let T := Submodule.span (ZMod 2) M
    let U := Submodule.span (ZMod 2)
      (W ∪ Set.range (fun p : Aa × B => X p.1 p.2) ∪ Set.range (fun p : Bb × A => Z p.1 p.2))
    let MX := {P | ∃ (f : Aa → ZMod 2) (j : B), (∀ q, ∑ i, f i * hX i q = 0) ∧
      P = ∑ i, f i • X i j}
    let MZ := {P | ∃ (f : Bb → ZMod 2) (j : A), (∀ q, ∑ i, f i * hZ i q = 0) ∧
      P = ∑ i, f i • Z i j}
    U ≤ S → S ≤ U ⊔ T →
    codeSwitch S M = Submodule.span (ZMod 2) (M ∪ W ∪ MX ∪ MZ) := by
  classical
  dsimp only
  intro hU hS
  let M := Set.range (fun p : Q × A => a p.1 p.2) ∪ Set.range (fun p : Q × B => b p.1 p.2)
  let T := Submodule.span (ZMod 2) M
  let L := Submodule.span (ZMod 2) W
  let AX := Submodule.span (ZMod 2) (Set.range (fun p : Aa × B => X p.1 p.2))
  let AZ := Submodule.span (ZMod 2) (Set.range (fun p : Bb × A => Z p.1 p.2))
  let MX := {P | ∃ (f : Aa → ZMod 2) (j : B), (∀ q, ∑ i, f i * hX i q = 0) ∧
    P = ∑ i, f i • X i j}
  let MZ := {P | ∃ (f : Bb → ZMod 2) (j : A), (∀ q, ∑ i, f i * hZ i q = 0) ∧
    P = ∑ i, f i • Z i j}
  let R := Submodule.span (ZMod 2) (M ∪ W ∪ MX ∪ MZ)
  change codeSwitch S M = R
  have hu : L ⊔ AX ⊔ AZ ≤ S := by
    simpa only [L, AX, AZ, Submodule.span_union] using hU
  have hs : S ≤ (L ⊔ AX ⊔ AZ) ⊔ T := by
    simpa only [L, AX, AZ, Submodule.span_union, T, M] using hS
  have ha (q : Q) (j : A) : a q j ∈ M := Or.inl ⟨(q,j),rfl⟩
  have hb (q : Q) (j : B) : b q j ∈ M := Or.inr ⟨(q,j),rfl⟩
  have hXP (f : Aa × B → ZMod 2) (q : Q) (j : B) :
      symp (∑ p : Aa × B, f p • X p.1 p.2) (b q j) = ∑ i, f (i,j) * hX i q := by
    change switchPairing (b q j) _ = _
    simp only [map_sum, map_smul, switchPairing, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Xmatch, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hZP (f : Bb × A → ZMod 2) (q : Q) (j : A) :
      symp (∑ p : Bb × A, f p • Z p.1 p.2) (a q j) = ∑ i, f (i,j) * hZ i q := by
    change switchPairing (a q j) _ = _
    simp only [map_sum, map_smul, switchPairing, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, Zmatch, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hXA (f : Aa × B → ZMod 2) (q : Q) (j : A) :
      symp (∑ p : Aa × B, f p • X p.1 p.2) (a q j) = 0 := by
    change switchPairing (a q j) _ = _
    simp [Xcomp, switchPairing, map_sum, map_smul]
  have hZB (f : Bb × A → ZMod 2) (q : Q) (j : B) :
      symp (∑ p : Bb × A, f p • Z p.1 p.2) (b q j) = 0 := by
    change switchPairing (b q j) _ = _
    simp [Zcomp, switchPairing, map_sum, map_smul]
  have htR : T ≤ R := Submodule.span_mono fun _ h => Or.inl (Or.inl (Or.inl h))
  have hLR : L ≤ R := Submodule.span_mono fun _ h => Or.inl (Or.inl (Or.inr h))
  rw [codeSwitch]
  apply le_antisymm
  · refine sup_le htR ?_
    intro s h
    change s ∈ S ∧ ∀ m ∈ M, symp s m = 0 at h
    obtain ⟨u,hu',t,ht,rfl⟩ := Submodule.mem_sup.mp (hs h.1)
    obtain ⟨ux,hux,uz,huz,rfl⟩ := Submodule.mem_sup.mp hu'
    obtain ⟨w,hw,x,hx,rfl⟩ := Submodule.mem_sup.mp hux
    change x ∈ Submodule.span (ZMod 2) (Set.range (fun p : Aa × B => X p.1 p.2)) at hx
    change uz ∈ Submodule.span (ZMod 2) (Set.range (fun p : Bb × A => Z p.1 p.2)) at huz
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx
    obtain ⟨g,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp huz
    have hf (q : Q) (j : B) : ∑ i, f (i,j) * hX i q = 0 := by
      have he := h.2 _ (hb q j)
      simpa only [symp_add_left, switch_span_comm hW hw (hb q j),
        switch_span_comm hM ht (hb q j), hXP, hZB, zero_add, add_zero] using he
    have hg (q : Q) (j : A) : ∑ i, g (i,j) * hZ i q = 0 := by
      have he := h.2 _ (ha q j)
      simpa only [symp_add_left, switch_span_comm hW hw (ha q j),
        switch_span_comm hM ht (ha q j), hZP, hXA, zero_add, add_zero] using he
    refine R.add_mem (R.add_mem (R.add_mem (hLR hw) ?_) ?_) (htR ht)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact R.sum_mem fun j _ => Submodule.subset_span (Or.inl (Or.inr ⟨fun i => f (i,j), j, fun q => hf q j, rfl⟩))
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact R.sum_mem fun j _ => Submodule.subset_span (Or.inr ⟨fun i => g (i,j), j, fun q => hg q j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro P (((hm | hw) | hx) | hz)
    · exact Submodule.mem_sup_left (Submodule.subset_span hm)
    · apply Submodule.mem_sup_right
      exact ⟨hu (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span hw))), hW P hw⟩
    · obtain ⟨f,j,hf,rfl⟩ := hx
      apply Submodule.mem_sup_right
      refine ⟨hu (Submodule.mem_sup_left (Submodule.mem_sup_right (AX.sum_mem fun i _ =>
        AX.smul_mem _ (Submodule.subset_span ⟨(i,j),rfl⟩)))), ?_⟩
      intro P hP
      rcases hP with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
      · change switchPairing (a q r) _ = _
        simp [map_sum, map_smul, switchPairing, Xcomp]
      · change switchPairing (b q r) _ = _
        by_cases he : j = r
        · simpa [map_sum, map_smul, switchPairing, Xmatch, he] using hf q
        · simp [map_sum, map_smul, switchPairing, Xmatch, he]
    · obtain ⟨f,j,hf,rfl⟩ := hz
      apply Submodule.mem_sup_right
      refine ⟨hu (Submodule.mem_sup_right (AZ.sum_mem fun i _ =>
        AZ.smul_mem _ (Submodule.subset_span ⟨(i,j),rfl⟩))), ?_⟩
      intro P hP
      rcases hP with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
      · change switchPairing (a q r) _ = _
        by_cases he : j = r
        · simpa [map_sum, map_smul, switchPairing, Zmatch, he] using hf q
        · simp [map_sum, map_smul, switchPairing, Zmatch, he]
      · change switchPairing (b q r) _ = _
        simp [map_sum, map_smul, switchPairing, Zcomp]

end CoupledLayerProduct

noncomputable section

namespace CoupledLayerProduct

open MulOpposite
open scoped BigOperators

variable {G U W : Type*} [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G W]
  (R : OrbitReps G W)

private theorem balanced_go_spec (w : W) : R.gOf w • R.rep w = w :=
  Classical.choose_spec (R.exists_smul_rep w)

private theorem balanced_go_unique (hfree : IsFreeOn G W) (w : W) (g : G)
    (hg : g • R.rep w = w) : R.gOf w = g := by
  have he : (g⁻¹ * R.gOf w) • R.rep w = R.rep w := by
    rw [mul_smul, balanced_go_spec]
    conv_lhs => rw [← hg]
    exact inv_smul_smul _ _
  have ht := hfree (g⁻¹ * R.gOf w) (R.rep w) he
  exact (inv_mul_eq_one.mp ht).symm

private theorem balanced_go_smul (hfree : IsFreeOn G W) (g : G) (w : W) :
    R.gOf (g • w) = g * R.gOf w := by
  apply balanced_go_unique R hfree
  rw [R.rep_smul, mul_smul, balanced_go_spec]

private theorem balanced_go_rep (hfree : IsFreeOn G W) (w : R.Reps) :
    R.gOf w.val = 1 := by
  apply balanced_go_unique R hfree
  rw [one_smul, w.property]

private def balanced_normalize (p : U × W) : U × R.Reps :=
  (op (R.gOf p.2) • p.1, R.toRep p.2)

private theorem balanced_normalize_invariant (hfree : IsFreeOn G W) {x y : U × W}
    (h : BalRel G U W x y) : balanced_normalize R x = balanced_normalize R y := by
  obtain ⟨g,hx,hy⟩ := h
  apply Prod.ext
  · change op (R.gOf x.2) • x.1 = op (R.gOf y.2) • y.1
    rw [hx, hy, balanced_go_smul R hfree, op_mul, mul_smul]
  · apply Subtype.ext
    change R.rep x.2 = R.rep y.2
    rw [hy, R.rep_smul]

private def balanced_orbitEquiv (hfree : IsFreeOn G W) : BalT G U W ≃ U × R.Reps where
  toFun := Quot.lift (balanced_normalize R) (fun _ _ => balanced_normalize_invariant R hfree)
  invFun p := Quot.mk _ (p.1,p.2.val)
  left_inv := by
    refine Quot.ind ?_
    intro p
    apply Quot.sound
    refine ⟨R.gOf p.2, rfl, ?_⟩
    exact (balanced_go_spec R p.2).symm
  right_inv := by
    intro ⟨u,w⟩
    apply Prod.ext
    · change op (R.gOf w.val) • u = u
      rw [balanced_go_rep R hfree, op_one, one_smul]
    · exact Subtype.ext w.property

private theorem balanced_orbit_normalized (hfree : IsFreeOn G W)
    (p : U × W) : balanced_orbitEquiv (U := U) R hfree (Quot.mk _ p) = balanced_normalize R p := rfl

private theorem balanced_orbit_fiber (R : OrbitReps G W) (hfree : IsFreeOn G W) (p q : U × W) :
    Quot.mk (BalRel G U W) p = Quot.mk _ q ↔ BalRel G U W p q := by
  refine ⟨?_, Quot.sound⟩
  intro h
  have he := congrArg (balanced_orbitEquiv (U := U) R hfree) h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun v : U × R.Reps => v.2.val) he
  change op (R.gOf p.2) • p.1 = op (R.gOf q.2) • q.1 at h1
  change R.rep p.2 = R.rep q.2 at h2
  refine ⟨R.gOf q.2 * (R.gOf p.2)⁻¹, ?_, ?_⟩
  · rw [op_mul, mul_smul, ← h1]
    exact (inv_smul_smul (op (R.gOf p.2)) p.1).symm
  · rw [mul_smul]
    have hp : (R.gOf p.2)⁻¹ • p.2 = R.rep p.2 := calc
      _ = (R.gOf p.2)⁻¹ • (R.gOf p.2 • R.rep p.2) :=
        congrArg (fun t => (R.gOf p.2)⁻¹ • t) (balanced_go_spec R p.2).symm
      _ = _ := inv_smul_smul _ _
    rw [hp, h2, balanced_go_spec]

end CoupledLayerProduct

noncomputable section

namespace CoupledLayerProduct

open MulOpposite
open scoped BigOperators

private def balanced_shift (G : Type*) [Group G] {U W : Type*}
    [MulAction Gᵐᵒᵖ U] [MulAction G W] (g : G) (p : U × W) : U × W :=
  (op g • p.1, g⁻¹ • p.2)

private theorem balanced_shift_inj {G U W : Type*}
    [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G W]
    (hfree : IsFreeOn G W) (p : U × W) : Function.Injective (fun g => balanced_shift G g p) := by
  intro g h hg
  have hh : g⁻¹ • p.2 = h⁻¹ • p.2 := congrArg Prod.snd hg
  have he : (h * g⁻¹) • p.2 = p.2 := by rw [mul_smul, hh, smul_inv_smul]
  have h' := hfree _ _ he
  exact (eq_of_mul_inv_eq_one h').symm

private theorem balanced_shift_rel {G U W : Type*}
    [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G W] (g : G) (p : U × W) :
    BalRel G U W (balanced_shift G g p) p := by
  exact ⟨g, rfl, (smul_inv_smul g p.2).symm⟩

private theorem balanced_shift_exists {G U W : Type*}
    [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G W] {p q : U × W}
    (h : BalRel G U W p q) : ∃ g, balanced_shift G g q = p := by
  obtain ⟨g,ha,hb⟩ := h
  refine ⟨g, Prod.ext ha.symm ?_⟩
  change g⁻¹ • q.2 = p.2
  rw [hb, inv_smul_smul]

private theorem balanced_shift_fiber {G U W : Type*}
    [Group G] [MulAction Gᵐᵒᵖ U] [MulAction G W]
    (R : OrbitReps G W) (hfree : IsFreeOn G W) (p q : U × W) :
    Quot.mk (BalRel G U W) q = Quot.mk _ p ↔ ∃! g, balanced_shift G g p = q := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := balanced_shift_exists ((balanced_orbit_fiber R hfree q p).mp h)
    exact ⟨g,hg,fun h hh => balanced_shift_inj hfree p (hh.trans hg.symm)⟩
  · rintro ⟨g,rfl,_⟩
    exact Quot.sound (balanced_shift_rel g p)

private def balanced_fiber_equiv {G X L : Type*}
    (pX : X → L) (shift : G → X → X)
    (h : ∀ x y, pX y = pX x ↔ ∃! g, shift g x = y)
    (hs : ∀ g x, pX (shift g x) = pX x)
    (x : X) : G ≃ {y // pX y = pX x} where
  toFun g := ⟨shift g x, hs g x⟩
  invFun y := Classical.choose ((h x y.val).mp y.property)
  left_inv g := ((h _ _).mp (hs g x)).unique (Classical.choose_spec ((h _ _).mp (hs g x))).1 rfl
  right_inv y := Subtype.ext (Classical.choose_spec ((h _ _).mp y.property)).1

open Classical in
private theorem balanced_fiber_sum_swap {G X Y R₁ R₂ : Type*} [Group G]
    [Fintype X] [Fintype Y]
    (pX : X → R₁) (pY : Y → R₂)
    (shiftX : G → X → X) (shiftY : G → Y → Y)
    (hX : ∀ x x', pX x' = pX x ↔ ∃! g, shiftX g x = x')
    (hY : ∀ y y', pY y' = pY y ↔ ∃! g, shiftY g y = y')
    (hSX : ∀ g x, pX (shiftX g x) = pX x)
    (hSY : ∀ g y, pY (shiftY g y) = pY y)
    (f : X → Y → ZMod 2)
    (hInv : ∀ g x y, f (shiftX g x) y = f x (shiftY g⁻¹ y))
    (x : X) (y : Y) :
    (∑ x', if pX x' = pX x then f x' y else 0) =
      ∑ y', if pY y' = pY y then f x y' else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  let eX := balanced_fiber_equiv pX shiftX hX hSX x
  let eY := balanced_fiber_equiv pY shiftY hY hSY y
  let e := eX.symm.trans ((Equiv.inv G).trans eY)
  apply Fintype.sum_equiv e
  intro a
  let g := eX.symm a
  have ha : shiftX g x = a.val := congrArg Subtype.val (eX.apply_symm_apply a)
  rw [← ha]
  exact hInv g x y

end CoupledLayerProduct

noncomputable section
namespace CoupledLayerProduct
open MulOpposite
open scoped BigOperators

private def balanced_push {X Y : Type*} [Fintype X] (f : X → Y) :
    (X → ZMod 2) →ₗ[ZMod 2] (Y → ZMod 2) := by
  classical
  exact
    { toFun := fun v j => ∑ i, if f i = j then v i else 0
      map_add' := fun v w => by
        funext j
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext j
        change (∑ i, if f i = j then c * v i else 0) = c * ∑ i, if f i = j then v i else 0
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp }

private theorem balanced_push_single {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (i : X) :
    balanced_push f (Pi.single i (1 : ZMod 2)) = Pi.single (f i) 1 := by
  classical
  funext j
  simp only [balanced_push, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply, eq_comm]
  · intro k _ hk
    simp [Pi.single_apply, hk]
  · simp

variable {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]
  (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)

private def balanced_qubitNorm :
    Qubits A1 Q1 B1 A2 Q2 B2 → BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB :=
  Sum.map (balanced_normalize RB) (Sum.map (balanced_normalize RQ) (balanced_normalize RA))

private def balanced_qubitEquiv (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2) (hB : IsFreeOn G B2) :
    BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2) ≃
      BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB :=
  Equiv.sumCongr (balanced_orbitEquiv RB hB)
    (Equiv.sumCongr (balanced_orbitEquiv RQ hQ) (balanced_orbitEquiv RA hA))

private theorem balanced_qubitEquiv_forward (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2)
    (hB : IsFreeOn G B2) (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    balanced_qubitEquiv RA RQ RB hA hQ hB (orbitQ G p) = balanced_qubitNorm RA RQ RB p := by
  rcases p with p | (p | p) <;> rfl

private theorem balanced_qubitEquiv_backward (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2)
    (hB : IsFreeOn G B2) (p : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :
    (balanced_qubitEquiv RA RQ RB hA hQ hB).symm p = balIota RA RQ RB p := by
  rcases p with p | (p | p) <;> rfl

private theorem balanced_rep_norm {W U : Type*} [MulAction G W] [MulAction Gᵐᵒᵖ U]
    (R : OrbitReps G W) (h : IsFreeOn G W) (u : U) (w : R.Reps) :
    balanced_normalize R (u,w.val) = (u,w) := by
  apply Prod.ext
  · change op (R.gOf w.val) • u = u
    rw [balanced_go_rep R h, op_one, one_smul]
  · exact Subtype.ext w.property

private theorem balanced_toRep_rep {W : Type*} [MulAction G W]
    (R : OrbitReps G W) (w : R.Reps) : R.toRep w.val = w :=
  Subtype.ext w.property

variable (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem balanced_alpha_push (hA : IsFreeOn G A2) (q : Q1) (a : RA.Reps) :
    Xop (balanced_push (balanced_qubitNorm RA RQ RB) (alpha C1 C2 q a.val).1) =
      balAlpha C1 C2 RA RQ RB q a := by
  change Xop (balanced_push (balanced_qubitNorm RA RQ RB)
    ((∑ b, C1.hZ b q • eBA b a.val) + ∑ v, C2.hX a.val v • eQQ q v)) = _
  simp only [balAlpha, map_add, map_sum, map_smul, eBA, eQQ, balanced_push_single,
    balanced_qubitNorm, Sum.map_inr, Sum.map_inl, balanced_normalize, balanced_go_rep RA hA, balanced_toRep_rep, op_one, one_smul,
    bBA, bQQ]

private theorem balanced_beta_push (hB : IsFreeOn G B2) (q : Q1) (b : RB.Reps) :
    Zop (balanced_push (balanced_qubitNorm RA RQ RB) (beta C1 C2 q b.val).2) =
      balBeta C1 C2 RA RQ RB q b := by
  change Zop (balanced_push (balanced_qubitNorm RA RQ RB)
    ((∑ a, C1.hX a q • eAB a b.val) + ∑ v, C2.hZ b.val v • eQQ q v)) = _
  simp only [balBeta, map_add, map_sum, map_smul, eAB, eQQ, balanced_push_single,
    balanced_qubitNorm, Sum.map_inr, Sum.map_inl, balanced_normalize, balanced_go_rep RB hB, balanced_toRep_rep, op_one, one_smul,
    bAB, bQQ]

private theorem balanced_xi_push (hQ : IsFreeOn G Q2) (a : A1) (q : RQ.Reps) :
    Xop (balanced_push (balanced_qubitNorm RA RQ RB) (xi C1 C2 a q.val).1) =
      balXi C1 C2 RA RQ RB a q := by
  change Xop (balanced_push (balanced_qubitNorm RA RQ RB)
    ((∑ v, C1.hX a v • eQQ v q.val) + ∑ b, C2.hZ b q.val • eAB a b)) = _
  simp only [balXi, balLayerX, map_add, map_sum, map_smul, eQQ, eAB, balanced_push_single,
    balanced_qubitNorm, Sum.map_inr, Sum.map_inl, balanced_normalize, balanced_go_rep RQ hQ, balanced_toRep_rep, op_one, one_smul,
    bQQ, bAB, Xop, Prod.mk_add_mk, add_zero]

private theorem balanced_zeta_push (hQ : IsFreeOn G Q2) (b : B1) (q : RQ.Reps) :
    Zop (balanced_push (balanced_qubitNorm RA RQ RB) (zeta C1 C2 b q.val).2) =
      balZeta C1 C2 RA RQ RB b q := by
  change Zop (balanced_push (balanced_qubitNorm RA RQ RB)
    ((∑ v, C1.hZ b v • eQQ v q.val) + ∑ a, C2.hX a q.val • eBA b a)) = _
  simp only [balZeta, balLayerZ, map_add, map_sum, map_smul, eQQ, eBA, balanced_push_single,
    balanced_qubitNorm, Sum.map_inr, Sum.map_inl, balanced_normalize, balanced_go_rep RQ hQ, balanced_toRep_rep, op_one, one_smul,
    bQQ, bBA, Zop, Prod.mk_add_mk, add_zero]

end CoupledLayerProduct

noncomputable section
namespace CoupledLayerProduct
open MulOpposite
open scoped BigOperators

variable {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]
  (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)
  (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2) (hB : IsFreeOn G B2)

private def balanced_shiftQ (g : G) :
    Qubits A1 Q1 B1 A2 Q2 B2 → Qubits A1 Q1 B1 A2 Q2 B2 :=
  Sum.map (balanced_shift G g) (Sum.map (balanced_shift G g) (balanced_shift G g))

private def balanced_shiftX (g : G) :
    XChecks A1 Q1 A2 Q2 → XChecks A1 Q1 A2 Q2 :=
  Sum.map (balanced_shift G g) (balanced_shift G g)

private def balanced_shiftZ (g : G) :
    ZChecks Q1 B1 Q2 B2 → ZChecks Q1 B1 Q2 B2 :=
  Sum.map (balanced_shift G g) (balanced_shift G g)

private def balanced_orbitX :
    XChecks A1 Q1 A2 Q2 → BalXChecks G (A1 := A1) (Q1 := Q1) (A2 := A2) (Q2 := Q2) :=
  Sum.map (Quot.mk _) (Quot.mk _)

private theorem balanced_shiftQ_orbit (g : G) (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    orbitQ G (balanced_shiftQ g p) = orbitQ G p := by
  rcases p with i | (i | i)
  · exact congrArg Sum.inl (Quot.sound (balanced_shift_rel g i))
  · exact congrArg (Sum.inr ∘ Sum.inl) (Quot.sound (balanced_shift_rel g i))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Quot.sound (balanced_shift_rel g i))

private theorem balanced_shiftX_orbit (g : G) (p : XChecks A1 Q1 A2 Q2) :
    balanced_orbitX (G := G) (balanced_shiftX g p) = balanced_orbitX (G := G) p := by
  rcases p with i | i
  · exact congrArg Sum.inl (Quot.sound (balanced_shift_rel g i))
  · exact congrArg Sum.inr (Quot.sound (balanced_shift_rel g i))

private theorem balanced_shiftZ_orbit (g : G) (p : ZChecks Q1 B1 Q2 B2) :
    orbitZ G (balanced_shiftZ g p) = orbitZ G p := by
  rcases p with i | i
  · exact congrArg Sum.inl (Quot.sound (balanced_shift_rel g i))
  · exact congrArg Sum.inr (Quot.sound (balanced_shift_rel g i))

include RA RQ RB hA hQ hB in
private theorem balanced_shiftQ_fiber (x y : Qubits A1 Q1 B1 A2 Q2 B2) :
    orbitQ G y = orbitQ G x ↔ ∃! g : G, balanced_shiftQ g x = y := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    simp [orbitQ, balanced_shiftQ, balanced_shift_fiber RA hA,
      balanced_shift_fiber RQ hQ, balanced_shift_fiber RB hB]

include RA RQ hA hQ in
private theorem balanced_shiftX_fiber (x y : XChecks A1 Q1 A2 Q2) :
    balanced_orbitX (G := G) y = balanced_orbitX (G := G) x ↔ ∃! g : G, balanced_shiftX g x = y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [balanced_orbitX, balanced_shiftX, balanced_shift_fiber RA hA, balanced_shift_fiber RQ hQ]

include RQ RB hQ hB in
private theorem balanced_shiftZ_fiber (x y : ZChecks Q1 B1 Q2 B2) :
    orbitZ G y = orbitZ G x ↔ ∃! g : G, balanced_shiftZ g x = y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [orbitZ, balanced_shiftZ, balanced_shift_fiber RB hB, balanced_shift_fiber RQ hQ]

private theorem balanced_shiftQ_inv (g : G) (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    balanced_shiftQ g (balanced_shiftQ g⁻¹ p) = p := by
  rcases p with ⟨u,w⟩ | (⟨u,w⟩ | ⟨u,w⟩) <;>
    simp [balanced_shiftQ, balanced_shift, op_inv]

private theorem balanced_outQ_orbit (p : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1)
    (A2 := A2) (Q2 := Q2) (B2 := B2)) : orbitQ G (outQ G p) = p := by
  rcases p with p | (p | p) <;> simp [outQ, orbitQ, Quot.out_eq]

private theorem balanced_outX_orbit (p : BalXChecks G (A1 := A1) (Q1 := Q1)
    (A2 := A2) (Q2 := Q2)) : balanced_orbitX (G := G) (outX G p) = p := by
  rcases p with p | p <;> simp [outX, balanced_orbitX, Quot.out_eq]

variable (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
  (h1 : IsRightEquivariant G C1) (h2 : IsLeftEquivariant G C2)

include h1 h2 in
private theorem balanced_tensorX_equivariant (g : G) (c : XChecks A1 Q1 A2 Q2)
    (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    tensorXCheck C1 C2 (balanced_shiftX g c) (balanced_shiftQ g p) =
      tensorXCheck C1 C2 c p := by
  rcases c with ⟨a,q⟩ | ⟨q,a⟩ <;>
    rcases p with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩) <;>
    simp [balanced_shiftX, balanced_shiftQ, balanced_shift, tensorXCheck, h1.1, h1.2, h2.1, h2.2]

include h1 h2 in
private theorem balanced_tensorZ_equivariant (g : G) (c : ZChecks Q1 B1 Q2 B2)
    (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    tensorZCheck C1 C2 (balanced_shiftZ g c) (balanced_shiftQ g p) =
      tensorZCheck C1 C2 c p := by
  rcases c with ⟨b,q⟩ | ⟨q,b⟩ <;>
    rcases p with ⟨a',b'⟩ | (⟨q',s⟩ | ⟨b',a'⟩) <;>
    simp [balanced_shiftZ, balanced_shiftQ, balanced_shift, tensorZCheck, h1.1, h1.2, h2.1, h2.2]

include RA RQ hA hQ h1 h2 in
private theorem balanced_x_orbit_push (c : XChecks A1 Q1 A2 Q2)
    (P : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2)) :
    balXCheck G C1 C2 (balanced_orbitX (G := G) c) P =
      balanced_push (orbitQ G) (tensorXCheck C1 C2 c) P := by
  classical
  have h := balanced_outX_orbit (balanced_orbitX (G := G) c)
  obtain ⟨g,hg,_⟩ := (balanced_shiftX_fiber RA RQ hA hQ c _).mp h
  let e : Qubits A1 Q1 B1 A2 Q2 B2 ≃ Qubits A1 Q1 B1 A2 Q2 B2 :=
    ⟨balanced_shiftQ g⁻¹, balanced_shiftQ g,
      balanced_shiftQ_inv g, fun p => by simpa only [inv_inv] using balanced_shiftQ_inv g⁻¹ p⟩
  unfold balXCheck balanced_push
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hg]
  apply Fintype.sum_equiv e
  intro p
  dsimp only [e, Equiv.coe_fn_mk]
  rw [balanced_shiftQ_orbit]
  congr 1
  conv_lhs => rw [← balanced_shiftQ_inv g p]
  rw [balanced_tensorX_equivariant C1 C2 h1 h2]

include RA RQ RB hA hQ hB h1 h2 in
private theorem balanced_z_orbit_push (c : ZChecks Q1 B1 Q2 B2)
    (P : BalQubits G (A1 := A1) (Q1 := Q1) (B1 := B1) (A2 := A2) (Q2 := Q2) (B2 := B2)) :
    balZCheck G C1 C2 (orbitZ G c) P =
      balanced_push (orbitQ G) (tensorZCheck C1 C2 c) P := by
  classical
  unfold balZCheck balanced_push
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← balanced_outQ_orbit P]
  have hinv (g : G) (x : ZChecks Q1 B1 Q2 B2) (y : Qubits A1 Q1 B1 A2 Q2 B2) :
      tensorZCheck C1 C2 (balanced_shiftZ g x) y =
        tensorZCheck C1 C2 x (balanced_shiftQ g⁻¹ y) := by
    conv_lhs => rw [← balanced_shiftQ_inv g y]
    rw [balanced_tensorZ_equivariant C1 C2 h1 h2]
  convert balanced_fiber_sum_swap (orbitZ G) (orbitQ G) balanced_shiftZ balanced_shiftQ
    (balanced_shiftZ_fiber RQ RB hQ hB) (balanced_shiftQ_fiber RA RQ RB hA hQ hB)
    balanced_shiftZ_orbit balanced_shiftQ_orbit (tensorZCheck C1 C2) hinv c (outQ G P) using 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl

include hA hQ hB in
private theorem balanced_compact_push (v : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2)
    (p : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) :
    balanced_push (orbitQ G) v (balIota RA RQ RB p) =
      balanced_push (balanced_qubitNorm RA RQ RB) v p := by
  classical
  simp only [balanced_push, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [← balanced_qubitEquiv_forward RA RQ RB hA hQ hB,
    ← balanced_qubitEquiv_backward RA RQ RB hA hQ hB, Equiv.eq_symm_apply]

end CoupledLayerProduct

noncomputable section
namespace CoupledLayerProduct
open MulOpposite
open scoped BigOperators

variable {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]
  (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)
  (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2) (hB : IsFreeOn G B2)
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
  (h1 : IsRightEquivariant G C1) (h2 : IsLeftEquivariant G C2)

open Classical in
include RA RQ RB hA hQ hB h1 h2 in
private theorem balanced_z_fiber (c : ZChecks Q1 B1 Q2 B2)
    (p : Qubits A1 Q1 B1 A2 Q2 B2) :
    balanced_push (orbitQ G) (tensorZCheck C1 C2 c) (orbitQ G p) =
      ∑ c', if orbitZ G c' = orbitZ G c then tensorZCheck C1 C2 c' p else 0 := by
  classical
  unfold balanced_push
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  symm
  have hinv (g : G) (x : ZChecks Q1 B1 Q2 B2) (y : Qubits A1 Q1 B1 A2 Q2 B2) :
      tensorZCheck C1 C2 (balanced_shiftZ g x) y =
        tensorZCheck C1 C2 x (balanced_shiftQ g⁻¹ y) := by
    conv_lhs => rw [← balanced_shiftQ_inv g y]
    rw [balanced_tensorZ_equivariant C1 C2 h1 h2]
  convert balanced_fiber_sum_swap (orbitZ G) (orbitQ G) balanced_shiftZ balanced_shiftQ
    (balanced_shiftZ_fiber RQ RB hQ hB) (balanced_shiftQ_fiber RA RQ RB hA hQ hB)
    balanced_shiftZ_orbit balanced_shiftQ_orbit (tensorZCheck C1 C2) hinv c p using 1
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl

include hA hQ hB h1 h2 in
private theorem balanced_push_comm (x : XChecks A1 Q1 A2 Q2) (z : ZChecks Q1 B1 Q2 B2) :
    symp
      (Xop (balanced_push (balanced_qubitNorm RA RQ RB) (tensorXCheck C1 C2 x)))
      (Zop (balanced_push (balanced_qubitNorm RA RQ RB) (tensorZCheck C1 C2 z))) = 0 := by
  classical
  simp only [symp, Xop, Zop, Pi.zero_apply, mul_zero, zero_add, add_zero]
  have hpush (v : Qubits A1 Q1 B1 A2 Q2 B2 → ZMod 2)
      (w : BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB → ZMod 2) :
      ∑ p, balanced_push (balanced_qubitNorm RA RQ RB) v p * w p =
        ∑ i, v i * w (balanced_qubitNorm RA RQ RB i) := by
    simp only [balanced_push, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [hpush]
  have hcompact (p : Qubits A1 Q1 B1 A2 Q2 B2) :
      balanced_push (balanced_qubitNorm RA RQ RB) (tensorZCheck C1 C2 z)
        (balanced_qubitNorm RA RQ RB p) =
      ∑ c, if orbitZ G c = orbitZ G z then tensorZCheck C1 C2 c p else 0 := by
    rw [← balanced_compact_push RA RQ RB hA hQ hB,
      ← balanced_qubitEquiv_backward RA RQ RB hA hQ hB,
      ← balanced_qubitEquiv_forward RA RQ RB hA hQ hB, Equiv.symm_apply_apply,
      balanced_z_fiber RA RQ RB hA hQ hB C1 C2 h1 h2]
  simp_rw [hcompact, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : orbitZ G c = orbitZ G z
  · simp only [hc, if_true]
    simpa only [symp, Xop, Zop, Pi.zero_apply, mul_zero, zero_add, add_zero] using coupled_x_z_comm C1 C2 x c
  · simp [hc]

include hA hQ hB h1 h2 in
private theorem balanced_Xpush_check (x : XChecks A1 Q1 A2 Q2) :
    balanced_push (balanced_qubitNorm (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)
      (tensorXCheck C1 C2 x) = fun p =>
        balXCheck G C1 C2 (balanced_orbitX (G := G) x) (balIota RA RQ RB p) := by
  funext p
  rw [balanced_x_orbit_push RA RQ hA hQ C1 C2 h1 h2,
    balanced_compact_push RA RQ RB hA hQ hB]

include hA hQ hB h1 h2 in
private theorem balanced_Zpush_check (z : ZChecks Q1 B1 Q2 B2) :
    balanced_push (balanced_qubitNorm (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)
      (tensorZCheck C1 C2 z) = fun p =>
        balZCheck G C1 C2 (orbitZ G z) (balIota RA RQ RB p) := by
  funext p
  rw [balanced_z_orbit_push RA RQ RB hA hQ hB C1 C2 h1 h2,
    balanced_compact_push RA RQ RB hA hQ hB]

include hA hQ hB h1 h2 in
private theorem balanced_check_span_X :
    Submodule.span (ZMod 2)
      (Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
       Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2)) =
    balXStab C1 C2 RA RQ RB := by
  apply congrArg (Submodule.span (ZMod 2))
  ext P
  change (_ : Prop) ↔ ∃ O, Xop (fun p => balXCheck G C1 C2 O (balIota RA RQ RB p)) = P
  constructor
  · rintro (⟨⟨q,a⟩,rfl⟩ | ⟨⟨a,q⟩,rfl⟩)
    · refine ⟨balanced_orbitX (Sum.inr (q,a.val)), ?_⟩
      dsimp only
      rw [← balanced_Xpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_alpha_push RA RQ RB C1 C2 hA, coupled_alpha_check]
      rfl
    · refine ⟨balanced_orbitX (Sum.inl (a,q.val)), ?_⟩
      dsimp only
      rw [← balanced_Xpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_xi_push RA RQ RB C1 C2 hQ, coupled_xi_check]
      rfl
  · rintro ⟨O,rfl⟩
    rcases O with O | O
    · let e := balanced_orbitEquiv (U := A1) RQ hQ
      rcases h : e O with ⟨a,q⟩
      refine Or.inr ⟨(a,q), ?_⟩
      have he : balanced_orbitX (G := G) (A1 := A1) (Q1 := Q1) (A2 := A2) (Q2 := Q2) (Sum.inl (a,q.val)) = Sum.inl O := by
        exact congrArg Sum.inl (show e.symm (a,q) = O by rw [← h, Equiv.symm_apply_apply])
      dsimp only
      rw [← he, ← balanced_Xpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_xi_push RA RQ RB C1 C2 hQ, coupled_xi_check]
      rfl
    · let e := balanced_orbitEquiv (U := Q1) RA hA
      rcases h : e O with ⟨q,a⟩
      refine Or.inl ⟨(q,a), ?_⟩
      have he : balanced_orbitX (G := G) (A1 := A1) (Q1 := Q1) (A2 := A2) (Q2 := Q2) (Sum.inr (q,a.val)) = Sum.inr O := by
        exact congrArg Sum.inr (show e.symm (q,a) = O by rw [← h, Equiv.symm_apply_apply])
      dsimp only
      rw [← he, ← balanced_Xpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_alpha_push RA RQ RB C1 C2 hA, coupled_alpha_check]
      rfl

include hA hQ hB h1 h2 in
private theorem balanced_check_span_Z :
    Submodule.span (ZMod 2)
      (Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2) ∪
       Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2)) =
    balZStab C1 C2 RA RQ RB := by
  apply congrArg (Submodule.span (ZMod 2))
  ext P
  change (_ : Prop) ↔ ∃ O, Zop (fun p => balZCheck G C1 C2 O (balIota RA RQ RB p)) = P
  constructor
  · rintro (⟨⟨q,b⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩)
    · refine ⟨orbitZ G (Sum.inr (q,b.val)), ?_⟩
      dsimp only
      rw [← balanced_Zpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_beta_push RA RQ RB C1 C2 hB, coupled_beta_check]
      rfl
    · refine ⟨orbitZ G (Sum.inl (b,q.val)), ?_⟩
      dsimp only
      rw [← balanced_Zpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_zeta_push RA RQ RB C1 C2 hQ, coupled_zeta_check]
      rfl
  · rintro ⟨O,rfl⟩
    rcases O with O | O
    · let e := balanced_orbitEquiv (U := B1) RQ hQ
      rcases h : e O with ⟨b,q⟩
      refine Or.inr ⟨(b,q), ?_⟩
      have he : orbitZ G (B2 := B2) (Q1 := Q1) (Sum.inl (b,q.val)) = Sum.inl O := by
        exact congrArg Sum.inl (show e.symm (b,q) = O by rw [← h, Equiv.symm_apply_apply])
      dsimp only
      rw [← he, ← balanced_Zpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_zeta_push RA RQ RB C1 C2 hQ, coupled_zeta_check]
      rfl
    · let e := balanced_orbitEquiv (U := Q1) RB hB
      rcases h : e O with ⟨q,b⟩
      refine Or.inl ⟨(q,b), ?_⟩
      have he : orbitZ G (B1 := B1) (Q2 := Q2) (Sum.inr (q,b.val)) = Sum.inr O := by
        exact congrArg Sum.inr (show e.symm (q,b) = O by rw [← h, Equiv.symm_apply_apply])
      dsimp only
      rw [← he, ← balanced_Zpush_check RA RQ RB hA hQ hB C1 C2 h1 h2,
        ← balanced_beta_push RA RQ RB C1 C2 hB, coupled_beta_check]
      rfl

end CoupledLayerProduct

noncomputable section
namespace CoupledLayerProduct
open MulOpposite
open scoped BigOperators

variable {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
  [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
  [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
  [MulAction G A2] [MulAction G Q2] [MulAction G B2]
  (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2)
  (hA : IsFreeOn G A2) (hQ : IsFreeOn G Q2) (hB : IsFreeOn G B2)
  (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
  (h1 : IsRightEquivariant G C1) (h2 : IsLeftEquivariant G C2)

open Classical in
private theorem balanced_ancX_alpha (a : A1) (b : RB.Reps) (q : Q1) (r : RA.Reps) :
    symp (Xop (bAB RA RQ RB a b)) (balAlpha C1 C2 RA RQ RB q r) = 0 := by
  simp [symp, Xop, balAlpha]

private theorem balanced_ancZ_beta (b : B1) (a : RA.Reps) (q : Q1) (r : RB.Reps) :
    symp (Zop (bBA RA RQ RB b a)) (balBeta C1 C2 RA RQ RB q r) = 0 := by
  simp [symp, Zop, balBeta]

private theorem balanced_ancX_beta (a : A1) (b : RB.Reps) (q : Q1) (r : RB.Reps) :
    symp (Xop (bAB RA RQ RB a b)) (balBeta C1 C2 RA RQ RB q r) =
      if b = r then C1.hX a q else 0 := by
  simp [symp, Xop, Zop, balBeta, bAB, bQQ, Pi.single_apply, Finset.sum_apply,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Prod.ext_iff, ite_and]

private theorem balanced_ancZ_alpha (b : B1) (a : RA.Reps) (q : Q1) (r : RA.Reps) :
    symp (Zop (bBA RA RQ RB b a)) (balAlpha C1 C2 RA RQ RB q r) =
      if a = r then C1.hZ b q else 0 := by
  simp [symp, Xop, Zop, balAlpha, bBA, bQQ, Pi.single_apply, Finset.sum_apply,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Prod.ext_iff, ite_and]

private theorem balanced_subspace_helpers :
    let XS := Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2)
    let ZS := Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2)
    let AS := Set.range (fun p : A1 × RB.Reps => Xop (bAB RA RQ RB (Q1 := Q1) (B1 := B1) p.1 p.2))
    let BS := Set.range (fun p : B1 × RA.Reps => Zop (bBA RA RQ RB (Q1 := Q1) (A1 := A1) p.1 p.2))
    Submodule.span (ZMod 2) ((XS ∪ ZS) ∪ AS ∪ BS) = balS0 C1 C2 RA RQ RB := by
  classical
  dsimp only
  let XS := Set.range fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2
  let ZS := Set.range fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2
  let AS := Set.range fun p : A1 × RB.Reps => Xop (bAB RA RQ RB (Q1 := Q1) (B1 := B1) p.1 p.2)
  let BS := Set.range fun p : B1 × RA.Reps => Zop (bBA RA RQ RB (Q1 := Q1) (A1 := A1) p.1 p.2)
  let S := balS0 C1 C2 RA RQ RB
  let U := Submodule.span (ZMod 2) ((XS ∪ ZS) ∪ AS ∪ BS)
  change U = S
  have haS {P} (h : P ∈ AS) : P ∈ S := Submodule.subset_span (Or.inl (Or.inr h))
  have hbS {P} (h : P ∈ BS) : P ∈ S := Submodule.subset_span (Or.inr h)
  have hxS (a : A1) (q : RQ.Reps) : balLayerX C1 C2 RA RQ RB a q ∈ S :=
    Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(a,q),rfl⟩)))
  have hzS (b : B1) (q : RQ.Reps) : balLayerZ C1 C2 RA RQ RB b q ∈ S :=
    Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨(b,q),rfl⟩)))
  have hxanc (V : Submodule (ZMod 2) (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)))
      (hV : ∀ P ∈ AS, P ∈ V) (a : A1) (q : RQ.Reps) :
      Xop (∑ b, C2.hZ b q.val • bAB RA RQ RB (op (RB.gOf b) • a) (RB.toRep b)) ∈ V := by
    rw [concat_metaX_eq (A1 := B2)]
    exact V.sum_mem (fun b _ => V.smul_mem _ (hV _ ⟨(op (RB.gOf b) • a, RB.toRep b),rfl⟩))
  have hzanc (V : Submodule (ZMod 2) (Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)))
      (hV : ∀ P ∈ BS, P ∈ V) (b : B1) (q : RQ.Reps) :
      Zop (∑ a, C2.hX a q.val • bBA RA RQ RB (op (RA.gOf a) • b) (RA.toRep a)) ∈ V := by
    rw [concat_metaZ_eq (B1 := A2)]
    exact V.sum_mem (fun a _ => V.smul_mem _ (hV _ ⟨(op (RA.gOf a) • b, RA.toRep a),rfl⟩))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro P (((⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩) | hA) | hB)
    · exact S.add_mem (hxS a q) (hxanc S (fun _ h => haS h) a q)
    · exact S.add_mem (hzS b q) (hzanc S (fun _ h => hbS h) b q)
    · exact haS hA
    · exact hbS hB
  · apply Submodule.span_le.mpr
    rintro P (((⟨⟨a,q⟩,rfl⟩ | ⟨⟨b,q⟩,rfl⟩) | hA) | hB)
    · dsimp only
      have h : balXi C1 C2 RA RQ RB a q ∈ U :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(a,q),rfl⟩)))
      rw [balXi] at h
      exact (U.add_mem_iff_left (hxanc U (fun _ hm => Submodule.subset_span (Or.inl (Or.inr hm))) a q)).mp h
    · dsimp only
      have h : balZeta C1 C2 RA RQ RB b q ∈ U :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨(b,q),rfl⟩)))
      rw [balZeta] at h
      exact (U.add_mem_iff_left (hzanc U (fun _ hm => Submodule.subset_span (Or.inr hm)) b q)).mp h
    · exact Submodule.subset_span (Or.inl (Or.inr hA))
    · exact Submodule.subset_span (Or.inr hB)

end CoupledLayerProduct

set_option maxHeartbeats 3500000
namespace CoupledLayerProduct

/-- **Coupled-layer construction of the balanced product, free action**
(arXiv:2603.08711v2, main text p. 4, PDF 4; metacheck terms SM p. 28, PDF 33).

Let `G` act by permutations, from the right on the bases of `CSS1` and from the left on the
bases of `CSS2`, compatibly with the checks, and freely on `A2, Q2, B2`; fix orbit
representatives. Then
1. the measured operators `α(q1, ã2)`, `β(q1, b̃2)` pairwise commute;
2. every `ξ(a1, q̃2)`, `ζ(b1, q̃2)`, `μ(r_X, b̃2)`, `ν(m_Z, ã2)` lies in `S0` and commutes with
   every `α` and `β`;
3. the map `ι : (u, w̃) ↦ [u ⊗ w̃]` identifies the coupled-layer qubits with the qubits of
   `CSS1 ⊗_G CSS2`, and under it `span{α, ξ}` is the X-stabilizer space and `span{β, ζ}` the
   Z-stabilizer space of `CSS1 ⊗_G CSS2`;
4. code switching `S0` with all `α, β` gives exactly `span{α, β, ξ, ζ, μ, ν}`, with `r_X` over
   the X-metachecks and `m_Z` over the Z-metachecks of `CSS1`. -/
theorem _root_.solution
    {G : Type*} [Group G] {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    [MulAction Gᵐᵒᵖ A1] [MulAction Gᵐᵒᵖ Q1] [MulAction Gᵐᵒᵖ B1]
    [MulAction G A2] [MulAction G Q2] [MulAction G B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)
    (h1 : IsRightEquivariant G C1) (h2 : IsLeftEquivariant G C2)
    (hfreeA : IsFreeOn G A2) (hfreeQ : IsFreeOn G Q2) (hfreeB : IsFreeOn G B2)
    (RA : OrbitReps G A2) (RQ : OrbitReps G Q2) (RB : OrbitReps G B2) :
    -- (i) the code-switching terms commute
    (∀ P ∈ balCouplingSet C1 C2 RA RQ RB, ∀ P' ∈ balCouplingSet C1 C2 RA RQ RB,
      symp P P' = 0) ∧
    -- (ii) ξ, ζ, μ, ν belong to S0 and commute with every α and β
    (∀ P ∈ Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2) ∪
        Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2) ∪
        {P | ∃ (r : A1 → ZMod 2) (b : RB.Reps), IsXMetacheck C1 r ∧
          P = balMu C1 C2 RA RQ RB r b} ∪
        {P | ∃ (m : B1 → ZMod 2) (a : RA.Reps), IsZMetacheck C1 m ∧
          P = balNu C1 C2 RA RQ RB m a},
      P ∈ balS0 C1 C2 RA RQ RB ∧
        ∀ P' ∈ balCouplingSet C1 C2 RA RQ RB, symp P P' = 0) ∧
    -- (iii) α, ξ, β, ζ are the checks of the balanced product code CSS1 ⊗_G CSS2
    Function.Bijective (balIota (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB) ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2)) =
      balXStab C1 C2 RA RQ RB ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2)) =
      balZStab C1 C2 RA RQ RB ∧
    -- (iv) the code-switched group
    codeSwitch (balS0 C1 C2 RA RQ RB) (balCouplingSet C1 C2 RA RQ RB) =
      Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × RA.Reps => balAlpha C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : Q1 × RB.Reps => balBeta C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : A1 × RQ.Reps => balXi C1 C2 RA RQ RB p.1 p.2) ∪
         Set.range (fun p : B1 × RQ.Reps => balZeta C1 C2 RA RQ RB p.1 p.2) ∪
         {P | ∃ (r : A1 → ZMod 2) (b : RB.Reps), IsXMetacheck C1 r ∧
           P = balMu C1 C2 RA RQ RB r b} ∪
         {P | ∃ (m : B1 → ZMod 2) (a : RA.Reps), IsZMetacheck C1 m ∧
           P = balNu C1 C2 RA RQ RB m a}) := by
  classical
  let a := balAlpha C1 C2 RA RQ RB
  let b := balBeta C1 C2 RA RQ RB
  let x := balXi C1 C2 RA RQ RB
  let z := balZeta C1 C2 RA RQ RB
  let eX (u : A1) (v : RB.Reps) := Xop (bAB RA RQ RB (Q1 := Q1) (B1 := B1) u v)
  let eZ (u : B1) (v : RA.Reps) := Zop (bBA RA RQ RB (Q1 := Q1) (A1 := A1) u v)
  let M := balCouplingSet C1 C2 RA RQ RB
  let XS := Set.range fun p : A1 × RQ.Reps => x p.1 p.2
  let ZS := Set.range fun p : B1 × RQ.Reps => z p.1 p.2
  let AS := Set.range fun p : A1 × RB.Reps => eX p.1 p.2
  let BS := Set.range fun p : B1 × RA.Reps => eZ p.1 p.2
  let S := balS0 C1 C2 RA RQ RB
  let U := Submodule.span (ZMod 2) ((XS ∪ ZS) ∪ AS ∪ BS)
  have hu : U = S := balanced_subspace_helpers RA RQ RB C1 C2
  let PX (i : XChecks A1 Q1 A2 Q2) :=
    Xop (balanced_push (balanced_qubitNorm RA RQ RB) (tensorXCheck C1 C2 i))
  let PZ (i : ZChecks Q1 B1 Q2 B2) :=
    Zop (balanced_push (balanced_qubitNorm RA RQ RB) (tensorZCheck C1 C2 i))
  have ha (q : Q1) (j : RA.Reps) : a q j = PX (Sum.inr (q,j.val)) := by
    change balAlpha C1 C2 RA RQ RB q j = _
    rw [← balanced_alpha_push RA RQ RB C1 C2 hfreeA, coupled_alpha_check]
    rfl
  have hb (q : Q1) (j : RB.Reps) : b q j = PZ (Sum.inr (q,j.val)) := by
    change balBeta C1 C2 RA RQ RB q j = _
    rw [← balanced_beta_push RA RQ RB C1 C2 hfreeB, coupled_beta_check]
    rfl
  have hx (u : A1) (q : RQ.Reps) : x u q = PX (Sum.inl (u,q.val)) := by
    change balXi C1 C2 RA RQ RB u q = _
    rw [← balanced_xi_push RA RQ RB C1 C2 hfreeQ, coupled_xi_check]
    rfl
  have hz (u : B1) (q : RQ.Reps) : z u q = PZ (Sum.inl (u,q.val)) := by
    change balZeta C1 C2 RA RQ RB u q = _
    rw [← balanced_zeta_push RA RQ RB C1 C2 hfreeQ, coupled_zeta_check]
    rfl
  have hxx (i j) : symp (PX i) (PX j) = 0 := by
    simp only [PX, symp, Xop, Pi.zero_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hzz (i j) : symp (PZ i) (PZ j) = 0 := by
    simp only [PZ, symp, Zop, Pi.zero_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hxz (i j) : symp (PX i) (PZ j) = 0 :=
    balanced_push_comm RA RQ RB hfreeA hfreeQ hfreeB C1 C2 h1 h2 i j
  have hsymm (P Q : Pauli (BQubits (A1 := A1) (Q1 := Q1) (B1 := B1) RA RQ RB)) : symp P Q = symp Q P := by
    unfold symp
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hzx (i j) : symp (PZ i) (PX j) = 0 := (hsymm _ _).trans (hxz j i)
  have hM : ∀ P ∈ M, ∀ P' ∈ M, symp P P' = 0 := by
    intro P hP P' hP'
    rcases hP with ⟨⟨q,j⟩,rfl⟩ | ⟨⟨q,j⟩,rfl⟩ <;>
      rcases hP' with ⟨⟨r,k⟩,rfl⟩ | ⟨⟨r,k⟩,rfl⟩
    · exact (show symp (a q j) (a r k) = 0 by rw [ha, ha]; apply hxx)
    · exact (show symp (a q j) (b r k) = 0 by rw [ha, hb]; apply hxz)
    · exact (show symp (b q j) (a r k) = 0 by rw [ha, hb]; apply hzx)
    · exact (show symp (b q j) (b r k) = 0 by rw [hb, hb]; apply hzz)
  have hW : ∀ P ∈ XS ∪ ZS, ∀ P' ∈ M, symp P P' = 0 := by
    intro P hP P' hP'
    rcases hP with ⟨⟨u,q⟩,rfl⟩ | ⟨⟨u,q⟩,rfl⟩ <;>
      rcases hP' with ⟨⟨r,k⟩,rfl⟩ | ⟨⟨r,k⟩,rfl⟩
    · exact (show symp (x u q) (a r k) = 0 by rw [hx, ha]; apply hxx)
    · exact (show symp (x u q) (b r k) = 0 by rw [hx, hb]; apply hxz)
    · exact (show symp (z u q) (a r k) = 0 by rw [hz, ha]; apply hzx)
    · exact (show symp (z u q) (b r k) = 0 by rw [hz, hb]; apply hzz)
  have hAM := balanced_ancX_alpha RA RQ RB C1 C2
  have hBM := balanced_ancZ_beta RA RQ RB C1 C2
  have hAP := balanced_ancX_beta RA RQ RB C1 C2
  have hBP := balanced_ancZ_alpha RA RQ RB C1 C2
  let MX := {P | ∃ (f : A1 → ZMod 2) (j : RB.Reps), IsXMetacheck C1 f ∧
      P = ∑ i, f i • eX i j}
  let MZ := {P | ∃ (f : B1 → ZMod 2) (j : RA.Reps), IsZMetacheck C1 f ∧
      P = ∑ i, f i • eZ i j}
  have hmetaX {w} (hw : w ∈ MX) : w ∈ S ∧ ∀ v ∈ M, symp w v = 0 := by
    obtain ⟨f,j,hf,rfl⟩ := hw
    refine ⟨S.sum_mem (fun i _ => S.smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨(i,j),rfl⟩)))), ?_⟩
    intro v hv
    rcases hv with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
    · change switchPairing (a q r) _ = _
      have hh (i : A1) : symp (eX i j) (a q r) = 0 := hAM i j q r
      simp [map_sum, map_smul, switchPairing, hh]
    · change switchPairing (b q r) _ = _
      have hh (i : A1) : symp (eX i j) (b q r) = if j = r then C1.hX i q else 0 := hAP i j q r
      by_cases he : j = r
      · subst r
        simpa [map_sum, map_smul, switchPairing, hh] using hf q
      · simp [map_sum, map_smul, switchPairing, hh, he]
  have hmetaZ {w} (hw : w ∈ MZ) : w ∈ S ∧ ∀ v ∈ M, symp w v = 0 := by
    obtain ⟨f,j,hf,rfl⟩ := hw
    refine ⟨S.sum_mem (fun i _ => S.smul_mem _ (Submodule.subset_span (Or.inr ⟨(i,j),rfl⟩))), ?_⟩
    intro v hv
    rcases hv with ⟨⟨q,r⟩,rfl⟩ | ⟨⟨q,r⟩,rfl⟩
    · change switchPairing (a q r) _ = _
      have hh (i : B1) : symp (eZ i j) (a q r) = if j = r then C1.hZ i q else 0 := hBP i j q r
      by_cases he : j = r
      · subst r
        simpa [map_sum, map_smul, switchPairing, hh] using hf q
      · simp [map_sum, map_smul, switchPairing, hh, he]
    · change switchPairing (b q r) _ = _
      have hh (i : B1) : symp (eZ i j) (b q r) = 0 := hBM i j q r
      simp [map_sum, map_smul, switchPairing, hh]
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases hw with ((hw | hwX) | hwZ)
    · exact ⟨hu.le (Submodule.subset_span (Or.inl (Or.inl hw))), hW w hw⟩
    · apply hmetaX
      simpa only [MX, balMu, concat_metaX_eq] using hwX
    · apply hmetaZ
      simpa only [MZ, balNu, concat_metaZ_eq] using hwZ
  · convert (balanced_qubitEquiv (A1 := A1) (Q1 := Q1) (B1 := B1)
      RA RQ RB hfreeA hfreeQ hfreeB).symm.bijective using 1
    funext p
    symm
    exact balanced_qubitEquiv_backward RA RQ RB hfreeA hfreeQ hfreeB p
  · exact balanced_check_span_X RA RQ RB hfreeA hfreeQ hfreeB C1 C2 h1 h2
  · exact balanced_check_span_Z RA RQ RB hfreeA hfreeQ hfreeB C1 C2 h1 h2
  · have H := switch_core a b eX eZ C1.hX C1.hZ (XS ∪ ZS) S hAM hBM hAP hBP hW hM
      hu.le (hu.ge.trans le_sup_left)
    change codeSwitch S (Set.range (fun p : Q1 × RA.Reps => a p.1 p.2) ∪
      Set.range (fun p : Q1 × RB.Reps => b p.1 p.2)) = _
    rw [H]
    apply congrArg (Submodule.span (ZMod 2))
    simp only [a,b,XS,ZS,x,z,eX,eZ,Set.union_assoc, IsXMetacheck, IsZMetacheck, balMu, balNu,
      concat_metaX_eq, concat_metaZ_eq]


end CoupledLayerProduct
