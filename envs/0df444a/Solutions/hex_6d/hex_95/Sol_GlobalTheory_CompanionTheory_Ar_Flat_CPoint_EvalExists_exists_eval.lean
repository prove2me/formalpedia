-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:10.811686+00:00
-- url     : https://prove2.me/submissions/e8600ea6-3cc5-441a-ad90-8ded546424b2

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_56.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_mem_span_basis_iff
import Theorems.hex_fc.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_exists_transport
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_free_transport
import Theorems.hex_81.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_stable_of_isFreeOn
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_repr_mem
import Theorems.hex_33.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_exists_basis
import Theorems.hex_b5.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_eq_span_basis
import Theorems.hex_3b.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_repr_comb
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
variable {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (Ω Vs : Type) [Field Ω] [AddCommGroup Vs] [Module Ω Vs]
    (ρ : 𝓞 E →+* Module.End Ω Vs) (ρH : 𝓞 E →+* Module.End Ω (Vs × Module.Dual Ω Vs)) (bar : 𝓞 E ≃+* 𝓞 E)
    (R R' : Subring Ω) (hR : R ≤ R') (g N : ℕ) (ℓ : Fin g → Vs) (t : Fin N → Vs × Module.Dual Ω Vs)
    (HLx : Submodule R (Vs × Module.Dual Ω Vs)) (HLy : Submodule R' (Vs × Module.Dual Ω Vs))
    (C A : Type) [Field C] [CommRing A] [Algebra A C] (ψ : R' →+* C),
    (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a f, ρH a (0, f) = (0, f ∘ₗ ρ (bar a))) →
    LinearIndependent Ω ℓ → Submodule.span Ω (Set.range ℓ) = ⊤ →
    HodgeAt ρH HLx ℓ t → HodgeAt ρH HLy ℓ t →
    (∀ r : R, ψ ⟨r, hR r.2⟩ ∈ (algebraMap A C).range) →
    ∃ (ρC : 𝓞 E →+* Module.End C (Fin g → C))
      (ρHC : 𝓞 E →+* Module.End C ((Fin g → C) × Module.Dual C (Fin g → C)))
      (ev : HLy →ₛₗ[ψ] (Fin g → C) × Module.Dual C (Fin g → C))
      (HV : Submodule A ((Fin g → C) × Module.Dual C (Fin g → C))),
      (∀ a y, (ρHC a y).1 = ρC a y.1) ∧ (∀ a f, ρHC a (0, f) = (0, f ∘ₗ ρC (bar a))) ∧
      Tied ℓ ψ ρ ρC ∧ IsEval ℓ ψ ρH ρHC HLy ev ∧
      HV.map ((LinearMap.fst C (Fin g → C) (Module.Dual C (Fin g → C))).restrictScalars A) = stdLat A C g ∧
      (∀ f : Module.Dual C (Fin g → C), ((0 : Fin g → C), f) ∈ HV ↔
        ∀ e ∈ stdLat A C g, f e ∈ (algebraMap A C).range) ∧
      ∀ ht : ∀ i, t i ∈ HLy, HT.IsFreeOn ρHC HV (fun i => ev ⟨t i, ht i⟩) := by
  intro E _ _ Ω Vs _ _ _ ρ ρH bar R R' hR g N ℓ t HLx HLy C A _ _ _ ψ h1 h2 hli hsp hx hy hψ
  classical
  obtain ⟨b, B, hb, hinl, hinr, hrl, hrr⟩ := exists_basis ℓ hli hsp R HLx hx.2.1
  have hxy : ∀ w ∈ HLx, w ∈ HLy := by
    intro w hw
    rw [hx.1.2.2] at hw
    induction hw using Submodule.span_induction with
    | mem x hx' =>
      rw [hy.1.2.2]
      exact Submodule.subset_span hx'
    | zero => exact zero_mem _
    | add x z _ _ h h' => exact add_mem h h'
    | smul r x _ h => exact HLy.smul_mem (⟨r, hR r.2⟩ : R') h
  have hBx : ∀ j, B j ∈ HLx := by
    rintro (i | i)
    · exact (hinl i).1
    · rw [hinr, hx.2.2]
      intro e he
      rw [← hb] at he
      have := repr_mem b R he i
      simpa using this
  have hBy : ∀ j, B j ∈ HLy := fun j => hxy _ (hBx j)
  have eqx : HLx = Submodule.span R (Set.range B) :=
    eq_span_basis hb (fun i => (hinl i).2) hinr R HLx hBx hx.2.1 hx.2.2
  have eqy : HLy = Submodule.span R' (Set.range B) :=
    eq_span_basis hb (fun i => (hinl i).2) hinr R' HLy hBy hy.2.1 hy.2.2
  have sty := stable_of_isFreeOn hy.1
  have hfm : ∀ h ∈ HLy, h.1 ∈ Submodule.span R' (Set.range ℓ) := fun h hh => by
    rw [← hy.2.1]; exact ⟨h, hh, rfl⟩
  have stL : ∀ a, ∀ v ∈ Submodule.span R' (Set.range ℓ), ρ a v ∈ Submodule.span R' (Set.range ℓ) := by
    intro a v hv
    rw [← hy.2.1] at hv
    obtain ⟨h, hh, rfl⟩ := hv
    have := hfm _ (sty a h hh)
    rwa [h1] at this
  let F : Module.Basis (Fin g) C (Fin g → C) := Pi.basisFun C (Fin g)
  let EE : Module.Basis (Fin g ⊕ Fin g) C ((Fin g → C) × Module.Dual C (Fin g → C)) := F.prod F.dualBasis
  have hspanb : Submodule.span R' (Set.range ℓ) = Submodule.span R' (Set.range b) := by rw [hb]
  obtain ⟨ρC, evC, hC1, hC1', hC2⟩ := exists_transport b ρ R' (Submodule.span R' (Set.range ℓ)) hspanb stL F ψ
  obtain ⟨ρHC, ev, hH1, hH1', hH2⟩ := exists_transport B ρH R' HLy eqy sty EE ψ
  have hFr : ∀ (v : Fin g → C) i, F.repr v i = v i := fun v i => by simp [F]
  have fc1 : ∀ (h : Submodule.span R' (Set.range ℓ)) i (r : R'), b.repr (h : Vs) i = r → evC h i = ψ r :=
    fun h i r e => by
      have := hC1 h i r e
      rwa [hFr] at this
  have fe1 : ∀ (h : HLy) i (r : R'), b.repr (h : Vs × Module.Dual Ω Vs).1 i = r → (ev h).1 i = ψ r :=
    fun h i r e => by
      have := hH1 h (Sum.inl i) r (by rw [hrl]; exact e)
      simpa [EE, F] using this
  have fe2 : ∀ (h : HLy) i (r : R'), B.repr (h : Vs × Module.Dual Ω Vs) (Sum.inr i) = r →
      (ev h).2 (F i) = ψ r := fun h i r e => by
    have := hH1 h (Sum.inr i) r e
    simpa [EE] using this
  have hcomb : ∀ x : Fin g → R', comb ℓ x ∈ Submodule.span R' (Set.range ℓ) := fun x =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨i, rfl⟩)
  have hevC : ∀ (x : Fin g → R') (hm), evC ⟨comb ℓ x, hm⟩ = fun i => ψ (x i) := fun x hm =>
    funext fun i => fc1 _ i (x i) (repr_comb hb x i)
  have hEv1 : ∀ (h : HLy), (ev h).1 = evC ⟨(h : Vs × Module.Dual Ω Vs).1, hfm _ h.2⟩ := fun h => by
    funext i
    have hm : b.repr (h : Vs × Module.Dual Ω Vs).1 i ∈ R' := by
      refine repr_mem b R' ?_ i
      rw [← hspanb]
      exact hfm _ h.2
    rw [fe1 h i ⟨_, hm⟩ rfl, fc1 _ i ⟨_, hm⟩ rfl]
  have c1 : ∀ a y, (ρHC a y).1 = ρC a y.1 := by
    intro a y
    have : (LinearMap.fst C _ _) ∘ₗ ρHC a = ρC a ∘ₗ LinearMap.fst C (Fin g → C) (Module.Dual C (Fin g → C)) := by
      refine EE.ext fun j => ?_
      show (ρHC a (EE j)).1 = ρC a (EE j).1
      rw [← hH1' j (hBy j), ← hH2 a _ (sty a _ (hBy j)), hEv1, hEv1, ← hC2 a _ (stL a _ (hfm _ (hBy j)))]
      congr 2
      exact h1 a _
    exact LinearMap.congr_fun this y
  have fe3 : ∀ (h : HLy) (x : Fin g → R') (r : R'), (h : Vs × Module.Dual Ω Vs).1 = 0 →
      (h : Vs × Module.Dual Ω Vs).2 (comb ℓ x) = r → (ev h).2 (fun i => ψ (x i)) = ψ r := by
    intro h x r h0 hr
    obtain ⟨w, hw⟩ := h
    obtain ⟨v, f⟩ := w
    obtain rfl : v = 0 := h0
    have hs : ∀ i, B.repr ((0 : Vs), f) (Sum.inr i) ∈ R' := fun i => repr_mem B R' (eqy ▸ hw) _
    have e1 : (fun i => ψ (x i)) = ∑ i, ψ (x i) • F i := by
      ext k
      simp [F, Finset.sum_apply, Pi.single_apply]
    rw [e1, map_sum]
    simp only [map_smul, smul_eq_mul]
    have e2 : ∀ i, (ev ⟨(0, f), hw⟩).2 (F i) = ψ ⟨_, hs i⟩ := fun i => fe2 _ i _ rfl
    simp only [e2]
    have hr' : r = ∑ i, x i * ⟨_, hs i⟩ := by
      apply Subtype.ext
      have hr2 : f (comb ℓ x) = r := hr
      rw [← hr2, AddSubmonoidClass.coe_finset_sum]
      simp only [comb, map_sum, map_smul, smul_eq_mul, Subring.coe_mul, hrr]
    rw [hr', map_sum]
    simp only [map_mul]
  have c2 : ∀ a f, ρHC a ((0 : Fin g → C), f) = (0, f ∘ₗ ρC (bar a)) := by
    intro a f
    have : ρHC a ∘ₗ LinearMap.inr C (Fin g → C) (Module.Dual C (Fin g → C)) =
        LinearMap.inr C (Fin g → C) (Module.Dual C (Fin g → C)) ∘ₗ (ρC (bar a)).dualMap := by
      refine F.dualBasis.ext fun j => ?_
      have hE : ((0 : Fin g → C), F.dualBasis j) = EE (Sum.inr j) := by simp [EE]
      show ρHC a ((0 : Fin g → C), F.dualBasis j) = ((0 : Fin g → C), (ρC (bar a)).dualMap (F.dualBasis j))
      have hB' : ρH a (B (Sum.inr j)) = (0, b.coord j ∘ₗ ρ (bar a)) := by rw [hinr]; exact h2 _ _
      rw [hE, ← hH1' _ (hBy _), ← hH2 a _ (sty a _ (hBy _))]
      apply Prod.ext
      · funext i
        exact (fe1 _ i 0 (by simp [hB'])).trans (by simp)
      · refine F.ext fun i => ?_
        have hl : ℓ i ∈ Submodule.span R' (Set.range ℓ) := Submodule.subset_span ⟨i, rfl⟩
        have hcoef : b.repr (ρ (bar a) (ℓ i)) j ∈ R' := by
          refine repr_mem b R' ?_ j
          rw [← hspanb]
          exact stL _ _ hl
        have hFi : F i = evC ⟨ℓ i, hl⟩ := by
          have := hC1' i (by rw [hb]; exact hl)
          rw [← this]
          congr 2
          exact congrFun hb i
        have e1 := fe2 ⟨_, sty a _ (hBy (Sum.inr j))⟩ i ⟨_, hcoef⟩ (by
          show B.repr (ρH a (B (Sum.inr j))) (Sum.inr i) = _
          rw [hB', hrr]
          simp)
        refine e1.trans ?_
        have e2 : (ρC (bar a)).dualMap (F.dualBasis j) (F i) = (ρC (bar a) (F i)) j := by
          simp [F]
        show _ = (ρC (bar a)).dualMap (F.dualBasis j) (F i)
        rw [e2, hFi, ← hC2 _ _ (stL _ _ hl)]
        exact (fc1 _ j ⟨_, hcoef⟩ rfl).symm
    exact LinearMap.congr_fun this f
  have tied : Tied ℓ ψ ρ ρC := by
    intro a x x' e
    rw [← hevC x (hcomb x), ← hC2 _ _ (stL _ _ (hcomb x))]
    simp only [e]
    exact hevC x' _
  have isEv : IsEval ℓ ψ ρH ρHC HLy ev := by
    refine ⟨hH2, ?_, ?_⟩
    · intro h x e
      funext i
      exact fe1 h i (x i) (by rw [e]; exact repr_comb hb x i)
    · exact fun h x r h0 hr => fe3 h x r h0 hr
  have hHV : ∀ y : (Fin g → C) × Module.Dual C (Fin g → C), y ∈ Submodule.span A (Set.range EE) ↔
      (∀ i, y.1 i ∈ (algebraMap A C).range) ∧ (∀ i, y.2 (F i) ∈ (algebraMap A C).range) := by
    intro y
    rw [mem_span_basis_iff EE y, Sum.forall]
    simp [EE, F]
  refine ⟨ρC, ρHC, ev, Submodule.span A (Set.range EE), c1, c2, tied, isEv, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hyV, rfl⟩
      exact ((hHV y).1 hyV).1
    · intro hx'
      exact ⟨(x, 0), (hHV _).2 ⟨hx', fun i => by simp⟩, rfl⟩
  · intro f
    rw [hHV]
    constructor
    · rintro ⟨-, hf⟩ e he
      have : e = ∑ i, e i • F i := by
        ext k
        simp [F, Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_mem (he i) (hf i)
    · intro hf
      refine ⟨fun i => by simp, fun i => hf _ fun k => ?_⟩
      by_cases hk : k = i
      · subst hk
        simpa [F] using one_mem (algebraMap A C).range
      · simpa [F, Pi.single_apply, hk] using zero_mem (algebraMap A C).range
  · intro ht
    have hspan : Submodule.span Ω (Set.range fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
        ρH (RingOfIntegers.basis E q.2) (t q.1)) = ⊤ := by
      have := hx.1.2.1
      rw [hx.1.2.2, Submodule.span_span_of_tower] at this
      exact this
    let T : Module.Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) Ω (Vs × Module.Dual Ω Vs) :=
      Module.Basis.mk hx.1.1 hspan.ge
    have hTc : ∀ q, T q = ρH (RingOfIntegers.basis E q.2) (t q.1) := fun q => by simp [T]
    have hT : ∀ q, T q ∈ HLy := fun q => by
      rw [hTc]
      exact sty _ _ (ht q.1)
    have hBT : Submodule.span R (Set.range B) = Submodule.span R (Set.range T) := by
      rw [← eqx, hx.1.2.2]
      congr 2
      exact (Module.Basis.coe_mk hx.1.1 hspan.ge).symm
    obtain ⟨f1, f2⟩ := free_transport (A := A) B T R R' hR hBT HLy hBy hT EE ψ ev (fun j => hH1' j _) hψ
    have hfam : (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
        ρHC (RingOfIntegers.basis E q.2) (ev ⟨t q.1, ht q.1⟩)) = fun q => ev ⟨T q, hT q⟩ := by
      funext q
      rw [← hH2 _ _ (sty _ _ (ht q.1))]
      congr 2
      exact (hTc q).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hfam]; exact f1
    · rw [Submodule.span_span_of_tower]
      exact EE.span_eq
    · rw [hfam]; exact f2
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
