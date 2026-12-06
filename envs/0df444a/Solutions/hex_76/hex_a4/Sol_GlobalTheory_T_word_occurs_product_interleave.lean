-- Prove2me | solution 1 for GlobalTheory.T.word_occurs_product_interleave
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:39:18.002776+00:00
-- url     : https://prove2.me/submissions/410ef237-0809-4a63-a067-fc6439d37a21

import Mathlib
import Definitions.hex_87.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursProductInterleave
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_43.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursProductInterleaveStatement
import Theorems.hex_49.hex_8b.Thm_GlobalTheory_CompanionTheory_GeoLink_geometricLemma
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_CompanionTheory_SocleJm_isIrreducible_piTensor
import Theorems.hex_f6.hex_1d.Thm_GlobalTheory_CompanionTheory_WordProd_col_equiv
import Theorems.hex_65.hex_95.Thm_GlobalTheory_CompanionTheory_WordProd_interleave_embed
import Theorems.hex_8a.hex_79.Thm_GlobalTheory_CompanionTheory_WordProd_row_ne_zero
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_CompanionTheory_WordProd_sum_ite_range
import Theorems.hex_f7.hex_10.Thm_GlobalTheory_JHMult_step_iff
import Theorems.hex_5e.hex_af.Thm_GlobalTheory_JHMult_step_map
import Theorems.hex_a5.hex_d4.Thm_GlobalTheory_JHMult_subMap_mono
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_SmGL_JacquetOfInducedFiltration_jhMult_eq
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self
import Theorems.hex_07.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_WordProd_jm_congr__10889d0fa2d8
import Theorems.hex_be.hex_94.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_rep_6ef5aaba1c59
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
namespace GlobalTheory.CompanionTheory.WordProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem jhMult_jac_multiProd_ne_zero {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    [Fintype n] [DecidableEq n] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    (E : (Σ i, m i) ≃ n) (E' : (Σ j, m' j) ≃ n)
    {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (ρ : ∀ i, Representation ℂ (GL (m i) k) (X i)) (hs : ∀ i, IsSmooth (ρ i))
    (hl : ∀ i, HasFiniteLength (ρ i)) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (Levi k m') Y) (hτ : τ.IsIrreducible) (hτs : IsSmooth τ)
    (b₀ : SizeMatrix m m') (s₀ : ∀ i j, IrrCl (GL (Fin (b₀.1 i j)) k))
    (hrow : ∀ (f : ∀ i, (Σ j, Fin (b₀.1 i j)) ≃ m i) i,
      jhMult (piTensor fun j => (s₀ i j).rep.ρ) (jac (f i) (ρ i)) ≠ 0)
    (hcol : ∀ g : ∀ j, (Σ i, Fin (b₀.1 i j)) ≃ m' j,
      jhMult τ (piTensor fun j => multiProd (g j) fun i => (s₀ i j).rep.ρ) ≠ 0) :
    jhMult τ (jac E' (multiProd E ρ)) ≠ 0 := by
  classical
  haveI : Fintype (SizeMatrix m m') := Fintype.ofFinite _
  have hG := GlobalTheory.CompanionTheory.GeoLink.geometricLemma k
  let f : ∀ (b : SizeMatrix m m') i, (Σ j, Fin (b.1 i j)) ≃ m i := fun b => b.nonempty_rows.some
  let g : ∀ (b : SizeMatrix m m') j, (Σ i, Fin (b.1 i j)) ≃ m' j := fun b => b.nonempty_cols.some
  rw [multiProd, hG.1.jhMult_eq E E' (isSmooth_piTensor hs) f g hτ]
  intro h0
  refine absurd ((Finset.sum_eq_zero_iff.1 h0) b₀ (Finset.mem_univ _)) ?_
  obtain ⟨T, hTout, hT⟩ := hG.2 α β m m' (fun i j => Fin (b₀.1 i j)) (f b₀) (g b₀) X ρ hs hl
  rw [show jhMult τ (cellFunctor (f b₀) (g b₀) (piTensor ρ)) = _ from hT ⟨Y, τ, hτs, hτ⟩]
  have hmem : s₀ ∈ T := by
    by_contra hn
    obtain ⟨i, hi⟩ := hTout s₀ hn
    exact hrow (f b₀) i hi
  intro hsum
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hrow (f b₀) i) (hcol (g b₀))
    ((Finset.sum_eq_zero_iff.1 hsum) s₀ hmem)
end GlobalTheory.CompanionTheory.WordProd
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
namespace GlobalTheory.SmGL
section General
variable {F G V W U : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
end General
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
namespace GlobalTheory.CompanionTheory.WordProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem wd_prod₂_of_interleave_fin (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (X : Fin 2 → IrrGL k)
    (u v w : List (IrrGL k)) (hxu : Wd (X 0).rep u) (hyv : Wd (X 1).rep v) (hw : Zc.Comb.Interleave u v w) :
    Wd (prod₂ (X 0).rep (X 1).rep) w := by
  classical
  obtain ⟨hdu, hju⟩ := hxu
  obtain ⟨hdv, hjv⟩ := hyv
  have hE := interleave_embed (T := IrrGL k) hw
  obtain ⟨r, σ₀, σ₁, hE⟩ := hE
  obtain ⟨hr0, hr1, hw0, hw1⟩ := hE
  let n := w.length
  let m : Fin 2 → Type := fun i => Fin (X i).1
  let m' : Fin n → Type := fun j => Fin (w.get j).1
  have hdeg0 : ∑ a, (w.get (σ₀ a)).1 = (X 0).1 := by
    rw [← hdu]; exact Finset.sum_congr rfl fun a _ => by rw [hw0]
  have hdeg1 : ∑ a, (w.get (σ₁ a)).1 = (X 1).1 := by
    rw [← hdv]; exact Finset.sum_congr rfl fun a _ => by rw [hw1]
  have hrow : ∀ i : Fin 2, ∑ j, (if r j = i then (w.get j).1 else 0) = (X i).1 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (sum_ite_range σ₀ _ hr0 _).trans hdeg0
    · exact (sum_ite_range σ₁ _ hr1 _).trans hdeg1
  have hsplit : ∀ j, (w.get j).1 =
      (if r j = 0 then (w.get j).1 else 0) + (if r j = 1 then (w.get j).1 else 0) := by
    intro j
    rcases Fin.exists_fin_two.1 ⟨r j, rfl⟩ with h | h <;> simp [h]
  have hd' : ∑ j, (w.get j).1 = (X 0).1 + (X 1).1 := by
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (hrow 0) (hrow 1)
  have hd : ∑ a, (X a).1 = (X 0).1 + (X 1).1 := Fin.sum_univ_two _
  let b₀ : SizeMatrix m m' := ⟨fun i j => if r j = i then (w.get j).1 else 0, fun i => by
    simpa [m] using hrow i, fun j => by
    rcases Fin.exists_fin_two.1 ⟨r j, rfl⟩ with h | h <;> simp [m', h]⟩
  let ρ : ∀ i, Representation ℂ (GL (m i) k) (X i).2.rep.V := fun i => (X i).rep
  have hs : ∀ i, IsSmooth (ρ i) := fun i => (X i).2.rep.smooth
  have hl : ∀ i, HasFiniteLength (ρ i) := fun i => hasFiniteLength_of_isIrreducible (X i).2.rep.irr
  let τ := piTensor fun j : Fin n => (w.get j).rep
  have hτ : τ.IsIrreducible := GlobalTheory.CompanionTheory.SocleJm.isIrreducible_piTensor hA w.get
  have hτs : IsSmooth τ := isSmooth_piTensor fun j => (w.get j).2.rep.smooth
  let s₀ : ∀ i j, IrrCl (GL (Fin (b₀.1 i j)) k) := fun i j => clOf (w.get j) (b₀.1 i j)
  have hrowf : ∀ (f : ∀ i, (Σ j, Fin (b₀.1 i j)) ≃ m i) i,
      jhMult (piTensor fun j => (s₀ i j).rep.ρ) (jac (f i) (ρ i)) ≠ 0 := by
    intro f
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine row_ne_zero (X 0).rep (hs 0) w.get σ₀ (fun j => b₀.1 0 j) (fun a => ?_) (fun j hj => ?_) hdeg0
        (f 0) ?_
      · simp [b₀, (hr0 (σ₀ a)).2 ⟨a, rfl⟩]
      · simp [b₀, mt (hr0 j).1 hj]
      · rw [jm_congr' (funext hw0) hdeg0 hdu]; exact hju
    · refine row_ne_zero (X 1).rep (hs 1) w.get σ₁ (fun j => b₀.1 1 j) (fun a => ?_) (fun j hj => ?_) hdeg1
        (f 1) ?_
      · simp [b₀, (hr1 (σ₁ a)).2 ⟨a, rfl⟩]
      · simp [b₀, mt (hr1 j).1 hj]
      · rw [jm_congr' (funext hw1) hdeg1 hdv]; exact hjv
  have hcolf : ∀ g : ∀ j, (Σ i, Fin (b₀.1 i j)) ≃ m' j,
      jhMult τ (piTensor fun j => multiProd (g j) fun i => (s₀ i j).rep.ρ) ≠ 0 := by
    intro g
    have hcol : ∀ j, Nonempty ((multiProd (g j) fun i => (s₀ i j).rep.ρ).Equiv (w.get j).rep) := fun j =>
      col_equiv (w.get j) (fun i => b₀.1 i j) (r j) (by simp [b₀]) (fun i hi => by simp [b₀, Ne.symm hi])
        (g j)
    rw [jhMult_congr_right τ (piTensorEquiv fun j => (hcol j).some), jhMult_self hτ]
    exact one_ne_zero
  refine ⟨hd', ?_⟩
  have hφ : Nonempty ((prod₂ (X 0).rep (X 1).rep).Equiv (prodIrr X hd)) :=
    nonempty_prod₂_equiv_prodIrr_rep X hd
  let E' := stdBlocks (fun a => (w.get a).1) hd'
  have e1 : jm w.get hd' (prod₂ (X 0).rep (X 1).rep) = jhMult τ (jac E' (prodIrr X hd)) :=
    jhMult_congr_right τ (GlobalTheory.SmGL.Exponents.jacEquiv E' hφ.some)
  rw [e1]
  exact jhMult_jac_multiProd_ne_zero (stdBlocks (fun a => (X a).1) hd) E' ρ hs hl τ hτ hτs b₀ s₀ hrowf hcolf
end GlobalTheory.CompanionTheory.WordProd
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
namespace GlobalTheory.CompanionTheory.WordProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem wd_prod₂_of_interleave (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (x y : IrrGL k)
    (u v w : List (IrrGL k)) (_hu : ∀ c ∈ u, c.IsCusp) (_hv : ∀ c ∈ v, c.IsCusp) (hxu : Wd x.rep u)
    (hyv : Wd y.rep v) (hw : Zc.Comb.Interleave u v w) : Wd (prod₂ x.rep y.rep) w := by
  obtain ⟨X, rfl, rfl⟩ : ∃ X : Fin 2 → IrrGL k, X 0 = x ∧ X 1 = y := ⟨![x, y], rfl, rfl⟩
  exact wd_prod₂_of_interleave_fin hA X u v w hxu hyv hw
end GlobalTheory.CompanionTheory.WordProd
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL), ∀ (x y : IrrGL k) (u v w : List (IrrGL k)), (∀ c ∈ u, c.IsCusp) → (∀ c ∈ v, c.IsCusp) → Wd x.rep u → Wd y.rep v → Zc.Comb.Interleave u v w → Wd (prod₂ x.rep y.rep) w := by
  first | exact @GlobalTheory.CompanionTheory.WordProd.wd_prod₂_of_interleave | exact GlobalTheory.CompanionTheory.WordProd.wd_prod₂_of_interleave | (intros; apply GlobalTheory.CompanionTheory.WordProd.wd_prod₂_of_interleave <;> assumption)
