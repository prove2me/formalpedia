-- Prove2me | solution 1 for GlobalTheory.DatumMove.exists_unitary_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:39:08.087526+00:00
-- url     : https://prove2.me/submissions/59d912a2-b313-478a-b44e-c3a9b8bd9cdb

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fe.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEqSumIndicatorOfRightInvariant
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_db.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_UnimodularStandardLattice
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_RepTrivial_inc_apply
import Theorems.hex_43.hex_b0.Thm_GlobalTheory_RepTrivial_inc_injective
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_RepTrivial_inc_surjective
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_RepTrivial_red_apply
import Theorems.hex_8a.hex_40.Thm_GlobalTheory_RepTrivial_red_surjective
import Theorems.hex_c5.hex_67.Thm_GlobalTheory_RepTrivial_repExists
import Theorems.hex_6d.hex_bd.Thm_GlobalTheory_Survey_UnimodularStandardLattice_mem_stdLat
import Theorems.hex_a0.hex_ef.Thm_GlobalTheory_Survey_UnimodularStandardLattice_unimod_std
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Algebra
variable {O Q n : Type*} [CommRing O] [AddCommGroup Q] [Module O Q] [Fintype n] [DecidableEq n]
private theorem forall_sub_mem_iff_mapMatrix_eq {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (S : Ideal R)
    (X Y : Matrix n n R) :
    (∀ i j, (X - Y) i j ∈ S) ↔ (Ideal.Quotient.mk S).mapMatrix X = (Ideal.Quotient.mk S).mapMatrix Y := by
  constructor
  · intro h
    refine Matrix.ext fun i j => ?_
    have h1 := h i j
    rw [Matrix.sub_apply] at h1
    exact Ideal.Quotient.eq.2 h1
  · intro h i j
    have h1 := congrArg (fun A : Matrix n n (R ⧸ S) => A i j) h
    rw [Matrix.sub_apply]
    exact Ideal.Quotient.eq.1 h1
end Algebra
end GlobalTheory.DatumMove
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Algebra
variable {O Q n : Type*} [CommRing O] [AddCommGroup Q] [Module O Q] [Fintype n] [DecidableEq n]
private theorem mulVec_mem_of_forall_entry_mem {R n : Type*} [CommRing R] [Fintype n] (S : Ideal R) (X : Matrix n n R)
    (x : n → R) (h : ∀ i j, X i j ∈ S) (j : n) : (X *ᵥ x) j ∈ S := by
  show ∑ k, X j k * x k ∈ S
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h j k)
end Algebra
end GlobalTheory.DatumMove
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Algebra
variable {O Q n : Type*} [CommRing O] [AddCommGroup Q] [Module O Q] [Fintype n] [DecidableEq n]
private theorem mulVec_mem_of_forall_vec_mem {R n : Type*} [CommRing R] [Fintype n] (S : Ideal R) (X : Matrix n n R)
    (x : n → R) (h : ∀ k, x k ∈ S) (j : n) : (X *ᵥ x) j ∈ S := by
  show ∑ k, X j k * x k ∈ S
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (h k)
end Algebra
end GlobalTheory.DatumMove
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.DatumMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
theorem solution (H : Host E) {M bad : ℕ} (hM : 0 < M) (hbad : 0 < bad)
    (B : Matrix (Fin n) (Fin n) (𝓞 E))
    (hB : ∀ i j, (B * (B.map H.bar)ᵀ - 1) i j ∈ Ideal.span {(M : 𝓞 E)}) :
    ∃ γ : Matrix (Fin n) (Fin n) E, IsUnitaryM γ ∧ (actLat γ ⟨stdLat E n⟩).TrivAt bad ∧
      (actLat γ ⟨stdLat E n⟩).TrivAt M ∧ ∀ j, CongAt M (fun i => γ i j) fun i => (B i j : E) := by
  classical
  set S := Ideal.span {(M : 𝓞 E)} with hS
  have hB2 : ∀ i j, ((B.map H.bar)ᵀ * B - 1) i j ∈ S := by
    have h1 := (forall_sub_mem_iff_mapMatrix_eq S _ _).1 hB
    rw [map_mul, map_one] at h1
    refine (forall_sub_mem_iff_mapMatrix_eq S _ _).2 ?_
    rw [map_mul, map_one]
    first
      | exact Matrix.mul_eq_one_comm.1 h1
      | exact mul_eq_one_comm.1 h1
      | exact Matrix.mul_eq_one_comm.mp h1
  let e := LinearEquiv.ofBijective (GlobalTheory.RepTrivial.inc E n)
    ⟨GlobalTheory.RepTrivial.inc_injective, GlobalTheory.RepTrivial.inc_surjective⟩
  let ι : (stdLat E n) →ₗ[𝓞 E] StdMod E n M := GlobalTheory.RepTrivial.red E n M ∘ₗ B.mulVecLin ∘ₗ e.symm.toLinearMap
  have hι : ∀ a : Fin n → 𝓞 E, ι (e a) = GlobalTheory.RepTrivial.red E n M (B *ᵥ a) := by
    intro a
    simp [ι]
  have hred0 : ∀ x : Fin n → 𝓞 E, GlobalTheory.RepTrivial.red E n M x = 0 ↔ ∀ j, x j ∈ S := by
    intro x
    constructor
    · intro h j
      have := congrFun h j
      rw [GlobalTheory.RepTrivial.red_apply] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · intro h
      funext j
      rw [GlobalTheory.RepTrivial.red_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h j)
  have hecoe : ∀ (a : Fin n → 𝓞 E) (j : Fin n), ((e a : stdLat E n) : Fin n → E) j = (a j : E) := by
    intro a j
    exact GlobalTheory.RepTrivial.inc_apply a j
  have hbarS : ∀ s ∈ S, H.bar s ∈ S := by
    intro s hs
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hiso : IsIsomMod ⟨stdLat E n⟩ M ι := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := GlobalTheory.RepTrivial.red_surjective (E := E) (n := n) M y
      refine ⟨e ((B.map H.bar)ᵀ *ᵥ x), ?_⟩
      rw [hι, ← sub_eq_zero, ← map_sub, hred0]
      intro j
      rw [Matrix.mulVec_mulVec]
      have : (B * (B.map H.bar)ᵀ) *ᵥ x - x = (B * (B.map H.bar)ᵀ - 1) *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [this]
      exact mulVec_mem_of_forall_entry_mem S _ x hB j
    · intro v
      obtain ⟨a, rfl⟩ := e.surjective v
      rw [hι, hred0]
      constructor
      · intro h
        have ha : ∀ j, a j ∈ S := by
          intro j
          have h1 := mulVec_mem_of_forall_vec_mem S (B.map H.bar)ᵀ (B *ᵥ a) h j
          have h2 := mulVec_mem_of_forall_entry_mem S _ a hB2 j
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h2
          have := S.sub_mem h1 h2
          simpa using this
        choose t ht using fun j => Ideal.mem_span_singleton'.1 (ha j)
        refine ⟨fun j => (t j : E), ?_, ?_⟩
        · exact (GlobalTheory.Survey.UnimodularStandardLattice.mem_stdLat _).2 fun j => ⟨t j, rfl⟩
        · funext j
          rw [hecoe, ← ht j]
          simp [mul_comm]
      · rintro ⟨u, hu, hv⟩ j
        choose b hb using (GlobalTheory.Survey.UnimodularStandardLattice.mem_stdLat u).1 hu
        apply mulVec_mem_of_forall_vec_mem S B a _ j
        intro k
        have h1 := congrFun hv k
        rw [hecoe] at h1
        have h3 : ((a k : 𝓞 E) : E) = (((M : 𝓞 E) * b k : 𝓞 E) : E) := by
          have hbk := hb k
          have h1' := h1
          push_cast at hbk h1' ⊢
          rw [h1', Pi.smul_apply, ← hbk, smul_eq_mul]
          all_goals first | rfl | simp
        have h2 : a k = (M : 𝓞 E) * b k := by
          first
            | exact NumberField.RingOfIntegers.coe_injective h3
            | exact NumberField.RingOfIntegers.ext h3
            | exact_mod_cast h3
        rw [h2]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · intro v w x y hx hy
      obtain ⟨a, rfl⟩ := e.surjective v
      obtain ⟨a', rfl⟩ := e.surjective w
      have hxa : ∀ j, x j - (B *ᵥ a) j ∈ S := by
        intro j
        have := hx j
        rw [hι, GlobalTheory.RepTrivial.red_apply] at this
        exact Ideal.Quotient.eq.1 this.symm
      have hya : ∀ j, y j - (B *ᵥ a') j ∈ S := by
        intro j
        have := hy j
        rw [hι, GlobalTheory.RepTrivial.red_apply] at this
        exact Ideal.Quotient.eq.1 this.symm
      have hbarv : ∀ j, H.bar ((B *ᵥ a') j) = ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) j := by
        intro j
        simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hT : ∀ i j, ((Bᵀ * B.map H.bar) - 1) i j ∈ S := by
        intro i j
        have e1 : ((Bᵀ * B.map H.bar) - 1) i j = ((B.map H.bar)ᵀ * B - 1) j i := by
          simp [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
        rw [e1]
        exact hB2 j i
      have hdot : (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) -
          a ⬝ᵥ (fun l => H.bar (a' l)) ∈ S := by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← dotProduct_sub,
          ← Matrix.one_mulVec (fun l => H.bar (a' l)), Matrix.mulVec_mulVec, mul_one, ← Matrix.sub_mulVec]
        exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (mulVec_mem_of_forall_entry_mem S _ _ hT j)
      have key : ∑ j, a j * H.bar (a' j) - ∑ j, x j * H.bar (y j) ∈ S := by
        have e3 : ∑ j, x j * H.bar (y j) - (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) ∈ S := by
          show ∑ j, x j * H.bar (y j) - ∑ j, (B *ᵥ a) j * ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) j ∈ S
          rw [← Finset.sum_sub_distrib]
          refine Ideal.sum_mem _ fun j _ => ?_
          rw [← hbarv]
          have : x j * H.bar (y j) - (B *ᵥ a) j * H.bar ((B *ᵥ a') j) =
              (x j - (B *ᵥ a) j) * H.bar (y j) + (B *ᵥ a) j * H.bar (y j - (B *ᵥ a') j) := by
            rw [map_sub]
            ring
          rw [this]
          exact S.add_mem (Ideal.mul_mem_right _ _ (hxa j)) (Ideal.mul_mem_left _ _ (hbarS _ (hya j)))
        have := S.add_mem hdot e3
        have e4 : ∑ j, a j * H.bar (a' j) - ∑ j, x j * H.bar (y j) =
            -(((B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))) - a ⬝ᵥ (fun l => H.bar (a' l))) +
              (∑ j, x j * H.bar (y j) - (B *ᵥ a) ⬝ᵥ ((B.map H.bar) *ᵥ (fun l => H.bar (a' l))))) := by
          simp only [dotProduct]
          ring
        rw [e4]
        exact S.neg_mem this
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 key
      refine ⟨t, ?_⟩
      simp only [hecoe]
      have := congrArg (fun z : 𝓞 E => (z : E)) ht
      simp only [map_sub, map_sum, map_mul, H.bar_eq] at this
      push_cast [H.bar_eq] at this
      linear_combination -this
  obtain ⟨γ, hγ, h1, h2, h3⟩ := GlobalTheory.RepTrivial.repExists E n H.unram M bad hM hbad ⟨stdLat E n⟩ ι
    GlobalTheory.Survey.UnimodularStandardLattice.unimod_std hiso
  refine ⟨γ, hγ, h1, h2, fun j => ?_⟩
  have h4 := h3 (e (Pi.single j 1)) (fun i => B i j) (fun i => by
    rw [hι, GlobalTheory.RepTrivial.red_apply, Matrix.mulVec_single_one]
    rfl)
  have h5 : (γ *ᵥ ((e (Pi.single j 1) : stdLat E n) : Fin n → E)) = fun i => γ i j := by
    funext i
    have : ((e (Pi.single j 1) : stdLat E n) : Fin n → E) = Pi.single j 1 := by
      funext k
      rw [hecoe]
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [this, Matrix.mulVec_single_one]
    rfl
  rw [h5] at h4
  exact h4
