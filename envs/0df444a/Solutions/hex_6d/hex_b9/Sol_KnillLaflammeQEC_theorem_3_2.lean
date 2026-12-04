-- Prove2me | solution 1 for KnillLaflammeQEC.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @utkuokur
-- created : 2026-12-04T19:05:39.838392+00:00
-- url     : https://prove2.me/submissions/af5cd573-bd4f-45cc-9149-e0def6ce9b44

import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_68.hex_26.Def_KnillLaflammeQEC_IsCorrecting
import Theorems.hex_7a.hex_e7.Thm_KnillLaflammeQEC_theorem_3_1
import Theorems.hex_37.hex_40.Thm_KnillLaflammeQEC_forward_computation
import Theorems.hex_8d.hex_2e.Thm_KnillLaflammeQEC_eq_24_25
import Theorems.hex_08.hex_52.Thm_KnillLaflammeQEC_exists_unitary_of_inner_eq
import Theorems.hex_df.hex_e6.Thm_KnillLaflammeQEC_isKrausFamily_of_projections

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate

namespace KnillLaflammeQEC.Aux32

variable {ι : Type*} [Fintype ι]

theorem act_add (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    act M (x + y) = act M x + act M y := by
  simp [act, Matrix.mulVec_add]

theorem act_smul (M : Matrix ι ι ℂ) (c : ℂ) (x : EuclideanSpace ℂ ι) :
    act M (c • x) = c • act M x := by
  simp [act, Matrix.mulVec_smul]

theorem act_mul (M N : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    act (M * N) x = act M (act N x) := by
  simp [act, Matrix.mulVec_mulVec]

theorem one_act [DecidableEq ι] (x : EuclideanSpace ℂ ι) : act (1 : Matrix ι ι ℂ) x = x := by
  simp [act]

/-- The action of a matrix as a linear map. -/
noncomputable def actL (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun := act M
  map_add' := act_add M
  map_smul' := act_smul M

theorem actL_apply (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : actL M x = act M x := rfl

/-- The conjugate transpose is the adjoint. -/
theorem inner_act_left (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act M x) y = inner ℂ x (act Mᴴ y) := by
  classical
  have h1 : ∀ (N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι),
      act N z = Matrix.toEuclideanLin N z := fun N z => rfl
  rw [h1, h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- A unitary matrix preserves inner products. -/
theorem inner_unitary [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (act (U : Matrix ι ι ℂ) x) (act (U : Matrix ι ι ℂ) y) = inner ℂ x y := by
  have h : ((U : Matrix ι ι ℂ))ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    have h' := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using h'
  rw [inner_act_left, ← act_mul, h, one_act]

/-- Orthogonality of the generators extends to the spans. -/
theorem inner_span_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : E →ₗ[ℂ] E) (s t : Set E)
    (h : ∀ x ∈ s, ∀ y ∈ t, inner ℂ (f x) (g y) = 0) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ t, inner ℂ (f x) (g y) = 0 := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, inner_smul_right, hy, mul_zero]
  | zero => simp
  | add x z _ _ hx hz => rw [map_add, inner_add_left, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]

/-- The vectors `|ν^i_r⟩ = U_i |ν⁰_r⟩` form an orthonormal family. -/
theorem ortho_family [DecidableEq ι] {κ ρ α : Type*} [DecidableEq κ] [DecidableEq ρ]
    (A : α → Matrix ι ι ℂ) (e : κ → EuclideanSpace ℂ ι) (i₀ : κ)
    (U : κ → Matrix.unitaryGroup ι ℂ)
    (hU : ∀ (i : κ) (a : α),
      act (U i : Matrix ι ι ℂ) (act (A a) (e i₀)) = act (A a) (e i))
    (ν₀ : ρ → EuclideanSpace ℂ ι) (hν₀ : Orthonormal ℂ ν₀)
    (hν₀span : Submodule.span ℂ (Set.range ν₀) =
      Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)))
    (h20 : ∀ i j : κ, i ≠ j → ∀ a b : α,
      inner ℂ (e i) (act ((A a)ᴴ * A b) (e j)) = 0) :
    ∀ (i : κ) (r : ρ) (j : κ) (s : ρ),
      inner ℂ (act (U i : Matrix ι ι ℂ) (ν₀ r)) (act (U j : Matrix ι ι ℂ) (ν₀ s)) =
        if i = j ∧ r = s then (1 : ℂ) else 0 := by
  intro i r j s
  by_cases hij : i = j
  · subst hij
    rw [inner_unitary, orthonormal_iff_ite.mp hν₀ r s]
    simp
  · have hz := inner_span_zero (actL (U i : Matrix ι ι ℂ)) (actL (U j : Matrix ι ι ℂ))
      (Set.range fun a => act (A a) (e i₀)) (Set.range fun a => act (A a) (e i₀)) (by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        rw [actL_apply, actL_apply, hU i a, hU j b, inner_act_left, ← act_mul]
        exact h20 i j hij a b)
    have hr : ν₀ r ∈ Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) := by
      rw [← hν₀span]; exact Submodule.subset_span ⟨r, rfl⟩
    have hs : ν₀ s ∈ Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) := by
      rw [← hν₀span]; exact Submodule.subset_span ⟨s, rfl⟩
    have h0 := hz _ hr _ hs
    rw [actL_apply, actL_apply] at h0
    rw [h0, if_neg (fun h => hij h.1)]

/-- The sum of the rank-one operators `|w_s⟩⟨w_s|` of an orthonormal family is an orthogonal
projection. -/
theorem proj_family {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → EuclideanSpace ℂ ι)
    (hw : ∀ s t, inner ℂ (w s) (w t) = if s = t then (1 : ℂ) else 0) :
    (∑ s, Matrix.vecMulVec (WithLp.ofLp (w s)) (star (WithLp.ofLp (w s))))ᴴ =
        ∑ s, Matrix.vecMulVec (WithLp.ofLp (w s)) (star (WithLp.ofLp (w s))) ∧
      (∑ s, Matrix.vecMulVec (WithLp.ofLp (w s)) (star (WithLp.ofLp (w s)))) *
        (∑ s, Matrix.vecMulVec (WithLp.ofLp (w s)) (star (WithLp.ofLp (w s)))) =
        ∑ s, Matrix.vecMulVec (WithLp.ofLp (w s)) (star (WithLp.ofLp (w s))) := by
  constructor
  · rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Matrix.conjTranspose_vecMulVec, star_star]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [Matrix.vecMulVec_mul_vecMulVec]
      have h1 : star (WithLp.ofLp (w s)) ⬝ᵥ WithLp.ofLp (w s) = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, hw, if_pos rfl]
      rw [h1, one_smul]
    · intro t _ hts
      rw [Matrix.vecMulVec_mul_vecMulVec]
      have h0 : star (WithLp.ofLp (w s)) ⬝ᵥ WithLp.ofLp (w t) = 0 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, hw,
          if_neg (Ne.symm hts)]
      rw [h0, zero_smul]
      ext a b
      simp [Matrix.vecMulVec_apply]
    · simp

/-- The complement of an orthogonal projection is an orthogonal projection. -/
theorem proj_compl [DecidableEq ι] (Q : Matrix ι ι ℂ) (hQ : Qᴴ = Q ∧ Q * Q = Q) :
    (1 - Q)ᴴ = 1 - Q ∧ (1 - Q) * (1 - Q) = 1 - Q := by
  constructor
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.1]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hQ.2, sub_self, sub_zero]

end KnillLaflammeQEC.Aux32

open KnillLaflammeQEC KnillLaflammeQEC.Aux32 in
theorem solution {ι α κ : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule ℂ (EuclideanSpace ℂ ι)) (A : α → Matrix ι ι ℂ)
    (e : κ → EuclideanSpace ℂ ι) (he : Orthonormal ℂ e)
    (hspan : Submodule.span ℂ (Set.range e) = C) :
    (∃ (m : ℕ) (R : Fin m → Matrix ι ι ℂ), QAlgorithms.IsKrausFamily R ∧ IsCorrecting C R A) ↔
      ∀ i j : κ, i ≠ j → ∀ a b : α,
        inner ℂ (e i) (QAlgorithms.act ((A a)ᴴ * A b) (e i)) =
            inner ℂ (e j) (QAlgorithms.act ((A a)ᴴ * A b) (e j)) ∧
          inner ℂ (e i) (QAlgorithms.act ((A a)ᴴ * A b) (e j)) = 0 := by
  classical
  constructor
  · -- necessity: the forward computation
    rintro ⟨m, R, hR, hA⟩ i j hij a b
    obtain ⟨c, hc⟩ := forward_computation C R A hR hA e he hspan
    rw [hc a b i i, hc a b j j, hc a b i j, if_pos rfl, if_pos rfl, if_neg hij]
    exact ⟨rfl, rfl⟩
  · -- sufficiency: the recovery operator of Eqs. (22)–(23)
    intro h
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
    · -- the code is the zero space
      have hC : C = ⊥ := by rw [← hspan, Set.range_eq_empty e, Submodule.span_empty]
      refine ⟨1, fun _ => 1, by simp [QAlgorithms.IsKrausFamily], fun a => ?_⟩
      show A a ∈ correctableSet C (fun _ : Fin 1 => (1 : Matrix ι ι ℂ))
      refine ((theorem_3_1 C _).1 (A a)).mpr fun r => ⟨0, fun ψ hψ => ?_⟩
      rw [hC, Submodule.mem_bot] at hψ
      rw [hψ]
      simp [act]
    · have : Finite κ := he.linearIndependent.finite
      have : Fintype κ := Fintype.ofFinite κ
      have h20 : ∀ i j : κ, i ≠ j → ∀ a b : α,
          inner ℂ (e i) (act ((A a)ᴴ * A b) (e j)) = 0 := fun i j hij a b => (h i j hij a b).2
      -- the unitaries `U_i`
      have hUex : ∀ i, ∃ Ui ∈ Matrix.unitaryGroup ι ℂ,
          ∀ a, act Ui (act (A a) (e i₀)) = act (A a) (e i) := by
        intro i
        refine exists_unitary_of_inner_eq (fun a => act (A a) (e i₀))
          (fun a => act (A a) (e i)) fun a b => ?_
        show inner ℂ (act (A a) (e i₀)) (act (A b) (e i₀)) =
          inner ℂ (act (A a) (e i)) (act (A b) (e i))
        rw [inner_act_left, ← act_mul, inner_act_left, ← act_mul]
        by_cases hi : i₀ = i
        · rw [hi]
        · exact (h i₀ i hi a b).1
      choose U' hU'mem hU' using hUex
      obtain ⟨U, hUdef⟩ : ∃ U : κ → Matrix.unitaryGroup ι ℂ,
          ∀ i, (U i : Matrix ι ι ℂ) = U' i := ⟨fun i => ⟨U' i, hU'mem i⟩, fun _ => rfl⟩
      have hU : ∀ (i : κ) (a : α),
          act (U i : Matrix ι ι ℂ) (act (A a) (e i₀)) = act (A a) (e i) := by
        intro i a
        rw [hUdef]
        exact hU' i a
      -- an orthonormal basis `ν⁰` of `V⁰`
      obtain ⟨n, ν₀, hν₀, hν₀span⟩ : ∃ (n : ℕ) (ν₀ : Fin n → EuclideanSpace ℂ ι),
          Orthonormal ℂ ν₀ ∧ Submodule.span ℂ (Set.range ν₀) =
            Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) := by
        set W : Submodule ℂ (EuclideanSpace ℂ ι) :=
          Submodule.span ℂ (Set.range fun a => act (A a) (e i₀)) with hW
        have b := stdOrthonormalBasis ℂ W
        refine ⟨_, fun r => (b r : EuclideanSpace ℂ ι), ?_, ?_⟩
        · exact b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
        · have h1 : (Set.range fun r => (b r : EuclideanSpace ℂ ι)) =
              W.subtype '' Set.range b := by
            rw [← Set.range_comp]
            rfl
          rw [h1, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
            Submodule.map_subtype_top]
      have horth := ortho_family A e i₀ U hU ν₀ hν₀ hν₀span h20
      -- the unitaries `V_r`
      have hVex : ∀ r, ∃ Vr ∈ Matrix.unitaryGroup ι ℂ,
          ∀ i, act Vr (act (U i : Matrix ι ι ℂ) (ν₀ r)) = e i := by
        intro r
        refine exists_unitary_of_inner_eq (fun i => act (U i : Matrix ι ι ℂ) (ν₀ r)) e
          fun i j => ?_
        show inner ℂ (act (U i : Matrix ι ι ℂ) (ν₀ r)) (act (U j : Matrix ι ι ℂ) (ν₀ r)) =
          inner ℂ (e i) (e j)
        rw [horth, orthonormal_iff_ite.mp he i j]
        simp
      choose V' hV'mem hV' using hVex
      obtain ⟨V, hVdef⟩ : ∃ V : Fin n → Matrix.unitaryGroup ι ℂ,
          ∀ r, (V r : Matrix ι ι ℂ) = V' r := ⟨fun r => ⟨V' r, hV'mem r⟩, fun _ => rfl⟩
      have hV : ∀ (i : κ) (r : Fin n),
          act (V r : Matrix ι ι ℂ) (act (U i : Matrix ι ι ℂ) (ν₀ r)) = e i := by
        intro i r
        rw [hVdef]
        exact hV' r i
      -- the projections
      obtain ⟨Pr, hPr⟩ : ∃ Pr : Fin n → Matrix ι ι ℂ, ∀ r, Pr r = ∑ i, Matrix.vecMulVec
          (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))
          (star (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))) := ⟨_, fun _ => rfl⟩
      obtain ⟨O, hO⟩ : ∃ O : Matrix ι ι ℂ, O = 1 - ∑ i, ∑ r, Matrix.vecMulVec
          (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))
          (star (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))) := ⟨_, rfl⟩
      have hPrproj : ∀ r, (Pr r)ᴴ = Pr r ∧ Pr r * Pr r = Pr r := by
        intro r
        rw [hPr r]
        exact proj_family (fun i => act (U i : Matrix ι ι ℂ) (ν₀ r)) fun i j => by
          rw [horth]
          simp
      have hOproj : Oᴴ = O ∧ O * O = O := by
        have hQ := proj_family
          (fun p : κ × Fin n => act (U p.1 : Matrix ι ι ℂ) (ν₀ p.2)) fun p q => by
            rw [horth]
            simp [Prod.ext_iff]
        have hsum : (∑ i, ∑ r, Matrix.vecMulVec
            (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))
            (star (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r))))) =
            ∑ p : κ × Fin n, Matrix.vecMulVec
              (WithLp.ofLp (act (U p.1 : Matrix ι ι ℂ) (ν₀ p.2)))
              (star (WithLp.ofLp (act (U p.1 : Matrix ι ι ℂ) (ν₀ p.2)))) :=
          (Fintype.sum_prod_type' fun i r => Matrix.vecMulVec
            (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r)))
            (star (WithLp.ofLp (act (U i : Matrix ι ι ℂ) (ν₀ r))))).symm
        rw [hO, hsum]
        exact proj_compl _ hQ
      have hsumP : O + ∑ r, Pr r = 1 := by
        rw [hO, Finset.sum_comm]
        simp only [hPr]
        exact sub_add_cancel _ _
      -- the Kraus family, indexed by `Option (Fin n)`
      have hK := isKrausFamily_of_projections
        (fun k : Option (Fin n) => k.elim O Pr)
        (fun k => by
          cases k with
          | none => exact hOproj
          | some r => exact hPrproj r)
        (by rw [Fintype.sum_option]; exact hsumP)
        (fun k : Option (Fin n) => k.elim 1 V)
      have h2425 := eq_24_25 C A e he hspan i₀ U hU ν₀ hν₀ hν₀span h20 V hV
        (fun r => (V r : Matrix ι ι ℂ) * Pr r) (fun r => by rw [hPr r]) O hO
      -- reindexing by `Fin m`
      obtain ⟨eqv⟩ : Nonempty (Fin (Fintype.card (Option (Fin n))) ≃ Option (Fin n)) :=
        ⟨(Fintype.equivFin (Option (Fin n))).symm⟩
      refine ⟨Fintype.card (Option (Fin n)), fun k =>
        (((eqv k).elim 1 V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * (eqv k).elim O Pr,
        ?_, fun a => ?_⟩
      · unfold QAlgorithms.IsKrausFamily at hK ⊢
        rw [← hK]
        exact Equiv.sum_comp eqv fun k : Option (Fin n) =>
          ((((k.elim 1 V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * k.elim O Pr))ᴴ *
            (((k.elim 1 V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) * k.elim O Pr)
      · show A a ∈ correctableSet C _
        refine ((theorem_3_1 C _).1 (A a)).mpr fun k => ?_
        rcases hk : eqv k with _ | r
        · refine ⟨0, fun ψ hψ => ?_⟩
          simp only [Option.elim, Matrix.one_mul, zero_smul,
            show ((1 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = 1 from rfl]
          exact h2425.2 a ψ hψ
        · refine ⟨inner ℂ (ν₀ r) (act (A a) (e i₀)), fun ψ hψ => ?_⟩
          simp only [Option.elim]
          exact h2425.1 a r ψ hψ
