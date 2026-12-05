-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_complement_isotropic_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:36:55.346508+00:00
-- url     : https://prove2.me/submissions/d43ffd35-0b60-4a99-80d1-f6127db8c233

import Mathlib
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_f4.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwichStatement
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_44.hex_c1.Thm_GlobalTheory_IsoCompl_T_zero_of_orth
import Theorems.hex_06.hex_c3.Thm_GlobalTheory_IsoCompl_annih_step
import Theorems.hex_f3.hex_49.Thm_GlobalTheory_IsoCompl_exists_left_inv
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_IsoCompl_exists_left_inv_of_rank
import Theorems.hex_c8.hex_86.Thm_GlobalTheory_IsoCompl_exists_right_inv_of_rank
import Theorems.hex_5e.hex_92.Thm_GlobalTheory_IsoCompl_map_id_eq
import Theorems.hex_2b.hex_91.Thm_GlobalTheory_IsoCompl_orth_of_T_zero
import Theorems.hex_57.hex_76.Thm_GlobalTheory_IsoCompl_proj_ker
import Theorems.hex_18.hex_0e.Thm_GlobalTheory_IsoCompl_proj_sum
import Theorems.hex_a6.hex_ed.Thm_GlobalTheory_IsoCompl_smat_mulVec
import Theorems.hex_42.hex_b3.Thm_GlobalTheory_IsoMean_cplx_rat
import Theorems.hex_d8.hex_f5.Thm_GlobalTheory_MixModel_rat_injective
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsoCompl
section Core3
variable {E R : Type} [Field E] [CommRing R] {w v a b : ℕ}
theorem core (ι : E →+* R) (P : Matrix (Fin w) (Fin a) E) (Q : Matrix (Fin b) (Fin v) E)
    (A : Matrix (Fin a) (Fin w) E) (C : Matrix (Fin v) (Fin b) E)
    (A' : Matrix (Fin w) (Fin a) E) (C' : Matrix (Fin b) (Fin v) E)
    (P' : Matrix (Fin a) (Fin w) E) (Q' : Matrix (Fin v) (Fin b) E)
    (hA : A * A' = 1) (hC : C' * C = 1) (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (hiso : ∀ y : Matrix (Fin a) (Fin b) E, A * (P * y * Q) * C = 0) :
    ∃ (k : ℕ) (B : Fin k → Matrix (Fin w) (Fin v) E),
      (∀ i, A * B i * C = 0) ∧
      (∀ κ : Matrix (Fin w) (Fin v) E, A * κ * C = 0 →
        ∃ (c : Fin k → E) (y : Matrix (Fin a) (Fin b) E), κ = ∑ i, c i • B i + P * y * Q) ∧
      (∀ x : Matrix (Fin w) (Fin v) R, A.map ι * x * C.map ι = 0 →
        ∃ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R), x = ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = 0 → z = 0 ∧ y = 0) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R) (γ : Matrix (Fin w) (Fin v) E),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = γ.map ι →
          (∃ c : Fin k → E, z = ι ∘ c) ∧ ∃ y₀ : Matrix (Fin a) (Fin b) E, y = y₀.map ι) := by
  classical
  let K : Submodule E (Matrix (Fin w) (Fin v) E) :=
    { carrier := {κ | A * κ * C = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_add, Matrix.add_mul, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq] at *
        rw [Matrix.mul_smul, Matrix.smul_mul, hx, smul_zero] }
  let Xs : Submodule E (Matrix (Fin w) (Fin v) E) :=
    { carrier := {x | ∃ y : Matrix (Fin a) (Fin b) E, x = P * y * Q}
      add_mem' := fun {x x'} hx hx' => by
        obtain ⟨y, hy⟩ := hx
        obtain ⟨y', hy'⟩ := hx'
        exact ⟨y + y', by rw [hy, hy', Matrix.mul_add, Matrix.add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c x hx => by
        obtain ⟨y, hy⟩ := hx
        exact ⟨c • y, by rw [hy, Matrix.mul_smul, Matrix.smul_mul]⟩ }
  have hXK : Xs ≤ K := by
    rintro _ ⟨y, rfl⟩
    exact hiso y
  obtain ⟨Cm, hCm⟩ := Submodule.exists_isCompl Xs
  have hsup : Xs ⊔ (Cm ⊓ K) = K := by
    rw [← sup_inf_assoc_of_le Cm hXK, hCm.sup_eq_top, top_inf_eq]
  have hinf : ∀ x, x ∈ Xs → x ∈ Cm ⊓ K → x = 0 := fun x h1 h2 => by
    have : x ∈ Xs ⊓ Cm := ⟨h1, h2.1⟩
    rwa [hCm.inf_eq_bot, Submodule.mem_bot] at this
  let bZ := Module.finBasis E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))
  let B : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → Matrix (Fin w) (Fin v) E :=
    fun i => (bZ i : Matrix (Fin w) (Fin v) E)
  have hBZ : ∀ c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E, ∑ i, c i • B i = ((∑ i, c i • bZ i : (Cm ⊓ K : Submodule E _)) : Matrix (Fin w) (Fin v) E) :=
    fun c => by simp [B, Submodule.coe_sum]
  have hind : ∀ (c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E) (y : Matrix (Fin a) (Fin b) E), ∑ i, c i • B i + P * y * Q = 0 → c = 0 ∧ y = 0 := by
    intro c y h
    have h1 : ∑ i, c i • B i = P * (-y) * Q := by
      rw [eq_neg_of_add_eq_zero_left h, Matrix.mul_neg, Matrix.neg_mul]
    have h0 : ∑ i, c i • B i = 0 := hinf _ ⟨-y, h1⟩ (by rw [hBZ]; exact Subtype.property _)
    have hc : (∑ i, c i • bZ i : (Cm ⊓ K : Submodule E _)) = 0 := Subtype.ext (by rw [← hBZ]; exact h0)
    refine ⟨funext fun i => Fintype.linearIndependent_iff.1 bZ.linearIndependent c hc i, ?_⟩
    rw [h0, zero_add] at h
    calc y = (P' * P) * y * (Q * Q') := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]
      _ = P' * (P * y * Q) * Q' := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have hspan : ∀ κ : Matrix (Fin w) (Fin v) E, A * κ * C = 0 →
      ∃ (c : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) → E) (y : Matrix (Fin a) (Fin b) E), κ = ∑ i, c i • B i + P * y * Q := by
    intro κ hκ
    have hκ' : κ ∈ Xs ⊔ (Cm ⊓ K) := by rw [hsup]; exact hκ
    obtain ⟨x1, hx1, z1, hz1, hsum⟩ := Submodule.mem_sup.1 hκ'
    obtain ⟨y, rfl⟩ := hx1
    refine ⟨fun i => bZ.repr ⟨z1, hz1⟩ i, y, ?_⟩
    rw [hBZ, bZ.sum_repr, ← hsum, add_comm]

  let Sm := smat B P Q
  have hinj : Function.Injective Sm.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : Sum.elim (u ∘ Sum.inl)
        (fun rs : Fin a × Fin b => (Matrix.of fun r s => u (Sum.inr (r, s)) : Matrix (Fin a) (Fin b) E) rs.1 rs.2) = u := by
      funext j; rcases j with i | ⟨r, s⟩ <;> rfl
    have h0 : ∑ i, (u ∘ Sum.inl) i • B i + P * (Matrix.of fun r s => u (Sum.inr (r, s))) * Q = 0 := by
      ext p q
      have := smat_mulVec (RingHom.id E) B P Q (u ∘ Sum.inl) (Matrix.of fun r s => u (Sum.inr (r, s))) p q
      simp only [map_id_eq] at this
      rw [← this, hu']
      exact congrFun hu (p, q)
    obtain ⟨h1, h2⟩ := hind (u ∘ Sum.inl) (Matrix.of fun r s => u (Sum.inr (r, s))) h0
    funext j
    rcases j with i | ⟨r, s⟩
    · exact congrFun h1 i
    · exact congrFun (congrFun h2 r) s
  obtain ⟨Rm, hRm⟩ := exists_left_inv Sm hinj
  have hleft : ∀ u : Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) ⊕ Fin a × Fin b → R, u = Rm.map ι *ᵥ (Sm.map ι *ᵥ u) := by
    intro u
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hRm, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.one_mulVec]
  refine ⟨_, B, fun i => (bZ i).2.2, hspan, ?_, ?_, ?_⟩
  · intro x hx
    let κ : Fin w × Fin v → Matrix (Fin w) (Fin v) E := fun pq' =>
      Matrix.single pq'.1 pq'.2 (1 : E) - A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * (C * C')
    have hκK : ∀ pq', A * κ pq' * C = 0 := fun pq' => by
      have e : A * (A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * (C * C')) * C =
          A * A' * A * Matrix.single pq'.1 pq'.2 (1 : E) * C * (C' * C) := by simp only [Matrix.mul_assoc]
      simp only [κ]
      rw [Matrix.mul_sub, Matrix.sub_mul, e, hA, hC, Matrix.one_mul, Matrix.mul_one, sub_self]
    choose cc yy hcy using fun pq' => hspan (κ pq') (hκK pq')
    let Cm2 : Matrix (Fin (Module.finrank E (Cm ⊓ K : Submodule E (Matrix (Fin w) (Fin v) E))) ⊕ Fin a × Fin b)
        (Fin w × Fin v) E := Matrix.of fun j pq' => Sum.elim (cc pq') (fun rs => yy pq' rs.1 rs.2) j
    let Pm : Matrix (Fin w × Fin v) (Fin w × Fin v) E := Matrix.of fun pq pq' => κ pq' pq.1 pq.2
    have hPm : Sm * Cm2 = Pm := by
      ext pq pq'
      have := smat_mulVec (RingHom.id E) B P Q (cc pq') (yy pq') pq.1 pq.2
      simp only [map_id_eq] at this
      rw [← hcy pq'] at this
      exact this
    have hfx : (A' * A).map ι * x * (C * C').map ι = 0 := by
      calc (A' * A).map ι * x * (C * C').map ι = A'.map ι * (A.map ι * x * C.map ι) * C'.map ι := by
            rw [Matrix.map_mul, Matrix.map_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hx, Matrix.mul_zero, Matrix.zero_mul]
    have hPx : Pm.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2) = fun pq => x pq.1 pq.2 := by
      funext pq
      exact proj_sum ι (A' * A) (C * C') x hfx pq.1 pq.2
    refine ⟨fun i => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inl i),
      Matrix.of fun r s => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inr (r, s)), ?_⟩
    ext p q
    rw [← smat_mulVec]
    have hu' : Sum.elim (fun i => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2)) (Sum.inl i))
        (fun rs : Fin a × Fin b => (Matrix.of fun r s => (Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2))
          (Sum.inr (r, s)) : Matrix (Fin a) (Fin b) R) rs.1 rs.2) =
        Cm2.map ι *ᵥ (fun pq : Fin w × Fin v => x pq.1 pq.2) := by
      funext j; rcases j with i | ⟨r, s⟩ <;> rfl
    rw [hu', Matrix.mulVec_mulVec, ← Matrix.map_mul, hPm, hPx]
  · intro z y h
    have hS : Sm.map ι *ᵥ Sum.elim z (fun rs => y rs.1 rs.2) = 0 := funext fun pq => by
      rw [smat_mulVec, h]; rfl
    have hu := hleft (Sum.elim z (fun rs => y rs.1 rs.2))
    rw [hS, Matrix.mulVec_zero] at hu
    exact ⟨funext fun i => congrFun hu (Sum.inl i), Matrix.ext fun r s => congrFun hu (Sum.inr (r, s))⟩
  · intro z y γ h
    have hS : Sm.map ι *ᵥ Sum.elim z (fun rs => y rs.1 rs.2) = ι ∘ (fun pq : Fin w × Fin v => γ pq.1 pq.2) :=
      funext fun pq => by rw [smat_mulVec, h]; rfl
    have hu := hleft (Sum.elim z (fun rs => y rs.1 rs.2))
    rw [hS] at hu
    have hu2 : ∀ j, Sum.elim z (fun rs => y rs.1 rs.2) j =
        ι ((Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) j) := fun j => by
      rw [RingHom.map_mulVec, ← hu]
    exact ⟨⟨fun i => (Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) (Sum.inl i), funext fun i => hu2 (Sum.inl i)⟩,
      Matrix.of fun r s => (Rm *ᵥ (fun pq : Fin w × Fin v => γ pq.1 pq.2)) (Sum.inr (r, s)),
      Matrix.ext fun r s => hu2 (Sum.inr (r, s))⟩
end Core3
end GlobalTheory.IsoCompl
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Gram
variable (S : HSp D)
end Gram
end GlobalTheory.MixModel
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
set_option maxHeartbeats 400000
theorem ratCompl : ∀ (D : D7) (V W : HSp D) (a b : ℕ) (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E), P.rank = a → Q.rank = b → (∀ y y' : Mx D a b, symplO V W (GlobalTheory.IsoMean.emb V W P Q y) (GlobalTheory.IsoMean.emb V W P Q y') = 0) → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ (k : ℕ) (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E), (∀ (z : Mx D 1 k) (y : Mx D a b), symplO V W (GlobalTheory.IsoMean.cplx V W B z) (GlobalTheory.IsoMean.emb V W P Q y) = 0) ∧ (∀ x : WO V W, (∀ y : Mx D a b, symplO V W x (GlobalTheory.IsoMean.emb V W P Q y) = 0) → ∃ (z : Mx D 1 k) (y : Mx D a b), x = GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y) ∧ (∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y = 0 → z = 0 ∧ y = 0) ∧ (∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y ∈ ratL W V → z ∈ GlobalTheory.MixModel.ratMx D 1 k ∧ y ∈ GlobalTheory.MixModel.ratMx D a b) ∧ (∀ z : Mx D 1 k, (∀ c ∈ GlobalTheory.MixModel.ratMx D 1 k, ψ (symplO V W (GlobalTheory.IsoMean.cplx V W B z) (GlobalTheory.IsoMean.cplx V W B c)) = 1) ↔ z ∈ GlobalTheory.MixModel.ratMx D 1 k) := by
  intro D V W a b P Q hPr hQr hiso ψ hψ
  obtain ⟨P', hP'⟩ := exists_left_inv_of_rank P hPr
  obtain ⟨Q', hQ'⟩ := exists_right_inv_of_rank Q hQr
  have hA : (Pᴴ * W.gram) * (W.gram⁻¹ * P'ᴴ) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (gram_isUnit_det W), ← Matrix.conjTranspose_mul, hP',
      Matrix.conjTranspose_one]
  have hC : (Q'ᴴ * V.gram) * (V.gram⁻¹ * Qᴴ) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (gram_isUnit_det V), ← Matrix.conjTranspose_mul, hQ',
      Matrix.conjTranspose_one]
  have hisoR : ∀ y : Matrix (Fin a) (Fin b) D.host.E, (Pᴴ * W.gram) * (P * y * Q) * (V.gram⁻¹ * Qᴴ) = 0 := by
    intro y
    apply rat_injective
    have h := T_zero_of_orth V W P Q _ (fun y' => hiso (GlobalTheory.MixModel.rat y) y')
    rw [rat_zero, ← h]
    simp only [GlobalTheory.IsoMean.emb, GlobalTheory.MixModel.rat, Matrix.map_mul]
  obtain ⟨k, B, hB, hspan, hdec, huniq, hrat⟩ := core (incA D) P Q (Pᴴ * W.gram) (V.gram⁻¹ * Qᴴ)
    (W.gram⁻¹ * P'ᴴ) (Q'ᴴ * V.gram) P' Q' hA hC hP' hQ' hisoR
  have hce : ∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y =
      ∑ i, z 0 i • (B i).map (incA D) + P.map (incA D) * y * Q.map (incA D) := fun _ _ => rfl
  have hcplx : ∀ z : Mx D 1 k, GlobalTheory.IsoMean.cplx V W B z = ∑ i, z 0 i • (B i).map (incA D) := fun z => rfl
  have horth : ∀ z : Mx D 1 k,
      (Pᴴ * W.gram).map (incA D) * GlobalTheory.IsoMean.cplx V W B z * (V.gram⁻¹ * Qᴴ).map (incA D) = 0 := by
    intro z
    rw [hcplx, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hB i, Matrix.map_zero _ (map_zero _),
      smul_zero]
  have h4 : ∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y ∈ ratL W V →
      z ∈ GlobalTheory.MixModel.ratMx D 1 k ∧ y ∈ GlobalTheory.MixModel.ratMx D a b := by
    rintro z y ⟨γ, hγ⟩
    obtain ⟨⟨c, hc⟩, y₀, hy₀⟩ := hrat (fun i => z 0 i) y γ hγ.symm
    refine ⟨⟨Matrix.of fun _ i => c i, Matrix.ext fun r i => ?_⟩, ⟨y₀, hy₀.symm⟩⟩
    rw [Subsingleton.elim r 0]
    exact (congrFun hc i).symm
  refine ⟨k, B, fun z y => orth_of_T_zero V W P Q _ (horth z) y, ?_, ?_, h4, ?_⟩
  · intro x hx
    obtain ⟨z, y, hxy⟩ := hdec x (T_zero_of_orth V W P Q x hx)
    refine ⟨(Matrix.of fun (_ : Fin 1) (i : Fin k) => z i : Mx D 1 k), y, ?_⟩
    rw [hce]
    simp only [Matrix.of_apply]
    exact hxy
  · intro z y h
    rw [hce] at h
    obtain ⟨h1, h2⟩ := huniq (fun i => z 0 i) y h
    refine ⟨Matrix.ext fun r i => ?_, h2⟩
    rw [Subsingleton.elim r 0]
    exact congrFun h1 i
  · intro z
    constructor
    · intro h
      have hx' : GlobalTheory.IsoMean.cplx V W B z - GlobalTheory.IsoMean.emb V W P Q
          (P'.map (incA D) ⬝ GlobalTheory.IsoMean.cplx V W B z ⬝ Q'.map (incA D) : Mx D a b) ∈ ratL W V := by
        refine (GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ V W _).1 ?_
        rintro _ ⟨γ₀, rfl⟩
        obtain ⟨c, y₁, hcy⟩ := hspan _
          (proj_ker (Pᴴ * W.gram) (V.gram⁻¹ * Qᴴ) (W.gram⁻¹ * P'ᴴ) (Q'ᴴ * V.gram) hA hC γ₀)
        have e := annih_step V W P Q P' Q' B _ (horth z) γ₀ c y₁ hcy
        exact (congrArg ψ e).trans (h _ (rat_mem _))
      have hneg : GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q
          (-(P'.map (incA D) ⬝ GlobalTheory.IsoMean.cplx V W B z ⬝ Q'.map (incA D)) : Mx D a b) =
          GlobalTheory.IsoMean.cplx V W B z - GlobalTheory.IsoMean.emb V W P Q
            (P'.map (incA D) ⬝ GlobalTheory.IsoMean.cplx V W B z ⬝ Q'.map (incA D) : Mx D a b) := by
        rw [sub_eq_add_neg]
        congr 1
        simp only [GlobalTheory.IsoMean.emb, Matrix.mul_neg, Matrix.neg_mul]
      exact (h4 z _ (hneg ▸ hx')).1
    · rintro ⟨z₀, rfl⟩ _ ⟨c₀, rfl⟩
      have hx : ∀ c : Matrix (Fin 1) (Fin k) D.host.E,
          GlobalTheory.IsoMean.cplx V W B ((incA D).toAddMonoidHom.mapMatrix c) ∈ ratL W V :=
        fun c => ⟨∑ i, c 0 i • B i, (GlobalTheory.IsoMean.cplx_rat V W B c).symm⟩
      exact (GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ V W _).2 (hx z₀) _ (hx c₀)
end GlobalTheory.IsoCompl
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V W : HSp D) (a b : ℕ) (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E), P.rank = a → Q.rank = b → (∀ y y' : Mx D a b, symplO V W (GlobalTheory.IsoMean.emb V W P Q y) (GlobalTheory.IsoMean.emb V W P Q y') = 0) → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ (k : ℕ) (B : Fin k → Matrix (Fin W.rank) (Fin V.rank) D.host.E), (∀ (z : Mx D 1 k) (y : Mx D a b), symplO V W (GlobalTheory.IsoMean.cplx V W B z) (GlobalTheory.IsoMean.emb V W P Q y) = 0) ∧ (∀ x : WO V W, (∀ y : Mx D a b, symplO V W x (GlobalTheory.IsoMean.emb V W P Q y) = 0) → ∃ (z : Mx D 1 k) (y : Mx D a b), x = GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y) ∧ (∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y = 0 → z = 0 ∧ y = 0) ∧ (∀ (z : Mx D 1 k) (y : Mx D a b), GlobalTheory.IsoMean.cplx V W B z + GlobalTheory.IsoMean.emb V W P Q y ∈ ratL W V → z ∈ GlobalTheory.MixModel.ratMx D 1 k ∧ y ∈ GlobalTheory.MixModel.ratMx D a b) ∧ (∀ z : Mx D 1 k, (∀ c ∈ GlobalTheory.MixModel.ratMx D 1 k, ψ (symplO V W (GlobalTheory.IsoMean.cplx V W B z) (GlobalTheory.IsoMean.cplx V W B c)) = 1) ↔ z ∈ GlobalTheory.MixModel.ratMx D 1 k) := by
  first | exact @GlobalTheory.IsoCompl.ratCompl | exact GlobalTheory.IsoCompl.ratCompl | (intros; apply GlobalTheory.IsoCompl.ratCompl <;> assumption)
