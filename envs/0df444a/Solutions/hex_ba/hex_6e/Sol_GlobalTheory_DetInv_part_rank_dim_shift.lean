-- Prove2me | solution 1 for GlobalTheory.DetInv.part_rank_dim_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:07.453786+00:00
-- url     : https://prove2.me/submissions/1a7128ba-5b7d-4dbd-a84a-2f190e2f78ec

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_18.hex_e7.Thm_GlobalTheory_DetInv_PartShift_mulVec_mem_eigenspace
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_DetInv_PartShift_mulVec_mulVec_eq_self_of_eigenvector
import Theorems.hex_ce.hex_53.Thm_GlobalTheory_DetInv_PartShift_I_eigen
import Theorems.hex_d5.hex_44.Thm_GlobalTheory_DetInv_PartShift_eig_P
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_DetInv_PartShift_eig_IP
import Theorems.hex_98.hex_bf.Thm_GlobalTheory_DetInv_PartShift_eig_I
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_DetInv_PartShift_eig_PI
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_DetInv_PartShift_pi_e
import Theorems.hex_32.hex_6b.Thm_GlobalTheory_DetInv_PartShift_toLin_incl
import Theorems.hex_e1.hex_35.Thm_GlobalTheory_DetInv_PartShift_eigPart_P
import Theorems.hex_61.hex_f4.Thm_GlobalTheory_DetInv_PartShift_eigPart_I
import Theorems.hex_f9.hex_d1.Thm_GlobalTheory_DetInv_PartShift_basis_transport
import Theorems.hex_2b.hex_d6.Thm_GlobalTheory_DetInv_PartShift_finrank_eq_of_inverse
import Theorems.hex_f9.hex_f3.Thm_GlobalTheory_DetInv_PartShift_mem_Tsub_iff
import Theorems.hex_ca.hex_30.Thm_GlobalTheory_DetInv_PartShift_map_ofPadic_theta
import Theorems.hex_eb.hex_e3.Thm_GlobalTheory_DetInv_datum_scalar_intertwine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
open PartShift
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Γ : Type) [CommRing Γ] [Algebra ℤ_[p] Γ] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (π : Γ →ₐ[ℤ_[p]] Λ) (e : Γ), IsIdempotentElem e → Function.Surjective π → RingHom.ker π = Ideal.span {1 - e} → ∀ (h h' : ℕ) (D : Datum ε h Γ) (D' : Datum ε h' Λ) (iT : Matrix (Fin h) (Fin h') ℤ_[p]) (pT : Matrix (Fin h') (Fin h) ℤ_[p]) (iM : Matrix (Fin h) (Fin h') (Ainf p O)) (pM : Matrix (Fin h') (Fin h) (Ainf p O)), (pT * iT = 1 ∧ iT * pT = D.ρT e ∧ pM * iM = 1 ∧ iM * pM = D.ρM e ∧ D'.F = pM * D.F * iT.map (ofPadic p O) ∧ D'.G = pT.map (ofPadic p O) * D.G * iM ∧ (∀ x, D'.ρT (π x) = pT * D.ρT x * iT) ∧ ∀ x, D'.ρM (π x) = pM * D.ρM x * iM) → (⨆ σ : Γ →+* O, eig C (actT D) σ) = ⊤ → (⨆ σ : Γ →+* O, eig C (actH D) σ) = ⊤ → ∀ τ : Λ →+* O, D'.lieRank τ = D.lieRank (τ.comp (π : Γ →+* Λ)) ∧ Module.finrank C (eig C (actT D') τ) = Module.finrank C (eig C (actT D) (τ.comp (π : Γ →+* Λ))) ∧ ∀ r, IsShift C v D' τ r → IsShift C v D (τ.comp (π : Γ →+* Λ)) r := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Γ _ _ Λ _ _ π e he2 hπ hker h h' D D' iT pT iM pM
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ _ _ τ
  have hinj : Function.Injective (algebraMap O C) := hv.hom_inj
  obtain ⟨-, -, hG, -, -⟩ := datum_scalar_intertwine p C v O hv ε hε Γ h D
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : Γ →+* Λ, π₀ = (π : Γ →+* Λ) := ⟨_, rfl⟩
  have hππ : ∀ x, π x = π₀ x := fun x => by rw [hπ₀]; rfl
  have hπ' : Function.Surjective π₀ := by rw [hπ₀]; exact hπ
  have hker' : RingHom.ker π₀ = Ideal.span {1 - e} := by rw [hπ₀]; exact hker
  rw [← hπ₀]
  have he : π₀ e = 1 := pi_e hker'
  obtain ⟨P, hP⟩ : ∃ P, P = pT.map (padicToO p O) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = iT.map (padicToO p O) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = pM.map (WittVector.fontaineTheta O p) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = iM.map (WittVector.fontaineTheta O p) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = D.F.map (WittVector.fontaineTheta O p) := ⟨_, rfl⟩
  obtain ⟨G, hG0⟩ : ∃ G, G = D.G.map (WittVector.fontaineTheta O p) := ⟨_, rfl⟩
  have hPI : P * I = 1 := by
    rw [hP, hI, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hIP : I * P = actT D e := by rw [hP, hI, ← Matrix.map_mul, h2]; rfl
  have hQJ : Q * J = 1 := by
    rw [hQ, hJ, ← Matrix.map_mul, h3, Matrix.map_one _ (map_zero _) (map_one _)]
  have hJQ : J * Q = actH D e := by rw [hQ, hJ, ← Matrix.map_mul, h4]; rfl
  have hcT : ∀ x, actT D x * actT D e = actT D e * actT D x := fun x => by
    simp only [actT, ← Matrix.map_mul, ← map_mul, mul_comm x e]
  have hcH : ∀ x, actH D x * actH D e = actH D e * actH D x := fun x => by
    simp only [actH, ← Matrix.map_mul, ← map_mul, mul_comm x e]
  have haT : ∀ x, actT D' (π₀ x) = P * actT D x * I := fun x => by
    rw [← hππ, actT, h7, Matrix.map_mul, Matrix.map_mul, hP, hI]; rfl
  have haH : ∀ x, actH D' (π₀ x) = Q * actH D x * J := fun x => by
    rw [← hππ, actH, h8, Matrix.map_mul, Matrix.map_mul, hQ, hJ]; rfl
  have hF' : D'.F.map (WittVector.fontaineTheta O p) = Q * F * I := by
    rw [h5, Matrix.map_mul, Matrix.map_mul, map_ofPadic_theta, hQ, hF, hI]
  have hG' : D'.G.map (WittVector.fontaineTheta O p) = P * G * J := by
    rw [h6, Matrix.map_mul, Matrix.map_mul, map_ofPadic_theta, hP, hG0, hJ]
  have hFe : F * (I * P) = J * Q * F := by
    rw [hIP, hJQ, hF, actT, actH, ← map_ofPadic_theta, ← Matrix.map_mul, D.F_act, Matrix.map_mul]
  have hGe : G * (J * Q) = I * P * G := by
    rw [hIP, hJQ, hG0, actT, actH, ← map_ofPadic_theta, ← Matrix.map_mul, hG, Matrix.map_mul]
  have g1 : P * G * J * Q = P * G := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hGe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPI,
      Matrix.one_mul]
  have g2 : I * (P * G * J) = G * J := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hGe, Matrix.mul_assoc, Matrix.mul_assoc, hQJ,
      Matrix.mul_one]
  have f1 : Q * F * I * P = Q * F := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hFe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQJ,
      Matrix.one_mul]
  have f2 : J * (Q * F * I) = F * I := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hFe, Matrix.mul_assoc, Matrix.mul_assoc, hPI,
      Matrix.mul_one]
  have hbb : ∀ t, D.bb t = G *ᵥ t := fun t => by rw [hG0]; rfl
  have hbb' : ∀ t, D'.bb t = (P * G * J) *ᵥ t := fun t => by rw [← hG']; rfl
  have hal : ∀ w, alC C D w = F.map (algebraMap O C) *ᵥ w := fun t => by rw [hF]; rfl
  have hal' : ∀ w, alC C D' w = (Q * F * I).map (algebraMap O C) *ᵥ w := fun t => by
    rw [← hF']; rfl

  have lie1 : ∀ u ∈ D.Lie ⊓ D.Tsub (τ.comp π₀),
      P *ᵥ u ∈ D'.Lie ⊓ D'.Tsub τ ∧ I *ᵥ (P *ᵥ u) = u := by
    rintro u ⟨⟨y, hy⟩, hu⟩
    have hu' := (mem_Tsub_iff D _ u).1 hu
    refine ⟨⟨⟨Q *ᵥ y, ?_⟩, (mem_Tsub_iff D' _ _).2 fun a => ?_⟩, ?_⟩
    · rw [← hy, hbb, hbb', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g1]
    · simpa using mulVec_mem_eigenspace hIP haT hπ' he τ u hu' a
    · simpa using mulVec_mulVec_eq_self_of_eigenvector hIP he τ u hu'
  have lie2 : ∀ u ∈ D'.Lie ⊓ D'.Tsub τ,
      I *ᵥ u ∈ D.Lie ⊓ D.Tsub (τ.comp π₀) ∧ P *ᵥ (I *ᵥ u) = u := by
    rintro u ⟨⟨y, hy⟩, hu⟩
    have hu' := (mem_Tsub_iff D' _ u).1 hu
    refine ⟨⟨⟨J *ᵥ y, ?_⟩, (mem_Tsub_iff D _ _).2 fun a => ?_⟩, ?_⟩
    · rw [← hy, hbb, hbb', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, g2]
    · simpa using I_eigen hPI hIP hcT haT τ u hu' a
    · rw [Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec]
  refine ⟨finrank_eq_of_inverse (Matrix.toLin' P) (Matrix.toLin' I) lie1 lie2,
    finrank_eq_of_inverse (Matrix.toLin' (P.map (algebraMap O C)))
      (Matrix.toLin' (I.map (algebraMap O C)))
      (fun x hx => ⟨eig_P C hIP haT hπ' he τ hx, eig_IP C hIP he τ hx⟩)
      (fun y hy => ⟨eig_I C hPI hIP hcT haT τ hy, eig_PI C hPI y⟩), ?_⟩
  intro r hr a b x g m k hx hg hm hk
  have tP : ∀ y ∈ eigPart C (actT D) (τ.comp π₀) ⊤,
      Matrix.toLin' (P.map (algebraMap O C)) y ∈ eigPart C (actT D') τ ⊤ := fun y hy =>
    eigPart_P C hPI hIP haT hπ' hker' hinj he2 τ (fun _ _ => Submodule.mem_top) hy
  have tI : ∀ y ∈ eigPart C (actT D') τ ⊤,
      Matrix.toLin' (I.map (algebraMap O C)) y ∈ eigPart C (actT D) (τ.comp π₀) ⊤ := fun y hy =>
    eigPart_I C hPI hIP hcT haT hπ' τ (fun _ _ => Submodule.mem_top) hy
  have a1 : ∀ w, alC C D' (Matrix.toLin' (P.map (algebraMap O C)) w) =
      Matrix.toLin' (Q.map (algebraMap O C)) (alC C D w) := fun w => by
    rw [hal, hal', Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, f1]
  have a2 : ∀ w, alC C D (Matrix.toLin' (I.map (algebraMap O C)) w) =
      Matrix.toLin' (J.map (algebraMap O C)) (alC C D' w) := fun w => by
    rw [hal, hal', Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, f2]
  refine hr a b (fun i => Matrix.toLin' (P.map (algebraMap O C)) (x i)) g
    (fun i => Matrix.toLin' (Q.map (algebraMap O C)) (m i)) k ?_ ?_ ?_ ?_
  · refine basis_transport C _ (Matrix.toLin' (I.map (algebraMap O C))) ?_ ?_ hx
    · rintro _ ⟨u, hu, rfl⟩
      rw [toLin_incl, toLin_incl, (lie1 u hu).2]
      exact ⟨⟨_, (lie1 u hu).1, rfl⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, ⟨_, (lie2 u hu).1, rfl⟩, by rw [toLin_incl, (lie2 u hu).2]⟩
  · have := basis_transport C (Matrix.toLin' (P.map (algebraMap O C)))
      (Matrix.toLin' (I.map (algebraMap O C))) (S' := wQuot C D' τ) ?_ ?_ hg
    · simpa only [map_sum, map_smul] using this
    · rintro y ⟨hy, hy0⟩
      refine ⟨⟨tP y hy, ?_⟩, eig_IP C hIP he τ hy.1⟩
      have hy1 : alC C D y = 0 := hy0
      show alC C D' _ = 0
      rw [a1, hy1, map_zero]
    · rintro y ⟨hy, hy0⟩
      refine ⟨_, ⟨tI y hy, ?_⟩, eig_PI C hPI y⟩
      have hy1 : alC C D' y = 0 := hy0
      show alC C D _ = 0
      rw [a2, hy1, map_zero]
  · refine basis_transport C _ (Matrix.toLin' (J.map (algebraMap O C))) ?_ ?_ hm
    · intro y hy
      refine ⟨eigPart_P C hQJ hJQ haH hπ' hker' hinj he2 τ (fun t ht => ?_) hy,
        eig_IP C hJQ he τ hy.1⟩
      have ht1 : D.bb t = 0 := ht
      show D'.bb _ = 0
      rw [hbb] at ht1
      rw [hbb', Matrix.mulVec_mulVec, g1, ← Matrix.mulVec_mulVec, ht1, Matrix.mulVec_zero]
    · intro y hy
      refine ⟨_, eigPart_I C hQJ hJQ hcH haH hπ' τ (fun t ht => ?_) hy, eig_PI C hQJ y⟩
      have ht1 : D'.bb t = 0 := ht
      show D.bb _ = 0
      rw [hbb'] at ht1
      rw [hbb, Matrix.mulVec_mulVec, ← g2, ← Matrix.mulVec_mulVec, ht1, Matrix.mulVec_zero]
  · have := basis_transport C (Matrix.toLin' (Q.map (algebraMap O C)))
      (Matrix.toLin' (J.map (algebraMap O C))) (S' := alQuot C D' τ) ?_ ?_ hk
    · simpa only [map_sum, map_smul] using this
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨_, tP w hw, a1 w⟩, ?_⟩
      show Matrix.toLin' _ (Matrix.toLin' _ (alC C D w)) = alC C D w
      rw [← a1, ← a2, eig_IP C hIP he τ hw.1]
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨_, ⟨_, tI w hw, rfl⟩, ?_⟩
      show Matrix.toLin' _ (alC C D _) = alC C D' w
      rw [← a1, eig_PI C hPI]
end GlobalTheory.DetInv
