-- Prove2me | solution 1 for GlobalTheory.LevNorm.loc_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:44:07.420494+00:00
-- url     : https://prove2.me/submissions/6cd34228-4235-4c0c-b01e-c55dfdde53e7

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPatternStatement
import Definitions.hex_a4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevelStatement
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGeneratorsStatement
import Definitions.hex_9f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrixStatement
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTopStatement
import Definitions.hex_9e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobalStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponentStatement
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOneWithResiduesAtSplitPlacesStatement
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_LevNorm_bc_injective
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_LevNorm_bc_pO
import Theorems.hex_f4.hex_09.Thm_GlobalTheory_LevNorm_bc_r_one
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_LevNorm_map_cT
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_8c.hex_63.Thm_GlobalTheory_LevNorm_PlaceSys_e_injective
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_LevNorm_PlaceSys_exists_bar
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj
import Theorems.hex_a7.hex_57.Thm_GlobalTheory_LevNorm_PlaceSys_exists_res
import Theorems.hex_98.hex_86.Thm_GlobalTheory_LevNorm_PlaceSys_gl_int
import Theorems.hex_a0.hex_41.Thm_GlobalTheory_LevNorm_PlaceSys_gl_single
import Theorems.hex_bb.hex_64.Thm_GlobalTheory_LevNorm_PlaceSys_pO_surj
import Theorems.hex_fd.hex_56.Thm_GlobalTheory_T_adjoin_unitaryGroup_hermitian_local_eq_top
import Theorems.hex_16.hex_6d.Thm_GlobalTheory_T_isScalarMulIntegral_of_conj_integral_generators
import Theorems.hex_93.hex_3a.Thm_P2M_GlobalTheory_LevNorm_PlaceSys_ext__63138a82fe48


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] (r : ∀ Q, S →+* k Q)
  (σ : A →+* A) {n : ℕ} (ρ κ : ℕ) (G : GL (Fin n) S) (T : Finset P) (ψ : ∀ Q, AddChar (k Q) ℂ) (a : ∀ Q, Fin n → Fin n → k Q)
variable {r σ ρ κ G T ψ a} (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) (hn : 3 ≤ n)
    (hG : cT σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    {Q : P} (h : σ (Z.e Q) = Z.e Q) (hQ : Q ∉ T) (δ : S) (hδ : r Q (δ - ⟨σ δ, hS _ δ.2⟩) ≠ 0)
    {m : GL (Fin n) A} (hm : Keeps r σ ρ κ G T ψ a m) : IsScal (Z.O Q) (bc (Z.p Q) m) := by
  obtain ⟨s, hs, hsO⟩ := Z.exists_conj hS h
  obtain ⟨f, hf0, hf⟩ := Z.exists_res Q
  let t : Z.O Q →+* Z.O Q := (s.comp (Z.O Q).subtype).codRestrict (Z.O Q) fun x => hsO _ x.2
  have ht : ∀ x : S, t (Z.pO Q x) = Z.pO Q ⟨σ x, hS _ x.2⟩ := fun x => Subtype.ext (hs _)
  have htt : ∀ x, t (t x) = x := fun x => by
    obtain ⟨x, rfl⟩ := Z.pO_surj Q x
    rw [ht, ht]
    exact congrArg _ (Subtype.ext (hσ _))
  haveI : IsLocalHom f := IsLocalHom.of_surjective f hf0
  have hδ' : IsUnit (Z.pO Q δ - t (Z.pO Q δ)) := by
    rw [ht, ← map_sub, ← isUnit_map_iff f, hf]
    exact hδ.isUnit
  have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) (Z.O Q) => M.map (Z.O Q).subtype :=
    Matrix.map_injective (Z.O Q).subtype_injective
  have hgen := GlobalTheory.T.adjoin_unitaryGroup_hermitian_local_eq_top (Z.O Q) t htt ⟨_, hδ'⟩ n hn ((bc (Z.pO Q) G : GL (Fin n) (Z.O Q)) : Matrix (Fin n) (Fin n) (Z.O Q))
    (inj ((map_cT Z hs _).symm.trans (congrArg (Z.p Q).mapMatrix hG))) (Units.isUnit _)
  refine GlobalTheory.T.isScalarMulIntegral_of_conj_integral_generators _ _ n _ _ hgen fun y hy => ?_
  obtain ⟨x, hx1, hx2⟩ := Z.gl_single Q (bc (Z.O Q).subtype y)
  obtain ⟨u, rfl⟩ := Z.gl_int (x := x) fun Q' => by
    by_cases e : Q' = Q
    · subst e; exact ⟨y, hx1.symm⟩
    · exact ⟨1, by rw [hx2 _ e, map_one]⟩
  have hu1 : bc (Z.pO Q) u = y := bc_injective (Z.O Q).subtype_injective hx1
  have hu2 : ∀ Q', Q' ≠ Q → bc (Z.pO Q') u = 1 := fun Q' e =>
    bc_injective (Z.O Q').subtype_injective (by rw [bc_pO, hx2 _ e, map_one])
  have hU : bc S.subtype u ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
    refine Matrix.ext fun i j => Z.ext' fun Q' => ?_
    refine congrFun (congrFun (show (Z.p Q').mapMatrix _ = (Z.p Q').mapMatrix _ from ?_) i) j
    rw [map_mul, map_mul]
    by_cases e : Q' = Q
    · subst e
      rw [map_cT Z hs]
      have h3 : (Z.p Q').mapMatrix ((bc S.subtype u : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) =
        (Z.O Q').subtype.mapMatrix (y : Matrix (Fin n) (Fin n) (Z.O Q')) := congrArg Units.val hx1
      have h4 := congrArg (Z.O Q').subtype.mapMatrix (show cT t _ * _ * _ = _ from hy)
      rw [map_mul, map_mul] at h4
      rw [h3]
      exact h4
    · obtain ⟨Q₁, h1⟩ := Z.exists_bar hσ Q'
      have h1' : σ (Z.e Q₁) = Z.e Q' := by rw [← h1, hσ]
      obtain ⟨s', hs', -⟩ := Z.exists_conj hS h1'
      have e1 : Q₁ ≠ Q := fun e' => e (Z.e_injective (by rw [← h1', e', h]))
      have h3 : ∀ Q'', Q'' ≠ Q → (Z.p Q'').mapMatrix ((bc S.subtype u : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = 1 :=
        fun Q'' e' => congrArg Units.val (hx2 Q'' e')
      rw [map_cT Z hs', h3 _ e, h3 _ e1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, one_mul, mul_one]
  obtain ⟨x', e, -, -⟩ := hm u ⟨hU, fun Q' hT => by
    rw [bc_r_one Z (hu2 _ fun e => hQ (e ▸ hT))]; exact one_mem _⟩
  exact ⟨bc (Z.pO Q) x', by rw [bc_pO, ← hu1, bc_pO, e, map_mul, map_mul, map_inv]⟩
end GlobalTheory.LevNorm
