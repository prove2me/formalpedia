-- Prove2me | solution 1 for ModelDimension.Near.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:22:45.483655+00:00
-- url     : https://prove2.me/submissions/f4183157-f5cd-4ece-ae2f-2cecea16de28

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_4c.hex_d6.Thm_ModelDimension_Near_comb_comb
import Theorems.hex_0b.hex_f3.Thm_GlobalTheory_Reg_VecEig_comb_comp
import Theorems.hex_7c.hex_e8.Thm_GlobalTheory_Reg_VecEig_comb_injective
import Theorems.hex_80.hex_f1.Thm_GlobalTheory_Reg_VecEig_epsScale_comb
import Theorems.hex_15.hex_12.Thm_GlobalTheory_Reg_VecEig_isLieComb_iff_comb
import Theorems.hex_ef.hex_38.Thm_GlobalTheory_Reg_VecEig_isTangent_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
open GlobalTheory.Reg.VecEig GlobalTheory.GrpTangent
variable {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A]
namespace ModelDimension.Near
theorem _root_.solution [IsDomain R] {n r : ℕ} {v : Fin n → (epsR R ⟶ A)} (hv : IsLieBasis v) {I : Type}
    (g : I → (A ⟶ A)) (hg : ∀ i, IsMonHom (g i)) (z : I → R) (ub : Fin r → (epsR R ⟶ A)) (ht : ∀ i, IsTangent (ub i))
    (he : ∀ i k, (ub i ≫ g k).left = spMap (epsScaleR (z k)) ≫ (ub i).left)
    (hb : ∀ w : epsR R ⟶ A, IsTangent w → (∀ k, (w ≫ g k).left = spMap (epsScaleR (z k)) ≫ w.left) →
      ∃! a : Fin r → R, IsLieComb a ub w) :
    ∃ u : Matrix (Fin n) (Fin r) R, (∀ i, IsLieComb (fun j => u j i) v (ub i)) ∧
      ∀ (p : R) (a : Fin r → R) (cv : Fin n → R), p ≠ 0 → u.mulVec a = p • cv → ∃ a', a = p • a' := by
  choose cu hcu using fun i => (hv.2 _ (ht i)).exists
  let u : Matrix (Fin n) (Fin r) R := Matrix.of fun j i => cu i j
  have hub : ub = fun i => comb v fun j => u j i := funext fun i => (isLieComb_iff_comb _ _ _).1 (hcu i)
  refine ⟨u, hcu, fun p a cv hp hcv => ?_⟩
  choose ρ hρ using fun k j => (hv.2 _ (haveI := hg k; isTangent_comp (hv.1 j) (g k))).exists
  have eig : ∀ k (x : Fin n → R), ((comb v x ≫ g k).left = spMap (epsScaleR (z k)) ≫ (comb v x).left) ↔
      (Matrix.of fun i j => ρ k j i).mulVec x = z k • x := by
    intro k x
    haveI := hg k
    rw [← (comb_injective hv).eq_iff, ← epsScale_comb,
      ← comb_comp hv.1 (g k) (Matrix.of fun i j => ρ k j i) (fun j => (isLieComb_iff_comb _ _ _).1 (hρ k j)) x]
    exact ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg CommaMorphism.left h⟩
  have eigu : ∀ k (b : Fin r → R), (Matrix.of fun i j => ρ k j i).mulVec (u.mulVec b) = z k • u.mulVec b := by
    intro k b
    have e : u.mulVec b = ∑ i, b i • fun j => u j i := by
      funext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, _root_.mul_comm]
    rw [e, Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := he i k
    rw [congrFun hub i] at h1
    rw [Matrix.mulVec_smul, (eig k _).1 h1, smul_comm]
  have key : ∀ x : Fin n → R, (∀ k, (Matrix.of fun i j => ρ k j i).mulVec x = z k • x) →
      ∃! b : Fin r → R, u.mulVec b = x := by
    intro x hx
    have h1 := hb (comb v x) (isTangent_comb hv.1 x) fun k => (eig k x).2 (hx k)
    refine (existsUnique_congr fun b => ?_).1 h1
    rw [isLieComb_iff_comb, hub, comb_comb hv.1, (comb_injective hv).eq_iff, eq_comm]
  obtain ⟨a', ha', -⟩ := key cv fun k => by
    have h1 := eigu k a
    rw [hcv, Matrix.mulVec_smul, smul_comm] at h1
    exact smul_right_injective _ hp h1
  refine ⟨a', (key _ fun k => eigu k a).unique rfl ?_⟩
  rw [Matrix.mulVec_smul, ha', hcv]
end ModelDimension.Near
