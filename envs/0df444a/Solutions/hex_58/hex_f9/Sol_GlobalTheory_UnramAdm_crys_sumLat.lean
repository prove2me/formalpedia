-- Prove2me | solution 1 for GlobalTheory.UnramAdm.crys_sumLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:36.842007+00:00
-- url     : https://prove2.me/submissions/a7ecd866-4c97-4c95-89d8-e9603473a9f5

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_b9.hex_5f.Thm_GlobalTheory_UnramAdm_block_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
theorem solution
    (hsum : ∀ (T T' T'' : LocLat G Qp LL O) (U U' : ZMod n → Multiset ℤ) (e : T''.V ≃ₗ[LL] (T.V × T'.V)),
      (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith PD emb T.ρ U →
      CrysWith PD emb T'.ρ U' → CrysWith PD emb T''.ρ (fun i => U i + U' i))
    (hinj : Function.Injective (algebraMap O LL)) (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ)
    (hT : CrysWith PD emb T.ρ U) (w : ZMod n → ℤ) (θ : ℕ → G →* Oˣ)
    (hθ : ∀ c : ℕ, IsCrysChar PD emb (θ c) (fun i => w i + c)) (t : ℕ) :
    CrysWith PD emb (sumLat hinj T θ (fun c => (hθ c).1) (t + 1)).ρ (fun i => U i + block (w i) (t + 1)) := by
  induction t with
  | zero =>
    have h := hsum T (charLat Qp hinj (θ 0) (hθ 0).1) (sumLat hinj T θ (fun c => (hθ c).1) 1) U _
      ((LinearEquiv.refl LL T.V).prodCongr (LinearEquiv.funUnique (Fin 1) LL LL)) (fun _ _ => rfl) hT (hθ 0).2
    convert h using 3 with i
    rw [block_succ]
    simp [block]
  | succ t ih =>
    let e : (T.V × (Fin (t + 1 + 1) → LL)) ≃ₗ[LL] ((T.V × (Fin (t + 1) → LL)) × LL) :=
      { toFun := fun x => ((x.1, fun c => x.2 c.castSucc), x.2 (Fin.last _))
        invFun := fun x => (x.1.1, Fin.snoc (α := fun _ => LL) x.1.2 x.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => Prod.ext rfl (Fin.snoc_init_self x.2)
        right_inv := fun x => by simp }
    have h := hsum (sumLat hinj T θ (fun c => (hθ c).1) (t + 1)) (charLat Qp hinj (θ (t + 1)) (hθ (t + 1)).1)
      (sumLat hinj T θ (fun c => (hθ c).1) (t + 1 + 1)) _ _ e (fun _ _ => rfl) ih (hθ (t + 1)).2
    convert h using 2 with i
    rw [block_succ (w i) (t + 1), add_assoc]
