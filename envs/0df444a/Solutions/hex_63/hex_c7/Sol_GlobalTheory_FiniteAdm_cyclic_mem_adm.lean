-- Prove2me | solution 1 for GlobalTheory.FiniteAdm.cyclic_mem_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:38:02.429908+00:00
-- url     : https://prove2.me/submissions/c2f94bd3-02c0-4481-804c-64cd550a8b1c

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_FiniteAdm_admissible_of_surjective
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_FiniteAdm_exists_full
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_6f.hex_fe.Thm_GlobalTheory_AdmLoc_Ea_apply
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
namespace GlobalTheory.FiniteAdm
theorem _root_.solution (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Irreducible Γ.lam) {r : ℕ} (D : TopData n r) (hD : IsTopGal PD emb D Γ)
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (z : ↥(latticeCocycles (twLattice Γ.T₀.L Γ.χ₁⁻¹)))
    (hz : (z : G → Γ.T₀.V) ∈ finiteCocycles PD (twistRep Γ.T₀.ρ (chiLL LL Γ.χ₁⁻¹))) {a : ℕ} (ha : 1 ≤ a)
    [Finite (O ⧸ Ideal.span {Γ.lam ^ a})]
    (hm : tensCoc Γ.T₀.L Γ.χ₁ (O ⧸ Ideal.span {Γ.lam ^ a}) z 1 ∈
      Z1 (twCoef Γ.W₀ Γ.χ₁ (O ⧸ Ideal.span {Γ.lam ^ a})) ⊤) :
    Submodule.Quotient.mk ⟨_, hm⟩ ∈ adm PD emb Γ D.t D.Ut Γ.W₀ (O ⧸ Ideal.span {Γ.lam ^ a}) := by
  have hX : ∀ x : O ⧸ Ideal.span {Γ.lam ^ a}, Γ.lam ^ a • x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  refine ⟨a, hX, ha, _, rfl, ?_⟩
  obtain ⟨T, hT, e, he, hg⟩ := exists_full hext htw Γ hlam D hD hε z hz
  haveI : Module.Finite O ↥Γ.T₀.L.T := Module.Finite.iff_fg.mpr Γ.T₀.L.fg
  haveI : Finite (↥Γ.T₀.L.T ⊗[O] (O ⧸ Ideal.span {Γ.lam ^ a})) := by
    haveI : Finite ((O ⧸ Ideal.span {Γ.lam ^ a}) ⊗[O] ↥Γ.T₀.L.T) :=
      Module.finite_of_finite (O ⧸ Ideal.span {Γ.lam ^ a})
    exact Finite.of_equiv _ (TensorProduct.comm O _ _).toEquiv
  let q : ↥Γ.T₀.L.T →ₗ[O] ↥Γ.T₀.L.T ⊗[O] (O ⧸ Ideal.span {Γ.lam ^ a}) := (TensorProduct.mk O _ _).flip 1
  have hq : Function.Surjective q := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero q⟩
    | add _ _ h1 h2 =>
      obtain ⟨u, rfl⟩ := h1
      obtain ⟨v, rfl⟩ := h2
      exact ⟨u + v, map_add q u v⟩
    | tmul t y =>
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨y • t, ?_⟩
      change (y • t) ⊗ₜ[O] 1 = _
      rw [smul_tmul, Algebra.smul_def, mul_one]
      rfl
  refine admissible_of_surjective hT _ ((q.prodMap (Submodule.mkQ (Ideal.span {Γ.lam ^ a}))) ∘ₗ e)
    ((hq.prodMap (Submodule.mkQ_surjective _)).comp he) (fun g x => ?_) (pow_ne_zero a hlam.ne_zero)
    (fun y => Prod.ext (smul_tensor_eq_zero hX y.1) (hX y.2))
  change (q (e (latRep T.L g x)).1, Ideal.Quotient.mk _ (e (latRep T.L g x)).2) =
    Ea Γ.W₀ Γ.χ₁ hX _ g (q (e x).1, Ideal.Quotient.mk _ (e x).2)
  rw [Ea_apply, hg, map_add, map_smul]
  rfl
end GlobalTheory.FiniteAdm
