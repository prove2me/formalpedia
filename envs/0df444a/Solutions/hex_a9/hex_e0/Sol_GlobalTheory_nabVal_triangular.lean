-- Prove2me | solution 1 for GlobalTheory.nabVal_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:07.275168+00:00
-- url     : https://prove2.me/submissions/ac44fcde-ae86-4de2-87d8-67573d0a7d88

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_bb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantDerivationsCommuteFormalConnection
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_WeightAddLeOfMemSupportDividedContraction
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Theorems.hex_d4.hex_bc.Thm_P2M_GlobalTheory_RowTriangular_eval__triangular_c0d04dcdcea8
import Theorems.hex_49.hex_c2.Thm_GlobalTheory_RowTriangular_dEnd_apply
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_RowTriangular_dEnd_comb
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_RowTriangular_dmon_eq
import Theorems.hex_3b.hex_ac.Thm_GlobalTheory_RowTriangular_dpoly_monomial
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_RowTriangular_prodForm_prod
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_FormalConnection_dof_comm_law
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Wick.dividedContraction_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open RowTriangular ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped TensorProduct
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) [StarRing (𝓞 E)] (S : Type) [CommRing S] [Algebra c.F S] [Algebra ℚ S] (d : ℕ) (B : Germ.FB S d (𝓞 E)) (hg : Germ.PS S 2 d), B.IsCanonGauge S hg → ∀ (k n : ℕ) (f : Fin n → MvPowerSeries (Fin 1 × Fin d) S) (uvec uvec' : Lt1 Dw → Fin d → S) (cf : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → S), (∀ τ i j, i < j → cf τ i j = 0) → (∀ τ i e, uvec' ⟨τ, i⟩ e = ∑ j, cf τ i j * uvec ⟨τ, j⟩ e) → (∀ τ i, IsUnit (cf τ i i)) → ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)) → ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) * ∏ b, B.nabVal S hg H.w0 k (f b) uvec' (MvPolynomial.monomial (colOf m b) 1) = (∏ ℓ : Lt1 Dw, cf ℓ.1 ℓ.2 ℓ.2 ^ a (ℓ.1, ℓ.2)) * ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) * ∏ b, B.nabVal S hg H.w0 k (f b) uvec (MvPolynomial.monomial (colOf m b) 1) := by
  classical
  intro E _ _ _ H Dw l c _ S _ _ _ d B hg _ k n f uvec uvec' cf hcf huv hu a P hP
  unfold HHa at hP
  obtain ⟨-, hI, hD⟩ := hP
  have t4 : B.FK S = B.G.F := by
    funext i
    simp [FB.FK, FGLaw.mapF]
  have hcomm : ∀ u v : Fin d → S, dEnd (B.FK S) u * dEnd (B.FK S) v = dEnd (B.FK S) v * dEnd (B.FK S) u := by
    intro u v
    refine LinearMap.ext fun g => ?_
    simp only [Module.End.mul_apply, dEnd_apply]
    rw [t4]
    exact FormalConnection.dof_comm_law B.G u v g
  let s : Set (Module.End S (PS S 1 d)) := Set.range fun e : Fin d => dEnd (B.FK S) (Pi.single e 1)
  have hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
    exact hcomm _ _
  letI : CommRing (Algebra.adjoin S s) := Algebra.adjoinCommRingOfComm S hs
  have hmem : ∀ v : Fin d → S, dEnd (B.FK S) v ∈ Algebra.adjoin S s := by
    intro v
    rw [dEnd_comb (B.FK S) (fun e => v e) (fun e => Pi.single e 1) v (fun e' => by simp [Pi.single_apply])]
    exact Subalgebra.sum_mem _ fun e _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self e)) _
  obtain ⟨G, hG⟩ : ∃ G : Fin n → PS S 1 d, ∀ (b : Fin n) (u : Lt1 Dw → Fin d → S) (Q : MvPolynomial (Lt1 Dw) S),
      B.nabVal S hg H.w0 k (f b) u Q = MvPowerSeries.constantCoeff (DpolyOf (B.FK S) u Q (G b)) :=
    ⟨_, fun b u Q => rfl⟩
  let lam : Fin n → Algebra.adjoin S s →ₗ[S] S := fun b =>
    { toFun := fun z => MvPowerSeries.constantCoeff ((z : Module.End S (PS S 1 d)) (G b))
      map_add' := fun z z' => by simp
      map_smul' := fun r z => by simp [MvPowerSeries.smul_eq_C_mul] }
  let φ : c.F →+* (⨂[S] _ : Fin n, Algebra.adjoin S s) :=
    (algebraMap S (⨂[S] _ : Fin n, Algebra.adjoin S s)).comp (algebraMap c.F S)
  have hpull : ∀ (r : S) (t : ⨂[S] _ : Fin n, Algebra.adjoin S s),
      prodForm lam (algebraMap S _ r * t) = r * prodForm lam t := by
    intro r t
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hval : ∀ (U : Lt1 Dw → Fin d → S) (X : Lt1 Dw → Algebra.adjoin S s),
      (∀ l, (Algebra.adjoin S s).val (X l) = dEnd (B.FK S) (U l)) →
      ∑ m ∈ P.support, algebraMap c.F S (P.coeff m) *
          ∏ b, B.nabVal S hg H.w0 k (f b) U (MvPolynomial.monomial (colOf m b) 1) =
        prodForm lam (MvPolynomial.eval₂Hom φ (fun ℓ : LtN Dw n =>
          PiTensorProduct.singleAlgHom (R := S) (A := fun _ : Fin n => Algebra.adjoin S s) ℓ.2.2
            (X ⟨ℓ.1, ℓ.2.1⟩)) P) := by
    intro U X hX
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show φ (P.coeff m) = algebraMap S _ (algebraMap c.F S (P.coeff m)) from rfl, hpull]
    congr 1
    have e1 : ∀ b, B.nabVal S hg H.w0 k (f b) U (MvPolynomial.monomial (colOf m b) 1) =
        lam b (∏ l, X l ^ (colOf m b) l) := by
      intro b
      rw [hG, dpoly_monomial, dmon_eq (B.FK S) (Algebra.adjoin S s).val U X hX]
      rfl
    simp only [e1]
    rw [← prodForm_prod]
    congr 1
    simp only [map_prod, map_pow]
    rw [Finset.prod_comm, Fintype.prod_sigma, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun b _ => ?_
    simp [colOf]
  let X : Lt1 Dw → Algebra.adjoin S s := fun l => ⟨dEnd (B.FK S) (uvec l), hmem _⟩
  let X' : Lt1 Dw → Algebra.adjoin S s := fun l => ⟨dEnd (B.FK S) (uvec' l), hmem _⟩
  have hx' : ∀ τ i, X' ⟨τ, i⟩ = ∑ j, cf τ i j • X ⟨τ, j⟩ := by
    intro τ i
    apply Subtype.val_injective
    change dEnd (B.FK S) (uvec' ⟨τ, i⟩) = (Algebra.adjoin S s).val (∑ j, cf τ i j • X ⟨τ, j⟩)
    rw [map_sum]
    simp only [map_smul]
    exact dEnd_comb (B.FK S) (cf τ i) (fun j => uvec ⟨τ, j⟩) _ (huv τ i)
  rw [hval uvec' X' (fun l => rfl), hval uvec X (fun l => rfl)]
  have hY : (fun ℓ : LtN Dw n => PiTensorProduct.singleAlgHom (R := S)
        (A := fun _ : Fin n => Algebra.adjoin S s) ℓ.2.2 (X' ⟨ℓ.1, ℓ.2.1⟩)) =
      fun ℓ => ∑ j, algebraMap S (⨂[S] _ : Fin n, Algebra.adjoin S s) (cf ℓ.1 ℓ.2.1 j) *
        PiTensorProduct.singleAlgHom (R := S) (A := fun _ : Fin n => Algebra.adjoin S s) ℓ.2.2 (X ⟨ℓ.1, j⟩) := by
    funext ℓ
    rw [hx', map_sum]
    simp only [map_smul]
    simp only [Algebra.smul_def]
  have h3 := eval₂_triangular φ hI hD (fun τ i j => algebraMap S (⨂[S] _ : Fin n, Algebra.adjoin S s) (cf τ i j))
    (fun τ i j h => by simp [hcf τ i j h]) (fun τ i => (hu τ i).map _)
    (fun ℓ : LtN Dw n => PiTensorProduct.singleAlgHom (R := S)
        (A := fun _ : Fin n => Algebra.adjoin S s) ℓ.2.2 (X ⟨ℓ.1, ℓ.2.1⟩))
  rw [hY]
  refine (congrArg (prodForm lam) h3).trans ?_
  rw [← hpull]
  congr 2
  simp [map_prod, map_pow]
end GlobalTheory
