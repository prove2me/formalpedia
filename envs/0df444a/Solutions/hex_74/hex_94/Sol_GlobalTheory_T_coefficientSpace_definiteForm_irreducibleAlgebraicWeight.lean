-- Prove2me | solution 1 for GlobalTheory.T.coefficientSpace_definiteForm_irreducibleAlgebraicWeight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:25.242113+00:00
-- url     : https://prove2.me/submissions/761e312d-9fce-4749-bcdf-14cc9468ec25

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceDefiniteFormIrreducibleAlgebraic
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceDefiniteFormIrreducibleAlgebraicStatement
import Theorems.hex_e5.hex_33.Thm_Formalism_L2_Col_mtWtOf_hw_dual
import Theorems.hex_31.hex_61.Thm_Formalism_L2_Col_mtwHw_ne
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_1a.hex_a4.Thm_Formalism_L2_DIV_bc_coe
import Theorems.hex_9e.hex_ed.Thm_Formalism_L2_DIV_embGL_coe
import Theorems.hex_1d.hex_16.Thm_Formalism_L2_DIV_invTrK_coe
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_DIV_pairBK_apply
import Theorems.hex_a2.hex_03.Thm_Formalism_L2_DIV_pairingBExtremal_holds
import Theorems.hex_54.hex_19.Thm_Formalism_L2_DIV_pairingBInvariantK_holds
import Theorems.hex_37.hex_cb.Thm_Formalism_L2_DIV_pairingBNondegenerate_holds
import Theorems.hex_64.hex_27.Thm_Formalism_L2_DIV_pb_invTrK_invTrK
import Theorems.hex_37.hex_10.Thm_GlobalTheory_CoefModel_mapVV_rhoK
import Theorems.hex_56.hex_53.Thm_GlobalTheory_CoefModel_span_mapVV
import Theorems.hex_eb.hex_ff.Thm_GlobalTheory_CoefReal_exists_scalarExt
import Theorems.hex_74.hex_52.Thm_GlobalTheory_CoefSpace_embLL_labLL
import Theorems.hex_55.hex_88.Thm_GlobalTheory_MtIn_isAlgWeight_of_equiv
import Theorems.hex_d6.hex_c7.Thm_GlobalTheory_MtIn_map_inv_mat
import Theorems.hex_35.hex_04.Thm_GlobalTheory_PiIsotypic_isIrreducible_of_linearEquiv
import Theorems.hex_71.hex_8b.Thm_GlobalTheory_StdRat_tauE_cm
import Theorems.hex_34.hex_23.Thm_GlobalTheory_StdRat_tauE_injective
import Theorems.hex_61.hex_32.Thm_PI_UnitaryGroupMassFormula_HwConjInf_density_induction
import Theorems.hex_cd.hex_45.Thm_PI_UnitaryGroupMassFormula_HwConjInf_toGQ_val
import Theorems.hex_69.hex_d7.Thm_highest_weight_fixed_exists
import Theorems.hex_65.hex_60.Thm_highest_weight_fixed_line
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Reps
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Reps
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Reps
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Reps
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Reps
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Reps
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
end Poly
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end MtwRat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Alg
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Cut
end Cut
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Irr
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Irr
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Irr
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Irr
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Stab
variable {n : ℕ} {ι : Type} [Fintype ι]
end Stab
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Stab
variable {n : ℕ} {ι : Type} [Fintype ι]
end Stab
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Stab
variable {n : ℕ} {ι : Type} [Fintype ι]
end Stab
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
omit hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Dens
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
variable (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
  (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
include hinj hcm
end Dens
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Irr
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Irr
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section Cut
end Cut
end Formalism.L2.Col
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MtIn
open Formalism.L2.Col
theorem exists_weight_of_coefMap {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
    {K : Type} [Field K] (φ : K →+* ℂ) (lab : ι → L →+* K) (emb : ι → L →+* ℂ) (hlab : ∀ τ x, φ (lab τ x) = emb τ x)
    (hinj : Function.Injective emb) (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ'))
    (lam : ι → DomWeight n) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (ReciprocityTheory.Aut.GQ L n) W)
    (c0 : VV K lam →ₛₗ[φ] W) (h0 : ∀ γ v, c0 (rhoVr lab lam (mtwRat γ) v) = ρ γ (c0 v))
    (h1 : LinearIndependent ℂ fun i => c0 (bVV K lam i))
    (h2 : Submodule.span ℂ (Set.range fun i => c0 (bVV K lam i)) = ⊤) :
    ∃ (alg : Formalism.AUTREP.IsAlgWeight L n ρ) (irr : ρ.IsIrreducible), ∀ (a : NG.AlgWt L n) (τ : ι) (lam0 : Fin n → ℤ),
      NG.AlgWt.IsDual { W := W, ρ := ρ, alg := alg, irr := irr } a → a.HWAt (emb τ) lam0 → lam0 = (lam τ).w := by
  obtain ⟨T, hT⟩ := GlobalTheory.CoefReal.exists_scalarExt φ lam c0 h1 h2
  have hint : ∀ (γ : ReciprocityTheory.Aut.GQ L n) (x : VV ℂ lam), T (mtRep emb lam γ x) = ρ γ (T x) := by
    intro γ x
    have hfam : (fun τ => Formalism.UG.bc φ (invTrK (embGL lab (mtwRat γ)) τ)) = mtwInvTr (mtwEmb emb (mtwRat γ)) := by
      funext τ
      apply Units.ext
      ext a b
      simp [mtwInvTr, mtwEmb, inside₂, invTrK_coe, bc_coe, embGL_coe, ← map_inv, hlab, map_inv_mat]
    have hL : T.toLinearMap ∘ₗ mtRep emb lam γ = ρ γ ∘ₗ T.toLinearMap := by
      refine LinearMap.ext_on_range (GlobalTheory.CoefModel.span_mapVV φ lam) fun i => ?_
      show T (rhoK lam (mtwInvTr (mtwEmb emb (mtwRat γ))) (GlobalTheory.CoefModel.mapVV φ lam _)) = ρ γ (T _)
      rw [← hfam, ← GlobalTheory.CoefModel.mapVV_rhoK, hT, hT]
      exact h0 γ _
    exact LinearMap.congr_fun hL x
  have hi : TenIrr emb lam := tenIrr_of' highest_weight_fixed_exists highest_weight_fixed_line emb hinj hcm lam
  have alg : Formalism.AUTREP.IsAlgWeight L n ρ := isAlgWeight_of_equiv (mtRep emb lam) ρ T hint (mtRep_alg emb lam)
  have irr : ρ.IsIrreducible :=
    GlobalTheory.PiIsotypic.isIrreducible_of_linearEquiv (mtRep emb lam) ρ T (fun g v => (hint g v).symm) hi
  refine ⟨alg, irr, fun a τ lam0 hd hw => ?_⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B : W →ₗ[ℂ] a.W →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ γ x y, B (ρ γ x) (a.ρ γ y) = B x y := hd
  have hd' : ∃ B : VV ℂ lam →ₗ[ℂ] a.W →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ γ x y, B (mtRep emb lam γ x) (a.ρ γ y) = B x y := by
    refine ⟨B ∘ₗ T.toLinearMap, fun h => hB0 (LinearMap.ext fun w => ?_), fun γ x y => ?_⟩
    · obtain ⟨x, rfl⟩ := T.surjective w
      exact LinearMap.congr_fun h x
    · show B (T (mtRep emb lam γ x)) (a.ρ γ y) = B (T x) y
      rw [hint]
      exact hB γ (T x) y
  exact mtWtOf_hw_dual highest_weight_fixed_exists highest_weight_fixed_line emb hinj hcm lam τ a lam0 hd' hw
end GlobalTheory.MtIn
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MtIn
open Formalism.L2.Col
theorem wt_main : ∀ (D : D7) (V : HSp D) (P : principalLevelFrame.RowPsi V V.rank) (e : ReciprocityTheory.Aut.GQ D.host.E V.rank ≃* Formalism.L2.Theta.GQ V), RatIso P e → ∀ (c : CoefA V) (lam : D.what₂.Tau → DomWeight V.rank) (c0 : VV D.what₂.LL lam →ₛₗ[D.what₂.embLL] c.W), Bridge.CoefMapTie V c.coef c0 (rhoVr (labLL D) lam) → ∃ (alg : Formalism.AUTREP.IsAlgWeight D.host.E V.rank (wtRep c e)) (irr : (wtRep c e).IsIrreducible), ∀ (a : NG.AlgWt D.host.E V.rank) (τ : D.what₂.Tau) (lam0 : Fin V.rank → ℤ), NG.AlgWt.IsDual { W := c.W, ρ := wtRep c e, alg := alg, irr := irr } a → a.HWAt (Formalism.L2.embT D τ) lam0 → lam0 = (lam τ).w := by
  intro D V P e hR c lam c0 ht
  exact exists_weight_of_coefMap D.what₂.embLL (labLL D) (tauE D) GlobalTheory.CoefSpace.embLL_labLL (GlobalTheory.StdRat.tauE_injective D)
    (fun τ τ' h => (GlobalTheory.StdRat.tauE_cm D (tauE D τ')).1 ⟨τ', rfl⟩ ⟨τ, h⟩) lam (wtRep c e) c0
    (fun γ v => ht.1 (e γ) (mtwRat γ) ((hR γ).2 _ (congrArg Units.val (mtwInc_mtwRatFun γ)).symm) v) ht.2.1 ht.2.2
end GlobalTheory.MtIn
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (P : principalLevelFrame.RowPsi V V.rank) (e : ReciprocityTheory.Aut.GQ D.host.E V.rank ≃* Formalism.L2.Theta.GQ V), RatIso P e → ∀ (c : CoefA V) (lam : D.what₂.Tau → DomWeight V.rank) (c0 : VV D.what₂.LL lam →ₛₗ[D.what₂.embLL] c.W), Bridge.CoefMapTie V c.coef c0 (rhoVr (labLL D) lam) → ∃ (alg : Formalism.AUTREP.IsAlgWeight D.host.E V.rank (wtRep c e)) (irr : (wtRep c e).IsIrreducible), ∀ (a : NG.AlgWt D.host.E V.rank) (τ : D.what₂.Tau) (lam0 : Fin V.rank → ℤ), NG.AlgWt.IsDual { W := c.W, ρ := wtRep c e, alg := alg, irr := irr } a → a.HWAt (Formalism.L2.embT D τ) lam0 → lam0 = (lam τ).w := by
  first | exact @GlobalTheory.MtIn.wt_main | exact GlobalTheory.MtIn.wt_main | (intros; apply GlobalTheory.MtIn.wt_main <;> assumption)
