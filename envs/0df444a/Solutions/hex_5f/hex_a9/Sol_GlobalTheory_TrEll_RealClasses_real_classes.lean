-- Prove2me | solution 1 for GlobalTheory.TrEll.RealClasses.real_classes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:39.504361+00:00
-- url     : https://prove2.me/submissions/d9ed567e-cd71-4972-8a5f-ef1971c70bb3

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryTorusRealPlaceTensorEqComplexPowStatement
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
import Theorems.hex_da.hex_16.Thm_GlobalTheory_AdelicU_exists_archEquiv_eq
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_b3.hex_6b.Thm_GlobalTheory_T_compact_unitaryTorus_real_place_tensor_eq_complex_pow
import Theorems.hex_76.hex_86.Thm_GlobalTheory_TrEll_RealClasses_conjTranspose_permM_mul
import Theorems.hex_9e.hex_70.Thm_GlobalTheory_TrEll_RealClasses_exists_conj_diag
import Theorems.hex_7b.hex_9d.Thm_GlobalTheory_TrEll_RealClasses_exists_isIsom
import Theorems.hex_f1.hex_b2.Thm_GlobalTheory_TrEll_RealClasses_exists_matrix
import Theorems.hex_68.hex_47.Thm_GlobalTheory_TrEll_RealClasses_exists_perm
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_TrEll_RealClasses_exists_reps
import Theorems.hex_21.hex_d8.Thm_GlobalTheory_TrEll_RealClasses_mk_eq_iff_sign
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_TrEll_RealClasses_permM_gram
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_TrEll_RealClasses_plus_real
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
namespace GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [local instance] TypeData.acg TypeData.mod TypeData.fd
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
end Record
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
namespace GlobalTheory.Orb
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
end Record
end GlobalTheory.Orb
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
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.RealClasses
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau), CompactSpace (Tor P (placeOf D ρ).Completion) → ∀ WK : Subgroup (Equiv.Perm (Fin V.rank)), (∀ w, w ∈ WK ↔ w ∈ GlobalTheory.HCChar.compactWeyl (M.ε ρ)) → ∃ (T : Finset (Equiv.Perm (Fin V.rank))) (b : XSet P (placeOf D ρ).Completion V.gram ≃ T), Function.Bijective (fun p : WK × T => ((p.2 : Equiv.Perm (Fin V.rank)))⁻¹ * (p.1 : Equiv.Perm (Fin V.rank))) ∧ ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (γ : GArch D.sp.cm.sig V.gram (placeOf D ρ)), HasCls P (placeOf D ρ).Completion V.gram γ q.1 → ∃ g, frameMat M ρ (g * γ * g⁻¹) = Matrix.diagonal fun i => cxRoots (embOverOf D ρ).1 P ((b q : Equiv.Perm (Fin V.rank))⁻¹ i) := by
  intro D V S M P ρ hT WK hW
  classical
  have hc := GlobalTheory.AdelicU.isCMExt_host D
  obtain ⟨Ψ, h1, h2, hα, h4, -, -⟩ :=
    GlobalTheory.T.compact_unitaryTorus_real_place_tensor_eq_complex_pow D.host.F D.host.E D.sp.cm.sig hc V.rank P (placeOf D ρ) (embOverOf D ρ) hT
  have hfr := M.fr_gram ρ
  have hgram : gramAt D V ρ = V.gram.map (embOverOf D ρ).1 := rfl
  have hFu : IsUnit (M.fr ρ).det := (Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit ρ)
  obtain ⟨sg, hsg⟩ : ∃ sg : XSet P (placeOf D ρ).Completion V.gram → Fin V.rank → Bool,
      ∀ q i, sg q i = decide (0 < (Ψ (Quotient.out q.1).1.1 i).re) := ⟨fun q i => _, fun _ _ => rfl⟩
  have hsign : ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (x : plusUnits P (placeOf D ρ).Completion),
      (QuotientGroup.mk x : Cls P (placeOf D ρ).Completion) = q.1 → sg q = fun i => decide (0 < (Ψ x.1.1 i).re) := by
    intro q x hx
    funext i
    rw [hsg]
    exact decide_eq_decide.2 ((mk_eq_iff_sign h1 _ _).1 ((Quotient.out_eq q.1).trans hx.symm) i)

  have hframe : ∀ (x : plusUnits P (placeOf D ρ).Completion) (N : Matrix (Fin V.rank) (Fin V.rank) ℂ),
      Nᴴ * V.gram.map (embOverOf D ρ).1 * N = Matrix.diagonal (Ψ x.1.1) →
      (M.fr ρ * N)ᴴ * Formalism.REAL.Jm (M.ε ρ) * (M.fr ρ * N) = Matrix.diagonal fun i => ((Ψ x.1.1 i).re : ℂ) := by
    intro x N hN
    have hd : Matrix.diagonal (Ψ x.1.1) = Matrix.diagonal fun i => ((Ψ x.1.1 i).re : ℂ) := by
      congr 1
      funext i
      exact ((plus_real h1 x i).1).symm
    rw [← hd, ← hN, ← hgram, ← hfr, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hA : ∀ q : XSet P (placeOf D ρ).Completion V.gram, ∃ y : Equiv.Perm (Fin V.rank), M.ε ρ ∘ y = sg q := by
    intro q
    obtain ⟨x, φ, hxq, hiso⟩ := q.2
    obtain ⟨N, hN1, -⟩ := exists_matrix hc h1 h2 h4 hiso
    obtain ⟨y, hy⟩ := exists_perm (M.ε ρ) (fun i => (Ψ x.1.1 i).re) (fun i => (plus_real h1 x i).2) _
      (hframe x N hN1)
    exact ⟨y, hy.trans (hsign q x hxq).symm⟩
  have hPu : ∀ y : Equiv.Perm (Fin V.rank), IsUnit (permM y).det := by
    intro y
    have e := congrArg Matrix.det (conjTranspose_permM_mul y)
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact ⟨⟨_, _, (mul_comm _ _).trans e, e⟩, rfl⟩
  have hB : ∀ y : Equiv.Perm (Fin V.rank), ∃ q, sg q = M.ε ρ ∘ y := by
    intro y
    have hu : IsUnit (fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) :=
      Pi.isUnit_iff.2 fun i => by by_cases h : M.ε ρ (y i) <;> simp [h, isUnit_iff_ne_zero]
    have hu' : IsUnit (Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) :=
      (isUnit_map_iff Ψ _).1 (by rw [RingEquiv.apply_symm_apply]; exact hu)
    obtain ⟨xP, hxP⟩ : ∃ xP : plusUnits P (placeOf D ρ).Completion,
        Ψ xP.1.1 = fun i => if M.ε ρ (y i) then (1 : ℂ) else -1 := by
      refine ⟨⟨hu'.unit, ?_⟩, by simp⟩
      ext1
      show sigR (placeOf D ρ).Completion (star' P) (Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) =
        Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1
      apply Ψ.injective
      funext i
      rw [h1, RingEquiv.apply_symm_apply]
      by_cases h : M.ε ρ (y i) <;> simp [h]
    have hi : M.fr ρ * (M.fr ρ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hFu
    have hi' : ((M.fr ρ)⁻¹)ᴴ * (M.fr ρ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
    have e : ((M.fr ρ)⁻¹ * permM y)ᴴ * V.gram.map (embOverOf D ρ).1 * ((M.fr ρ)⁻¹ * permM y) =
        Matrix.diagonal (Ψ xP.1.1) := by
      rw [hxP, ← hgram, ← hfr, Matrix.conjTranspose_mul]
      calc (permM y)ᴴ * ((M.fr ρ)⁻¹)ᴴ * ((M.fr ρ)ᴴ * Formalism.REAL.Jm (M.ε ρ) * M.fr ρ) * ((M.fr ρ)⁻¹ * permM y)
          = (permM y)ᴴ * (((M.fr ρ)⁻¹)ᴴ * (M.fr ρ)ᴴ) * Formalism.REAL.Jm (M.ε ρ) * (M.fr ρ * (M.fr ρ)⁻¹) * permM y := by
            simp only [Matrix.mul_assoc]
        _ = (permM y)ᴴ * Formalism.REAL.Jm (M.ε ρ) * permM y := by rw [hi, hi', Matrix.mul_one, Matrix.mul_one]
        _ = Formalism.REAL.Jm (M.ε ρ ∘ y) := permM_gram _ _
        _ = _ := rfl
    have hNu : IsUnit ((M.fr ρ)⁻¹ * permM y).det := by
      rw [Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ hFu).mul (hPu y)
    obtain ⟨φ0, hφ0⟩ := exists_isIsom hc h1 h2 h4 xP.1.1 _ hNu e
    refine ⟨⟨QuotientGroup.mk xP, xP, φ0, rfl, hφ0⟩, ?_⟩
    rw [hsign _ xP rfl, hxP]
    funext i
    by_cases h : M.ε ρ (y i) <;> simp [h]
  have hinj : Function.Injective sg := by
    intro q q' hq
    apply Subtype.ext
    have e := (mk_eq_iff_sign h1 (Quotient.out q.1) (Quotient.out q'.1)).2 fun i =>
      decide_eq_decide.1 (by rw [← hsg, ← hsg, hq])
    exact (Quotient.out_eq q.1).symm.trans (e.trans (Quotient.out_eq q'.1))
  have hW' : ∀ w, w ∈ WK ↔ M.ε ρ ∘ w = M.ε ρ := fun w => (hW w).trans (by simp [GlobalTheory.HCChar.compactWeyl])
  obtain ⟨T, b, hbij, hb⟩ := exists_reps (M.ε ρ) WK hW' sg hinj hA hB
  refine ⟨T, b, hbij, ?_⟩
  intro q γ hγ
  obtain ⟨x, φ, hiso, hxq, rfl⟩ := hγ
  obtain ⟨N, hN1, hN2⟩ := exists_matrix hc h1 h2 h4 hiso
  have hy : M.ε ρ ∘ (b q : Equiv.Perm (Fin V.rank)) = fun i => decide (0 < (Ψ x.1.1 i).re) :=
    (hb q).trans (hsign q x hxq)
  have hm : frameMat M ρ (gam hiso) * (M.fr ρ * N) =
      (M.fr ρ * N) * Matrix.diagonal (cxRoots (embOverOf D ρ).1 P) := by
    have hfm : frameMat M ρ (gam hiso) =
        M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * (M.fr ρ)⁻¹ := rfl
    rw [hfm, ← hα]
    calc M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * (M.fr ρ)⁻¹ * (M.fr ρ * N)
        = M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * ((M.fr ρ)⁻¹ * M.fr ρ) * N := by
          simp only [Matrix.mul_assoc]
      _ = M.fr ρ * (archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * N) := by
          rw [Matrix.nonsing_inv_mul _ hFu, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hN2, Matrix.mul_assoc]
  obtain ⟨G, hG, hGm⟩ := exists_conj_diag (M.ε ρ) (fun i => (Ψ x.1.1 i).re) (fun i => (plus_real h1 x i).2) _
    (hframe x N hN1) (b q) hy _ _ hm
  obtain ⟨g, hg⟩ := exists_frameMat_eq M ρ hG
  refine ⟨g, ?_⟩
  have hinv : G * frameMat M ρ g⁻¹ = 1 := by
    rw [← hg, ← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, hg, hGm, Matrix.mul_assoc, hinv, Matrix.mul_one]
