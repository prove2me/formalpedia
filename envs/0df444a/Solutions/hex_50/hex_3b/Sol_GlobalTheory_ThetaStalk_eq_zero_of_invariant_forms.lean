-- Prove2me | solution 1 for GlobalTheory.ThetaStalk.eq_zero_of_invariant_forms
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:58:05.993417+00:00
-- url     : https://prove2.me/submissions/c71dc0cb-292e-49ba-b106-652353764d58

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_1c.hex_e7.Thm_GlobalTheory_SplitAnnihilator_continuous_singleV
import Theorems.hex_6d.hex_84.Thm_GlobalTheory_SplitAnnihilator_trace_split
import Theorems.hex_7d.hex_e0.Thm_GlobalTheory_StdCharLocal_psiV_ne_one
import Theorems.hex_76.hex_ec.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_alt
import Theorems.hex_98.hex_d8.Thm_GlobalTheory_ThetaStalk_exists_char_form
import Theorems.hex_84.hex_1c.Thm_GlobalTheory_ThetaStalk_exists_eq_dilate
import Theorems.hex_df.hex_28.Thm_GlobalTheory_ThetaStalk_exists_hO_eq
import Theorems.hex_c5.hex_86.Thm_GlobalTheory_ThetaStalk_exists_nsmul_mem_open
import Theorems.hex_1b.hex_1a.Thm_GlobalTheory_ThetaStalk_hO_smul_smul
import Theorems.hex_d9.hex_8e.Thm_GlobalTheory_ThetaStalk_heisO_comm
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
noncomputable section
open GlobalTheory GlobalTheory.ThetaStalk
set_option maxHeartbeats 1000000
open GlobalTheory.IdemModTwo
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (e : AE D), IsSplitIdem D e → ∀ g, IsThetaFunO ψ S T g → (∀ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ, (∀ u, IsHalf (cA D e) u → ∀ f, IsThetaFunO ψ S T f → ℓ (heisO ψ S T u f) = ℓ f) → ∀ t, IsHalf e t → ℓ (heisO ψ S T t g) = 0) → g = 0 := by
  intro D ψ hψ S T e hε g hg H
  classical
  by_contra hg0
  obtain ⟨v, he⟩ := (isSplitIdem_iff e).1 hε
  have he' := he.conj
  have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  have : ProperSpace (Fv D.host.F v) := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion D.host.F v
  let sg : Fv D.host.F v →+ Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F := AddMonoidHom.ofMapSub (singleV D.host.F v) (singleV_sub D v)
  let ι : Fv D.host.F v →+ AF D.host.F := AddMonoidHom.mk' (fun y => pairA D.host.F 0 (sg y)) fun a b => by
    rw [map_add]; exact Prod.ext (add_zero _).symm rfl
  have hι : Continuous ι := Continuous.prodMk continuous_const (GlobalTheory.SplitAnnihilator.continuous_singleV D.host.F v)
  let G := Fin T.rank × Fin S.rank → Fv D.host.F v
  let J : G →+ WO S T := AddMonoidHom.mk' (fun y => Matrix.of fun i k => fj D (sg (y (i, k))) * cA D e) fun a b => by
    ext i k
    simp only [G, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, map_add, add_mul]
  have hJ : Continuous J := continuous_matrix fun i k =>
    ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (AF D.host.F) (AE D))).comp
      (hι.comp (continuous_apply (i, k)))).mul continuous_const
  have hJe : ∀ y, cA D e • J y = J y := fun y => Matrix.ext fun i k => by
    show cA D e * (_ * cA D e) = _ * cA D e
    rw [mul_left_comm, he'.1]
  have hJinf : ∀ y, (J y).map (infPart D) = 0 := fun y => Matrix.ext fun i k => by
    show infPart D (_ * _) = 0
    have : infPart D (fj D (sg (y (i, k)))) = 0 := TensorProduct.zero_tmul _ _
    rw [map_mul, this, zero_mul]
  have hJs : ∀ u : WO S T, IsHalf (cA D e) u → ∃ y, J y = u := fun u hu => by
    choose y hy using fun p : Fin T.rank × Fin S.rank => he'.exists_scalar (u p.1 p.2)
    exact ⟨y, Matrix.ext fun i k => (hy (i, k)).symm.trans (hu i k)⟩
  let ρ : AddChar G (Module.End ℂ (WO S T → ℂ)) :=
    { toFun := fun y => heisL ψ S T (J y)
      map_zero_eq_one' := LinearMap.ext fun f => by
        rw [map_zero]; exact GlobalTheory.OrientedHeis.heisO_zero f
      map_add_eq_mul' := fun y y' => LinearMap.ext fun f => by
        have h0 : hO S T (J y) (J y') = 0 := by
          rw [← hJe y, ← hJe y', hO_smul_smul, he'.2.1, zero_mul]
        show heisO ψ S T _ f = heisO ψ S T _ (heisO ψ S T _ f)
        rw [GlobalTheory.OrientedHeis.heisO_heisO, symplOH, symplO, h0, mul_zero, map_zero, mul_zero,
          AddChar.map_zero_eq_one, one_smul, map_add] }
  have hlev : ∀ f, IsThetaFunO ψ S T f → ∃ U : AddSubgroup G, IsOpen (U : Set G) ∧ ∀ y ∈ U, ρ y f = f := fun f hf => by
    obtain ⟨U, hU, h⟩ := hf.level
    exact ⟨U.comap J, hU.preimage hJ, fun y hy => h _ hy (hJinf y)⟩
  obtain ⟨U, hU, hUg⟩ := hlev g hg
  obtain ⟨χ, ℓ, hℓ, hχ, hℓχ⟩ := exists_char_form ρ g hg0 fun y => by
    obtain ⟨N, hN, h⟩ := exists_nsmul_mem_open U hU y
    exact ⟨N, hN, hUg _ h⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 U.zero_mem
  choose a ha using fun p : Fin T.rank × Fin S.rank =>
    exists_eq_dilate (ψ.compAddMonoidHom ι) (hψ.1.1.comp hι) (GlobalTheory.StdCharLocal.psiV_ne_one D ψ hψ v)
      (χ.compAddMonoidHom (AddMonoidHom.single (fun _ => Fv D.host.F v) p)) hr fun x hx =>
        hχ _ (hUg _ (hball (mem_ball_zero_iff.2 (by
          show ‖(Pi.single p x : G)‖ < r
          rwa [Pi.norm_single]))))
  choose γ hγ using fun p : Fin T.rank × Fin S.rank => exists_hO_eq S T p.1 p.2 D.host.xi0⁻¹
  let t : WO S T := ∑ p, (fj D (sg (a p)) * e) • γ p
  have hte : IsHalf e (-t) := fun i k => by
    simp only [t, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, mul_left_comm e, he.1]
  have hχt : ∀ y, χ y = ψ (symplO S T (J y) t) := fun y => by
    let B : WO S T →+ AF D.host.F := AddMonoidHom.mk' (symplO S T (J y)) ((GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_alt D S T).2.1 _)
    have h1 : ∀ p, B ((fj D (sg (a p)) * e) • γ p) = ι (a p * y p) := fun p => by
      show Algebra.trace _ _ (_ * hO S T _ _) = _
      rw [← one_smul (AE D) (J y), hO_smul_smul, hγ, one_mul, mul_left_comm, ← mul_assoc (incA D _), ← map_mul (incA D),
        mul_inv_cancel₀ (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D), map_one, one_mul, map_mul (cA D), cA_fj]
      exact GlobalTheory.SplitAnnihilator.trace_split he' _ _
    have h2 : symplO S T (J y) t = ∑ p, ι (a p * y p) := by
      rw [← Finset.sum_congr rfl fun p _ => h1 p, ← map_sum]
      rfl
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [h2]
    refine Finset.induction_on (motive := fun s => χ (∑ p ∈ s, Pi.single p (y p)) = ψ (∑ p ∈ s, ι (a p * y p)))
      Finset.univ (by simp) fun p s hp ih => ?_
    rw [Finset.sum_insert hp, Finset.sum_insert hp, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ih]
    exact congrArg (· * _) (ha p (y p))
  have hne : ∀ x, ψ x ≠ 0 := fun x h => by simpa [h] using hψ.1.2.1 x
  have hcomm : ∀ y f, ρ y (heisO ψ S T t f) = χ y • heisO ψ S T t (ρ y f) := fun y f => by
    rw [hχt]; exact heisO_comm _ _ _
  have h := H (ℓ.comp (heisL ψ S T t)) (fun u hu f hf => by
    obtain ⟨y, rfl⟩ := hJs u hu
    obtain ⟨U', hU', hUf⟩ := hlev f hf
    obtain ⟨N, hN, h⟩ := exists_nsmul_mem_open (U ⊓ U') (hU.inter hU') y
    have h1 := hℓχ y (heisO ψ S T t f) N hN (by rw [hcomm, hχ _ (hUg _ h.1), hUf _ h.2, one_smul])
    rw [hcomm, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ (hχt y ▸ hne _) h1) (-t) hte
  change ℓ (heisO ψ S T t (heisO ψ S T (-t) g)) = 0 at h
  rw [GlobalTheory.OrientedHeis.heisO_heisO, add_neg_cancel, GlobalTheory.OrientedHeis.heisO_zero, map_smul, smul_eq_mul] at h
  exact mul_ne_zero (hne _) hℓ h
