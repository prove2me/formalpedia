-- Prove2me | solution 1 for GlobalTheory.MtRead.WtEmb.exists_wtMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:55:35.900214+00:00
-- url     : https://prove2.me/submissions/1423c293-cdea-40a4-b09e-c53e0d28e693

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisConjDefiniteFormsSemilinearEquiv
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarmonicPolynomialEqZeroOfFunctionStatement
import Definitions.hex_cf.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicValueSpaceMapEqDualWeylModuleFunctioStatement
import Definitions.hex_cc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffPolynomialEqZeroOfVanishingOnGLFamily
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_7a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesMatchesRationalPointsStatement
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeightEmbeddingHarmonicPolynomialsLattices
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_f1.hex_11.Thm_Formalism_L2_DIV_nabAtr_isLattice
import Theorems.hex_48.hex_06.Thm_Formalism_UG_P_csGlob_lattice
import Theorems.hex_1b.hex_42.Thm_GlobalTheory_CoefModel_linearIndependent_mapVV
import Theorems.hex_26.hex_7b.Thm_GlobalTheory_ConjTwist_mapVV_rhoVr
import Theorems.hex_13.hex_e2.Thm_GlobalTheory_ExportSeries_realGL_rat
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_MtRead_WtEmb_cfn_injective
import Theorems.hex_72.hex_80.Thm_GlobalTheory_MtRead_WtEmb_coefFn_eq_cfn
import Theorems.hex_2f.hex_0f.Thm_GlobalTheory_MtRead_WtEmb_domWeight_eq
import Theorems.hex_04.hex_36.Thm_GlobalTheory_MtRead_WtEmb_exists_psi
import Theorems.hex_b6.hex_09.Thm_GlobalTheory_MtRead_WtEmb_linInd_mapVV
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_MtRead_WtEmb_mapVV_mapK
import Theorems.hex_84.hex_13.Thm_GlobalTheory_MtRead_WtEmb_mem_coefLat_iff
import Theorems.hex_76.hex_04.Thm_GlobalTheory_MtRead_WtEmb_psi_inj
import Theorems.hex_7f.hex_32.Thm_GlobalTheory_MtRead_WtEmb_psi_rhoVr
import Theorems.hex_fb.hex_76.Thm_GlobalTheory_MtRead_WtEmb_sumMap_apply
import Theorems.hex_c9.hex_32.Thm_GlobalTheory_T_frameKeepsMatrices_matches_rationalPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MtRead
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.MtRead GlobalTheory.MtRead.WtEmb
theorem solution : ∀ (D : D7) (S T : HSp D) (B : GlobalTheory.ExportSeries.Base S T), B.Good → ∀ (n : ℕ) (hF : D.host.F = maximalRealSubfield D.host.E) (P : principalLevelFrame.RowPsi S n), IdFrame hF P → ∀ (hn : S.rank = n) (K₀ : Type) [Field K₀] (R : Type) [CommRing R] [IsDomain R] (e : FractionRing R →+* ℂ) (f : K₀ →+* FractionRing R) (s : ↥D.LL0 →+* K₀), (∀ x, e (f (s x)) = embLL0 D x) → IsCoefRing (embLL0 D) (labLL0 D) (e.comp (algebraMap R (FractionRing R))).range → ∀ (W₀ : Type) [AddCommGroup W₀] [Module K₀ W₀] (ρ₀ : Representation K₀ (ReciprocityTheory.Aut.GQ D.host.E n) W₀) (lam : D.what₂.Tau → DomWeight n), (∀ τ a, (lam τ).w (Fin.cast hn a) = (B.w.lam τ).w a) → ∀ T₀ : W₀ ≃ₗ[K₀] VV K₀ lam, (∀ (γ : ReciprocityTheory.Aut.GQ D.host.E n) (γ₀ : GL (Fin n) D.host.E), (((γ : GAf D.host.E n) : GL (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) : Matrix (Fin n) (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) = (γ₀ : Matrix (Fin n) (Fin n) D.host.E).map Algebra.TensorProduct.includeLeftRingHom → ∀ x, T₀ (ρ₀ γ x) = rhoVr (fun τ => s.comp (labLL0 D τ)) lam γ₀ (T₀ x)) → ∀ (W : Type) [AddCommGroup W] [Module (FractionRing R) W] (ρ : Representation (FractionRing R) (ReciprocityTheory.Aut.GQ D.host.E n) W), (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b₀ : Module.Basis ι K₀ W₀) (b₁ : Module.Basis ι (FractionRing R) W), ∀ γ : ReciprocityTheory.Aut.GQ D.host.E n, LinearMap.toMatrix b₁ b₁ (ρ γ) = (LinearMap.toMatrix b₀ b₀ (ρ₀ γ)).map f) → ∃ ω : W →ₛₗ[e] PolF D T.rank S.rank, WtMap B (frameEquiv P) R e ρ ω := by
  intro D S T B hB n hF P hP hn K₀ _ R _ _ e f s hs hc W₀ _ _ ρ₀ lam hlam T₀ hT₀ W _ _ ρ hW
  subst hn
  obtain rfl : lam = B.w.lam := funext fun τ => domWeight_eq fun a => hlam τ a
  obtain ⟨ι, _, _, b₀, b₁, hmat⟩ := hW
  set O : Subring ℂ := (e.comp (algebraMap R (FractionRing R))).range with hO
  have hm : ∀ τ, B.w.p τ + B.w.q τ ≤ T.rank := fun τ => by
    have h1 := hB.sig τ
    have h2 := Formalism.BasicNotions.sig_sum _ hB.sigOK (tauE D τ)
    rw [← h1] at h2
    exact h2.le
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ := exists_psi (m := T.rank) B.w B.F.BS hB.wt hm
  have hΨinj := psi_inj hΨ2
  let c₀ : Module.Basis ι K₀ (VV K₀ B.w.lam) := b₀.map T₀
  let v : ι → VV ℂ B.w.lam := fun x => GlobalTheory.CoefModel.mapVV (e.comp f) B.w.lam (c₀ x)
  have hv : LinearIndependent ℂ v := linInd_mapVV (e.comp f) B.w.lam c₀
  let Ω : W →ₛₗ[e] VV ℂ B.w.lam := sumMap e b₁ v
  have hΩ : ∀ (w : W) (y : VV K₀ B.w.lam), (∀ x, b₁.repr w x = f (c₀.repr y x)) →
      Ω w = GlobalTheory.CoefModel.mapVV (e.comp f) B.w.lam y := by
    intro w y h
    rw [show Ω w = sumMap e b₁ v w from rfl, sumMap_apply]
    conv_rhs => rw [← c₀.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [LinearMap.map_smulₛₗ, h x]
    rfl
  have hΩb : ∀ y, Ω (b₁ y) = v y := fun y => by
    rw [show Ω (b₁ y) = sumMap e b₁ v (b₁ y) from rfl, sumMap_apply]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hOinj : Function.Injective Ω := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h0 := Fintype.linearIndependent_iff.1 hv (fun x => e (b₁.repr w x)) hw
    refine b₁.repr.injective (Finsupp.ext fun x => ?_)
    rw [map_zero, Finsupp.zero_apply]
    exact (map_eq_zero_iff e e.injective).1 (h0 x)
  have hrepr : ∀ a : ι → FractionRing R, ∀ x, b₁.repr (b₁.equivFun.symm a) x = a x := fun a x => by
    have := congrFun (b₁.equivFun.apply_symm_apply a) x
    rwa [Module.Basis.equivFun_apply] at this
  have hsO : (e.comp f).comp s = embLL0 D := RingHom.ext hs
  have hemb : ∀ τ, (e.comp f).comp (s.comp (labLL0 D τ)) = tauE D τ := fun τ => by
    rw [← RingHom.comp_assoc, hsO]
    exact hc.emb τ
  refine ⟨Ψ ∘ₛₗ Ω, hΨinj.comp hOinj, fun w => hΨ1 _, ?_, ?_, ?_⟩
  ·
    intro γ γ' hγγ' w
    obtain ⟨γE, hγE⟩ : ∃ γE, Bridge.IsRatMat S γ' γE := by
      obtain ⟨y, -, hy⟩ := γ'.2
      exact ⟨y, hy.symm⟩
    have hmγ := (GlobalTheory.T.frameKeepsMatrices_matches_rationalPoints D S S.rank hF P hP).2 rfl γ γ' γE hγγ' hγE
    have hT := hT₀ γ γE (Matrix.ext fun a c => by simpa using hmγ a c)
    have hact : B.act (γ' : GA D S) = fockGL T.rank B.w B.F.BS (embGL (tauE D) γE) := by
      rw [Base.act, MonoidHom.comp_apply, realGL_rat hB.frame.vac.2.inf hγE]
    have htau : (fun τ => (e.comp f).comp (s.comp (labLL0 D τ))) = tauE D := funext hemb
    have key : Ω.comp (ρ γ) = (rhoVr (tauE D) B.w.lam γE).comp Ω := by
      refine b₁.ext fun y => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hΩb]
      have e1 : Ω (ρ γ (b₁ y)) = GlobalTheory.CoefModel.mapVV (e.comp f) B.w.lam (T₀ (ρ₀ γ (b₀ y))) := by
        refine hΩ _ _ fun x => ?_
        have := congrFun (congrFun (hmat γ) x) y
        rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply] at this
        rw [this]
        simp [c₀]
      rw [e1, hT, GlobalTheory.ConjTwist.mapVV_rhoVr, htau]
      rfl
    have := LinearMap.congr_fun key w
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    change Ψ (Ω (ρ γ w)) = B.act γ' (Ψ (Ω w))
    rw [this, hact, psi_rhoVr hB.wt hm hΨ1 hΨ2]
  ·
    intro h x hx
    obtain ⟨hx1, hx2⟩ := (mem_coefLat_iff B _ _ _ h x).1 hx
    obtain ⟨G, rfl⟩ := hΨ3 x hx1
    rw [hΨ2] at hx2
    suffices ∀ φ ∈ coefLatFn (embLL0 D) (labLL0 D) O B.w.lam (B.latAt h), ∃ w, cfn B.w.lam (Ω w) = φ by
      obtain ⟨w, hw⟩ := this _ hx2
      exact ⟨w, by change Ψ (Ω w) = Ψ G; rw [cfn_injective _ hw]⟩
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨F, -, rfl⟩ := hφ
      refine ⟨b₁.equivFun.symm fun x => f (c₀.repr (mapK s B.w.lam F) x), ?_⟩
      rw [hΩ _ (mapK s B.w.lam F) (hrepr _), mapVV_mapK, hsO, coefFn_eq_cfn]
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add φ₁ φ₂ _ _ h₁ h₂ =>
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨w₂, rfl⟩ := h₂
      exact ⟨w₁ + w₂, by rw [map_add, map_add]⟩
    | smul o φ _ h₁ =>
      obtain ⟨w₁, rfl⟩ := h₁
      obtain ⟨_, r, rfl⟩ := o
      refine ⟨algebraMap R (FractionRing R) r • w₁, ?_⟩
      rw [LinearMap.map_smulₛₗ, map_smul]
      rfl
  ·
    intro h w
    have hL : Submodule.IsLattice D.host.E (B.latAt h) :=
      Formalism.UG.P.csGlob_lattice _ (Module.Finite.iff_fg.2 hB.frame.sdS.1.fg) hB.frame.sdS.1.span_eq_top _
    let Lat : Submodule O (VV ℂ B.w.lam) :=
      (coefLatFn (embLL0 D) (labLL0 D) O B.w.lam (B.latAt h)).comap ((cfn B.w.lam).restrictScalars O)
    have hsmul : ∀ (c : R) {G : VV ℂ B.w.lam}, G ∈ Lat → e (algebraMap R (FractionRing R) c) • G ∈ Lat :=
      fun c G hG => Lat.smul_mem (⟨_, c, rfl⟩ : O) hG
    let Q : VV K₀ B.w.lam → Prop := fun y => ∀ r : FractionRing R, ∃ c : R, c ≠ 0 ∧
      e (algebraMap R (FractionRing R) c * r) • GlobalTheory.CoefModel.mapVV (e.comp f) B.w.lam y ∈ Lat
    have hQ0 : Q 0 := fun r => ⟨1, one_ne_zero, by rw [map_zero, smul_zero]; exact zero_mem _⟩
    have hQadd : ∀ y₁ y₂, Q y₁ → Q y₂ → Q (y₁ + y₂) := fun y₁ y₂ h₁ h₂ r => by
      obtain ⟨c₁, hc₁, h₁⟩ := h₁ r
      obtain ⟨c₂, hc₂, h₂⟩ := h₂ r
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
      rw [map_add, smul_add, map_mul (algebraMap R (FractionRing R)) c₂ c₁, mul_assoc, map_mul e, ← smul_smul]
      refine add_mem (hsmul c₂ h₁) ?_
      rw [← map_mul e, ← mul_assoc, ← map_mul (algebraMap R (FractionRing R)), mul_comm c₂ c₁,
        map_mul (algebraMap R (FractionRing R)), mul_assoc, map_mul e, ← smul_smul]
      exact hsmul c₁ h₂
    have hQsmul : ∀ (k : K₀) y, Q y → Q (k • y) := fun k y hy r => by
      obtain ⟨c, hc0, hc⟩ := hy (r * f k)
      refine ⟨c, hc0, ?_⟩
      rw [LinearMap.map_smulₛₗ, smul_smul, RingHom.comp_apply, ← map_mul, mul_assoc]
      exact hc
    have hQbase : ∀ F ∈ nabAtr (labLL0 D) B.w.lam (B.latAt h), Q (mapK s B.w.lam F) := fun F hF r => by
      obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors R) r
      refine ⟨d, nonZeroDivisors.ne_zero d.2, ?_⟩
      rw [mul_comm (algebraMap R (FractionRing R) _) r, had, mapVV_mapK, hsO]
      refine hsmul a ?_
      change cfn B.w.lam (GlobalTheory.CoefModel.mapVV (embLL0 D) B.w.lam F) ∈ coefLatFn _ _ _ _ _
      rw [← coefFn_eq_cfn]
      exact Submodule.subset_span ⟨F, hF, rfl⟩
    have hspanLL : ∀ G ∈ Submodule.span (↥D.LL0) (nabAtr (labLL0 D) B.w.lam (B.latAt h) : Set (VV (↥D.LL0) B.w.lam)),
        Q (mapK s B.w.lam G) := by
      intro G hG
      induction hG using Submodule.span_induction with
      | mem F hF => exact hQbase F hF
      | zero => rw [map_zero]; exact hQ0
      | add _ _ _ _ h₁ h₂ => rw [map_add]; exact hQadd _ _ h₁ h₂
      | smul k _ _ h₁ => rw [LinearMap.map_smulₛₗ]; exact hQsmul _ _ h₁
    have hlat := Formalism.L2.DIV.nabAtr_isLattice (labLL0 D) B.w.lam (B.latAt h) hL
    have hg : ∀ i, Q (mapK s B.w.lam (bVV (↥D.LL0) B.w.lam i)) := fun i =>
      hspanLL _ (by rw [hlat.span_eq_top]; trivial)
    have hgind : LinearIndependent K₀ fun i => mapK s B.w.lam (bVV (↥D.LL0) B.w.lam i) := by
      refine Fintype.linearIndependent_iff.2 fun k hk i => ?_
      have h1 := congrArg (GlobalTheory.CoefModel.mapVV (e.comp f) B.w.lam) hk
      rw [map_sum, map_zero] at h1
      simp only [LinearMap.map_smulₛₗ, mapVV_mapK] at h1
      rw [hsO] at h1
      have := Fintype.linearIndependent_iff.1 (GlobalTheory.CoefModel.linearIndependent_mapVV (embLL0 D) B.w.lam)
        (fun i => (e.comp f) (k i)) h1 i
      exact (map_eq_zero_iff (e.comp f) (e.comp f).injective).1 this
    haveI : FiniteDimensional K₀ (VV K₀ B.w.lam) := Module.Finite.of_basis (bVV K₀ B.w.lam)
    have hgspan := hgind.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis (bVV K₀ B.w.lam)).symm
    have hQall : ∀ y : VV K₀ B.w.lam, Q y := by
      intro y
      have hy : y ∈ Submodule.span K₀ (Set.range fun i => mapK s B.w.lam (bVV (↥D.LL0) B.w.lam i)) := by
        rw [hgspan]; trivial
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hg i
      | zero => exact hQ0
      | add _ _ _ _ h₁ h₂ => exact hQadd _ _ h₁ h₂
      | smul k _ _ h₁ => exact hQsmul _ _ h₁
    choose cx hcx0 hcx using fun x => hQall (c₀ x) (b₁.repr w x)
    refine ⟨∏ x, cx x, Finset.prod_ne_zero_iff.2 fun x _ => hcx0 x, ?_⟩
    refine (mem_coefLat_iff B _ _ _ h _).2 ⟨hΨ1 _, ?_⟩
    change harmFn T.rank B.w B.F.BS (Ψ (Ω _)) ∈ _
    rw [hΨ2]
    change Ω _ ∈ Lat
    rw [show Ω (algebraMap R (FractionRing R) (∏ x, cx x) • w) =
      sumMap e b₁ v (algebraMap R (FractionRing R) (∏ x, cx x) • w) from rfl, sumMap_apply]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have e1 : algebraMap R (FractionRing R) (∏ x, cx x) * b₁.repr w x =
        algebraMap R (FractionRing R) (∏ x' ∈ Finset.univ.erase x, cx x') *
          (algebraMap R (FractionRing R) (cx x) * b₁.repr w x) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x), map_mul, mul_assoc]
    rw [e1, map_mul e, ← smul_smul]
    exact hsmul _ (hcx x)
