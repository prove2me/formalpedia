-- Prove2me | solution 1 for GlobalTheory.Growth.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:57:48.136513+00:00
-- url     : https://prove2.me/submissions/2aa01091-082e-45a4-b101-6048e886344f

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_46.hex_c8.Thm_GlobalTheory_Growth_exists_gens
import Theorems.hex_8d.hex_83.Thm_GlobalTheory_Growth_restr_of
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_Growth_restr_toLam
import Theorems.hex_f5.hex_c7.Thm_GlobalTheory_Growth_toLam_genPoly
import Theorems.hex_f8.hex_7a.Thm_GlobalTheory_Growth_genPoly_coeff_zero
import Theorems.hex_f0.hex_71.Thm_GlobalTheory_Growth_genPoly_coeff_single
import Theorems.hex_44.hex_39.Thm_GlobalTheory_Growth_sq_mem_idl
import Theorems.hex_ae.hex_4d.Thm_GlobalTheory_Growth_algebraMap_eq_zero
import Theorems.hex_39.hex_06.Thm_GlobalTheory_Growth_inj_ext
import Theorems.hex_4d.hex_ae.Thm_GlobalTheory_Growth_isAuxiliaryPlaceFamily_of_onePlaceExtension
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_85.hex_ca.Thm_GlobalTheory_FitSquare_fitting_exact
import Theorems.hex_30.hex_9e.Thm_GlobalTheory_Growth_represents_of_computes
import Theorems.hex_a3.hex_be.Thm_GlobalTheory_TwSys_toLam_surjective
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_86.hex_2d.Thm_GlobalTheory_TwistDet_exists_frob_of_conj
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TwistDet_isConjPl_unique
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm
import Theorems.hex_16.hex_98.Thm_GlobalTheory_TwistDet_over_trans
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_01.hex_d3.Thm_ReciprocityTheory_Gal_inv_mul_mem_Ine_of_isFrob
import Theorems.hex_c4.hex_a4.Thm_ReciprocityTheory_Gal_isFrob_mul_of_mem_Ine
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
variable {s : X.Sig i} {M R n : ℕ} {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
  {A : Finset (PlE D.host)} {L : Subgroup (GE N)} {z : GE N} {P : Fin R ⊕ Fin n → PlE D.host}
  {P' : Fin R ⊕ Fin (n + 1) → PlE D.host}
namespace GlobalTheory.Growth
theorem _root_.solution (hT : TameQuotient) (hn : n < R) (hM : nu X i + 1 ≤ M) (hL : Small2 i s M L z) (hS : PiLocalization₂ i M d A L z P')
    (hE : Ext P P') {Q Q' : Finset (PlE D.host)} (hQ : IsQ P Q) (hQ' : IsQ P' Q') {a a' : ℕ}
    {Φ : Matrix (Fin a) (Fin a) (abelian₂ X i M (Fin R ⊕ Fin n))} {Φ' : Matrix (Fin a') (Fin a') (abelian₂ X i M (Fin R ⊕ Fin (n + 1)))}
    (hΦ : Computes bkP i s M (fun q => d (P q)) Q Φ) (hΦ' : Computes bkP i s M (fun q => d (P' q)) Q' Φ') :
    ∃ u : MvPolynomial (Fin R ⊕ Fin n) (X.O0 i), u.coeff 0 = 0 ∧ IsUnit (u.coeff (Finsupp.single (.inl ⟨n, hn⟩) 1)) ∧
      toRed X i M _ (toLam X i M _ u ^ (2 * D.R.r) * Φ.det) ∈
        Ideal.span {toRed X i M _ (restr X i M (Sum.map id Fin.castSucc) Φ'.det)} ∧
      (a' = 0 ∨ ∀ b c, toRed X i M _ (toLam X i M _ u ^ (2 * D.R.r) * Φ.adjugate b c) ∈
        Ideal.span (Set.range fun p : Fin a' × Fin a' =>
          toRed X i M _ (restr X i M (Sum.map id Fin.castSucc) (Φ'.adjugate p.2 p.1)))) := by
  classical
  have hp : (X.l i).Prime := (X.lPrime i).out
  obtain ⟨hA', -, hS⟩ := hS
  obtain ⟨hdec, hfr⟩ := hS (Fin.last n)
  have hA := isAuxiliaryPlaceFamily_of_onePlaceExtension hA' hE
  set P₀ := P' (.inr (Fin.last n)) with hP₀
  obtain ⟨P₁, hP₁⟩ := exists_isConjPl P₀
  let V : Fin 2 → PlE D.host := ![P₀, P₁]
  have hVo : ∀ j, Over P₀ (V j) := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr hP₁⟩
  have hno : ∀ q j, ¬ Over (P q) (V j) := fun q j h => by
    have := hA'.2.1 (Sum.map id Fin.castSucc q) (.inr (Fin.last n)) (hE q ▸ over_trans h (over_symm (hVo j)))
    rcases q with q | q
    · exact Sum.inl_ne_inr this
    · exact (Fin.castSucc_lt_last q).ne (Sum.inr.inj this)
  let p := toRed X i M (Fin R ⊕ Fin n)
  let π := restr X i M (Sum.map id Fin.castSucc : Fin R ⊕ Fin n → Fin R ⊕ Fin (n + 1))
  let δ := delAll X i M fun q => d (P q)
  let χ : Del X i M (Fin R ⊕ Fin n) →* (Red X i M (Fin R ⊕ Fin n))ˣ :=
    (p.toRingHom.toMonoidHom.comp (MonoidAlgebra.of _ _)).toHomUnits
  let κ : GE N →* (Red X i M (Fin R ⊕ Fin n))ˣ := (χ.comp δ)⁻¹
  have hκ : ∀ g, (κ g : Red X i M (Fin R ⊕ Fin n)) = p (MonoidAlgebra.of _ _ (δ g)⁻¹) := fun g => rfl
  have hk : ((X.l i ^ (nu X i + 1) : ℕ) : Red X i M (Fin R ⊕ Fin n)) = 0 := by
    rw [← map_natCast (algebraMap (X.O0 i) _)]
    exact algebraMap_eq_zero sq_mem_idl
  have ps : Function.Surjective p := Ideal.Quotient.mkₐ_surjective (X.O0 i) _
  have πs : Function.Surjective π := fun y => by
    obtain ⟨F, rfl⟩ := toLam_surjective X i M _ y
    exact ⟨_, (restr_toLam X i M inj_ext _).trans (congrArg _ (MvPolynomial.killCompl_rename_app inj_ext F))⟩
  have r1 := represents_of_computes hΦ p ps κ (fun g => rfl) (nu X i + 1) hk
  have r2 := represents_of_computes hΦ' (p.comp π) (ps.comp πs) κ (fun g => by
    rw [hκ]
    refine congrArg p ((restr_of X i M _ (delAll X i M (fun q => d (P' q)) g)⁻¹).trans (congrArg _ ?_))
    funext q
    exact congrArg (fun v => -Multiplicative.toAdd (d v g)) (hE q)) (nu X i + 1) hk
  have hδI : ∀ j, ∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 (V j)), δ σ = 1 := fun j σ hσ => by
    funext q
    exact congrArg Multiplicative.toAdd ((hA.2.2 q).2.2.2.1 _ (hno q j) _ (N.plOm.2 _) σ hσ)
  have hδc : ∀ g, δ (cConj X g) = (δ g)⁻¹ := fun g => by
    funext q
    exact congrArg Multiplicative.toAdd (antiHom_cConj X (hA.2.2 q).2.1 g)
  have htr : ∀ g ∈ L, (Tgl i s g : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map (algebraMap (X.O0 i) (Red X i M (Fin R ⊕ Fin n))) = 1 :=
    fun g hg => by
      rw [Tgl_coe, ← Matrix.map_one (algebraMap (X.O0 i) _) (map_zero _) (map_one _)]
      ext b c
      rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub]
      exact algebraMap_eq_zero (hL.2.2 g hg b c)
  obtain ⟨φ, hφ⟩ : ∃ φ : GE N, IsFrob (N.plOm.1 P₀) (normV P₀) φ := exists_isFrob (N.plOm.2 _)
  have hF1 : ∀ σ : GE N, IsFrob (N.plOm.1 P₁) (normV P₁) σ → σ ∈ L ∧ δ σ = (δ φ)⁻¹ := fun σ hσ => by
    obtain ⟨σ₀, g, h0, rfl⟩ := exists_frob_of_conj X hP₁ hσ
    refine ⟨hL.1.2.1.conj_mem _ ((hL.1.2.2.1 σ₀ _ (cConj_apply X σ₀)).1 (hdec h0.1)) g, ?_⟩
    have h1 := hδI 0 _ (inv_mul_mem_Ine_of_isFrob hφ h0)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, hδc, h1]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : GE N, IsFrob (N.plOm.1 P₁) (normV P₁) ψ := exists_isFrob (N.plOm.2 _)
  have hIL : ∀ j, ∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 (V j)), σ ∈ L :=
    Fin.forall_fin_two.2 ⟨fun σ hσ => hdec (Ine_le_Dec _ hσ), fun σ hσ =>
      (L.mul_mem_cancel_left (hF1 ψ hψ).1).1 (hF1 _ (isFrob_mul_of_mem_Ine hψ hσ)).1⟩
  have hx : p (toLam X i M _ (genPoly X i M (δ φ))) = (χ (δ φ) : Red X i M (Fin R ⊕ Fin n)) - 1 := by
    rw [toLam_genPoly, map_sub, map_one]
    rfl
  obtain ⟨v, hv, ⟨e⟩⟩ := exists_gens (V := V) (x := p (toLam X i M _ (genPoly X i M (δ φ)))) hT hk
    (fun v => by
      rw [hQ, hQ']
      constructor
      · rintro ⟨q | q, hq⟩
        · exact Or.inl ⟨.inl q, hE (.inl q) ▸ hq⟩
        · induction q using Fin.lastCases with
          | last => exact Or.inr (hq.elim (fun h => ⟨0, h⟩) fun h => ⟨1, isConjPl_unique h hP₁⟩)
          | cast q => exact Or.inl ⟨.inr q, hE (.inr q) ▸ hq⟩
      · rintro (⟨q, hq⟩ | ⟨j, rfl⟩)
        · exact ⟨_, hE q ▸ hq⟩
        · exact ⟨_, hVo j⟩)
    (fun j => by
      have h0 := (hA'.1 _ _ (hVo j)).2.2.2.1
      refine ⟨fun h => h0 (X.twistExcludedPlaces_contains_residueChar i h), fun h => h0 ?_, fun h => ?_⟩
      · rcases h.1 with h | h
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
          exact X.placesOver_subset_exceptional i k hk
        · exact X.primes_subset_exceptional i h
      · obtain ⟨q, hq⟩ := (hQ _).1 h
        exact hno q j hq)
    (fun j => by
      have h0 := (hA'.1 _ _ (hVo j)).2.2.2.2.2
      have h1 : normV (V j) ≡ 1 [MOD 2 * X.l i ^ M] := by
        rw [← h0]
        exact (Nat.mod_modEq _ _).symm
      exact h1.of_dvd ((pow_dvd_pow _ hM).mul_left 2))
    (fun j σ hσ => ⟨by
      change (χ (δ σ))⁻¹ = 1
      rw [hδI j σ hσ, map_one, inv_one], htr σ (hIL j σ hσ)⟩)
    (Fin.forall_fin_two.2 ⟨⟨φ, hφ, htr φ (hdec hφ.1), -(χ (δ φ) : Red X i M (Fin R ⊕ Fin n)), by
      rw [hx]
      change _ = ((((χ (δ φ))⁻¹ : _ˣ) : Red X i M (Fin R ⊕ Fin n)) - 1) * _
      rw [mul_neg, sub_mul, Units.inv_mul, one_mul, neg_sub]⟩, ⟨ψ, hψ, htr ψ (hF1 ψ hψ).1, 1, by
      rw [hx]
      change _ = ((((χ (δ ψ))⁻¹ : _ˣ) : Red X i M (Fin R ⊕ Fin n)) - 1) * _
      rw [(hF1 ψ hψ).2, map_inv, inv_inv, mul_one]⟩⟩) r1 r2
  obtain ⟨f1, f2⟩ := GlobalTheory.FitSquare.fitting_exact _ _ _ _ (Submodule.span _ (Set.range v)).subtype (Submodule.span _ (Set.range v)).mkQ
    (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) (2 * D.R.r) (p (toLam X i M _ (genPoly X i M (δ φ))))
    (fun j => ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩)
    (by rw [Submodule.span_range_subtype_eq_top_iff])
    (fun m => Subtype.ext (by
      have : Submodule.span _ (Set.range v) ≤ LinearMap.ker (LinearMap.lsmul _ _ (p (toLam X i M _ (genPoly X i M (δ φ))))) :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hv j)
      exact this m.2))
    a' a _ _ ⟨LinearEquiv.refl _ _⟩ ⟨e⟩
  refine ⟨genPoly X i M (δ φ), genPoly_coeff_zero X i M _, ?_, ?_, f2.imp id fun f2 b c => ?_⟩
  · have h1 : Multiplicative.toAdd (δ φ) (.inl ⟨n, hn⟩) = 1 := by
      have := hfr ⟨n, hn⟩ φ hφ
      rw [if_pos (Fin.val_last n)] at this
      exact congrArg Multiplicative.toAdd ((congrArg (fun v => d v φ) (hE (.inl ⟨n, hn⟩))).symm.trans this)
    have : Fact (1 < X.l i ^ M) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    rw [genPoly_coeff_single, h1, ZMod.val_one, Nat.cast_one]
    exact isUnit_one
  · rw [Matrix.det_transpose, Matrix.det_transpose] at f1
    rw [map_mul, map_pow, AlgHom.map_det p, ← AlgHom.comp_apply, AlgHom.map_det (p.comp π)]
    exact f1
  · have f3 := f2.1 c b
    have a1 : ∀ b c, (Φ.map p).transpose.adjugate c b = p (Φ.adjugate b c) := fun b c => by
      rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
      exact (congrFun (congrFun (AlgHom.map_adjugate p Φ) b) c).symm
    have a2 : ∀ b c, (Φ'.map (p.comp π)).transpose.adjugate c b = p (π (Φ'.adjugate b c)) := fun b c => by
      rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
      exact (congrFun (congrFun (AlgHom.map_adjugate (p.comp π) Φ') b) c).symm
    simp only [a1, a2] at f3
    rw [map_mul, map_pow]
    exact f3
end GlobalTheory.Growth
