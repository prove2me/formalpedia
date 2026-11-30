-- Prove2me | solution 1 for LevelTowerAlt.LocalPrimeBound.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:52.596822+00:00
-- url     : https://prove2.me/submissions/8b1177b8-bc14-49f0-bc60-acd3ff20d1e5

import Mathlib
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Definitions.hex_f1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionFieldStatement
import Definitions.hex_05.hex_b3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_InFibreLoc
import Theorems.hex_da.hex_74.Thm_LevelTowerAlt_LocalPrimeBound_exists_prime_mem
import Theorems.hex_0f.hex_e4.Thm_LevelTowerAlt_LocalPrimeBound_lie_cast
import Theorems.hex_c3.hex_51.Thm_LevelTowerAlt_LocalPrimeBound_centre_loc
import Theorems.hex_8a.hex_40.Thm_LevelTowerAlt_LocalPrimeBound_inFibre_loc
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LabPt_valAt_unique
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_95.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_isTanAt_epsHom
import Theorems.hex_6f.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_spec_dualMap_comp
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_valAt_base
import Theorems.hex_99.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_LieMove_main
import Theorems.hex_40.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_main
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_40.hex_89.Thm_GlobalTheory_T_lie_lattice_eval_fraction_field
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_68.hex_80.Thm_LevelTowerAlt_LocalPrimeBound_emb_value
import Theorems.hex_a1.hex_79.Thm_LevelTowerAlt_LocalPrimeBound_exists_val
import Theorems.hex_d4.hex_52.Thm_LevelTowerAlt_LocalPrimeBound_exists_value
import Theorems.hex_d5.hex_a7.Thm_LevelTowerAlt_LocalPrimeBound_off_S
import Theorems.hex_5f.hex_9d.Thm_LevelTowerAlt_LocalPrimeBound_on_S
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y) {L : Type} [Field L] [NumberField L] (z : Sp (𝓞 L) ⟶ 𝔐.X)
set_option maxHeartbeats 800000
namespace LevelTowerAlt.LocalPrimeBound
theorem _root_.solution {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
    (ML : LieModel 𝔐.t.G (spMap (algebraMap (𝓞 L) L) ≫ z) V) (ρ : 𝓞 E →+* Module.End L V)
    (hact : ML.IsActOf 𝔐.t.act.act ρ) (σ₀ : CMType H ⊕ CMType H → (𝓞 E →+* 𝓞 L))
    (hσ : ∀ s a, ValAt 𝔐.ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (𝔐.emb s a) (algebraMap (𝓞 L) L (σ₀ s a)))
    (hinj : Function.Injective fun s => (algebraMap (𝓞 L) L).comp (σ₀ s)) (κ : ℕ → Ω) (k : ℕ → 𝓞 L)
    (hκ : ∀ p ∈ S, HT.HTFree 𝔐 p ∧ HT.Sandwich 𝔐 p (κ p) ∧
      ValAt 𝔐.ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (κ p) (algebraMap (𝓞 L) L (k p)))
    (hdisc : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ discr E → r ∈ S) (s : CMType H ⊕ CMType H)
    (P : Ideal (𝓞 L)) [hP : P.IsPrime] (cc : Localization.AtPrime P →+* L)
    (hc : cc.comp (algebraMap (𝓞 L) _) = algebraMap (𝓞 L) L) :
    (∀ x ∈ eigSp ρ ((algebraMap (𝓞 L) L).comp (σ₀ s)),
      (∃ v : epsAt z ⟶ 𝔐.t.G, IsTanAt 𝔐.t.G z v ∧
        (ML.pt x).left = spMap (dualMap (algebraMap (𝓞 L) L)) ≫ v.left) →
      ∃ t ∉ P, t • x ∈ Submodule.span (𝓞 L) {x' | ∃ e ∈ 𝔐.V s ⟨z (⟨P, hP⟩ : PrimeSpectrum (𝓞 L)), 𝔐.all _⟩,
        𝔐.M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')}) ∧
    ∀ x, (∃ t ∉ P, t • x ∈ Submodule.span (𝓞 L) {x' | ∃ e ∈ 𝔐.V s ⟨z (⟨P, hP⟩ : PrimeSpectrum (𝓞 L)), 𝔐.all _⟩,
        𝔐.M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')}) → ∀ d ∈ differentIdeal ℤ (𝓞 E),
      (∏ p ∈ S, k p) • σ₀ s d • x ∈ eigSp ρ ((algebraMap (𝓞 L) L).comp (σ₀ s)) ∧
      ∃ w : epsAt (spMap (algebraMap (𝓞 L) (Localization.AtPrime P)) ≫ z) ⟶ 𝔐.t.G, IsTanAt 𝔐.t.G _ w ∧
        (ML.pt ((∏ p ∈ S, k p) • σ₀ s d • x)).left = spMap (dualMap cc) ≫ w.left := by
  classical
  have hξ := 𝔐.tie.gen
  let A := Localization.AtPrime P
  letI : Algebra A L := cc.toAlgebra
  have hc' : ∀ a, algebraMap A L (algebraMap (𝓞 L) A a) = algebraMap (𝓞 L) L a := fun a => RingHom.congr_fun hc a
  haveI : IsScalarTower (𝓞 L) A L := IsScalarTower.of_algebraMap_eq fun a => (hc' a).symm
  letI : Module A V := Module.compHom V cc
  haveI : IsScalarTower A L V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower (𝓞 L) A V := IsScalarTower.of_algebraMap_smul fun r x => by
    rw [← algebraMap_smul L (algebraMap (𝓞 L) A r) x, hc', algebraMap_smul]
  haveI : IsFractionRing A L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl A L
  have inj := IsFractionRing.injective A L
  let zA : Sp A ⟶ 𝔐.X := spMap (algebraMap (𝓞 L) A) ≫ z
  have hzL : spMap (algebraMap (𝓞 L) L) ≫ z = Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ zA := by
    rw [← hc, ← Category.assoc]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
    rfl
  obtain ⟨MC, hM1, hM2, hM3⟩ := lie_cast 𝔐.M hzL ML _ ρ hact
  have hq : (⟨centre zA, 𝔐.all _⟩ : Cpt 𝔐.ξ) = ⟨z (⟨P, hP⟩ : PrimeSpectrum (𝓞 L)), 𝔐.all _⟩ :=
    Subtype.ext (centre_loc z P)
  have hmv : ∀ (e : 𝔐.Li) (q q' : Cpt 𝔐.ξ), q = q' → e ∈ 𝔐.V s q → e ∈ 𝔐.V s q' := by
    rintro e _ _ rfl h; exact h
  have hfib : ∀ x, x ∈ 𝔐.M.fibAt (𝔐.V s) zA MC ↔ ∃ t ∉ P, t • x ∈ Submodule.span (𝓞 L)
      {x' | ∃ e ∈ 𝔐.V s ⟨z (⟨P, hP⟩ : PrimeSpectrum (𝓞 L)), 𝔐.all _⟩,
        𝔐.M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')} := by
    intro x
    have e1 : 𝔐.M.fibAt (𝔐.V s) zA MC = Submodule.span A
        {x' | ∃ e ∈ 𝔐.V s ⟨z (⟨P, hP⟩ : PrimeSpectrum (𝓞 L)), 𝔐.all _⟩,
          𝔐.M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')} := by
      unfold LieModel.fibAt
      congr 1
      ext w
      exact ⟨fun ⟨_, e, h1, h2⟩ => ⟨e, hmv e _ _ hq h1, (hM2 _ _).1 h2⟩,
        fun ⟨e, h1, h2⟩ => ⟨𝔐.all _, e, hmv e _ _ hq.symm h1, (hM2 _ _).2 h2⟩⟩
    rw [e1, IsLocalization.mem_span_iff P.primeCompl]
    have e2 : ∀ (t : P.primeCompl) (u : V), (t : 𝓞 L) • IsLocalization.mk' A (1 : 𝓞 L) t • u = u := fun t u => by
      rw [← algebraMap_smul A (t : 𝓞 L), smul_smul, IsLocalization.mk'_spec', map_one, one_smul]
    constructor
    · rintro ⟨u, hu, t, rfl⟩
      exact ⟨t, t.2, by rwa [e2]⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨_, h, ⟨t, ht⟩, by rw [smul_comm]; exact (e2 ⟨t, ht⟩ x).symm⟩
  have hlat := GlobalTheory.T.lie_lattice_eval_fraction_field 𝔐.X 𝔐.t.G Ω 𝔐.ξ 𝔐.Li 𝔐.M A zA L V MC hξ 𝔐.t.semi.smooth (𝔐.all _) (𝔐.all _)
  have hval : ∀ {a : Ω} {r : A} {n : 𝓞 L}, ValAt 𝔐.ξ zA a r →
      ValAt 𝔐.ξ (spMap (algebraMap (𝓞 L) L) ≫ z) a (algebraMap (𝓞 L) L n) →
      ValAt 𝔐.ξ zA a (algebraMap (𝓞 L) A n) := fun {a r n} h1 h2 => by
    have h3 := LieTangent.valAt_base hξ (algebraMap A L) h1
    rw [← hzL] at h3
    have h4 := LieTangent.valAt_unique hξ h3 h2
    rw [← hc'] at h4
    rwa [← inj h4]
  let σA : CMType H ⊕ CMType H → (𝓞 E →+* A) := fun s => (algebraMap (𝓞 L) A).comp (σ₀ s)
  have hσA : ∀ s a, ValAt 𝔐.ξ zA (𝔐.emb s a) (σA s a) := fun s a => by
    obtain ⟨r, hr⟩ := emb_value 𝔐 zA s a
    exact hval hr (hσ s a)
  have hσe : ∀ s, (algebraMap A L).comp (σA s) = (algebraMap (𝓞 L) L).comp (σ₀ s) := fun s =>
    RingHom.ext fun a => hc' _
  have main : 𝔐.M.fibAt 𝔐.M.lat zA MC ⊓ (eigSp ρ ((algebraMap A L).comp (σA s))).restrictScalars A ≤
      𝔐.M.fibAt (𝔐.V s) zA MC ∧ ∀ w ∈ 𝔐.M.fibAt (𝔐.V s) zA MC, ∀ d ∈ differentIdeal ℤ (𝓞 E),
      algebraMap (𝓞 L) A (∏ p ∈ S, k p) • σA s d • w ∈
        𝔐.M.fibAt 𝔐.M.lat zA MC ⊓ (eigSp ρ ((algebraMap A L).comp (σA s))).restrictScalars A := by
    by_cases hex : ∃ p ∈ S, (p : 𝓞 L) ∈ P
    · obtain ⟨p, hpS, hp⟩ := hex
      have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 (𝔐.S_prime p hpS).ne_zero
      have hP0 : P ≠ ⊥ := fun h => hp0 (by rwa [h, Ideal.mem_bot] at hp)
      haveI : IsDiscreteValuationRing A :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) hP0 A
      obtain ⟨v, hv, hv1⟩ := exists_val A L
      have hvp : v (p : L) < 1 := by
        have := hv1 (algebraMap (𝓞 L) A p) fun h => (IsLocalization.AtPrime.isUnit_to_map_iff A P _).1 h hp
        rwa [hc', map_natCast] at this
      obtain ⟨h1, h2, h3⟩ := hκ p hpS
      obtain ⟨r, hr⟩ := exists_value zA (𝔐.all _) (h2 _ (inFibre_loc 𝔐 z P hp)).1
      obtain ⟨a1, a2⟩ := on_S 𝔐 zA MC ρ hM3 hpS (κ p) h1 h2 v hv hvp s (σA s) (hσA s) _ (hval hr h3)
      refine ⟨a1, fun w hw d hd => ?_⟩
      rw [← Finset.prod_erase_mul S k hpS, map_mul, mul_smul]
      exact Submodule.smul_mem _ _ (a2 w hw d hd)
    · have hun : ∀ n : ℕ, (n : 𝓞 L) ∉ P → IsUnit (n : A) := fun n hn => by
        rw [← map_natCast (algebraMap (𝓞 L) A)]
        exact IsLocalization.map_units A (⟨n, hn⟩ : P.primeCompl)
      have e := off_S 𝔐 zA MC ρ hM3 σA hσA (by simpa only [hσe] using hinj)
        (fun p hp => hun p fun h => hex ⟨p, hp, h⟩)
        (hun _ fun h => by
          obtain ⟨r, h1, h2, h3⟩ := exists_prime_mem P _ (Int.natAbs_ne_zero.2 (discr_ne_zero E)) h
          exact hex ⟨r, hdisc r h1 (Int.natCast_dvd.2 h2), h3⟩) s
      refine ⟨e.ge, fun w hw d _ => ?_⟩
      rw [← e]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hw)
  rw [hσe] at main
  refine ⟨fun x hx ⟨v, hv, hxv⟩ => (hfib x).1 (main.1 ⟨(hlat x).2 ?_, hx⟩), fun x hx d hd => ?_⟩
  · refine ⟨LieCarrier.epsHom (algebraMap (𝓞 L) A) z zA rfl ≫ v, LieFib.isTanAt_epsHom _ _ _ _ _ hv, ?_⟩
    rw [hM1, hxv, ← hc]
    exact (congrArg (· ≫ v.left) (LieFib.spec_dualMap_comp _ cc)).trans (Category.assoc _ _ _)
  · obtain ⟨h1, h2⟩ := main.2 x ((hfib x).2 hx) d hd
    have e : algebraMap (𝓞 L) A (∏ p ∈ S, k p) • σA s d • x = (∏ p ∈ S, k p) • σ₀ s d • x := by
      rw [algebraMap_smul]
      exact congrArg _ (algebraMap_smul A (σ₀ s d) x)
    rw [e] at h1 h2
    obtain ⟨w, hw, hw'⟩ := (hlat _).1 h1
    exact ⟨h2, w, hw, (hM1 _).symm.trans hw'⟩
end LevelTowerAlt.LocalPrimeBound
