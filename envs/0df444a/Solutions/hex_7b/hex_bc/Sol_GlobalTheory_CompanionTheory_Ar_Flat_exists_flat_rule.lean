-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_flat_rule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:58.521363+00:00
-- url     : https://prove2.me/submissions/4287e665-265c-48a9-a780-ea4ff4a0ebb0

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_6d.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectorsStatement
import Definitions.hex_82.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameBorelChangeVectorsStatement
import Definitions.hex_3f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRingStatement
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLineIdempotentSections
import Theorems.hex_a6.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_dualMap_spMap_comp
import Theorems.hex_ae.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_under
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_fpt_snd
import Theorems.hex_f5.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_eq_zero_of_fields
import Theorems.hex_bb.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_pointRule
import Theorems.hex_62.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_conj_mult
import Theorems.hex_cc.hex_76.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_add__fd97b59dcc6b
import Theorems.hex_66.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_RuleGlue_wchar_detE
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_97.hex_d2.Thm_GlobalTheory_T_frame_borel_change_vectors
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_T_frame_point_vectors
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_de.hex_22.Thm_P2M_PositivityTheory_HtPt_Ml_spMap_comp__9e5e8add7416
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.RuleGlue
set_option maxHeartbeats 1600000
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Z : CptOver Y U) (φ : FrameFn Xo c), τ (H.rt : E) = H.rt0 → IsClopen U → IsLineFn U τ φ → FlatOnModel Z τ φ → ∃ s s' e : Formalism.L2.Pj.Rul Xo c, e ∈ Formalism.L2.Pj.sec Xo c 0 0 ∧ s * s' = e ∧ s * e = s ∧ s' * e = s' ∧ (∀ (a a' : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (f : Formalism.L2.Pj.Rul Xo c), (∀ x : (E →+* ℂ) × ℕ, x.2 < D.mult x.1 → (a' x : ℤ) = a x + Set.indicator {x : (E →+* ℂ) × ℕ | x.1 = ComplexEmbedding.conjugate τ} 1 x - Set.indicator {x : (E →+* ℂ) × ℕ | x.1 = τ} 1 x) → (f ∈ Formalism.L2.Pj.sec Xo c a n → f * s ∈ Formalism.L2.Pj.sec Xo c a' n) ∧ (f ∈ Formalism.L2.Pj.sec Xo c a' n → f * s' ∈ Formalism.L2.Pj.sec Xo c a n)) ∧ ∀ (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) (F : Type) [Field F] (ψ : p.R →+* F) (y : Sp F ⟶ Xo.XF c), under y = spMap ψ ≫ z.x → y ≫ pullback.snd _ _ = spMap (ψ.comp (algebraMap c.F p.R)) → (¬ Set.range y ⊆ U → ψ (e p z) = 0) ∧ (Set.range y ⊆ U → ψ (e p z) = 1 ∧ ∀ (v : Vecs y D.p) (w : Vecs y D.q) (hp : D.mult τ = D.p) (hq : D.mult (ComplexEmbedding.conjugate τ) = D.q), (∀ i, (v i).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u τ (i.cast hp.symm)) → (∀ j, (w j).left = spMap (Formalism.L2.Pj.dualMap ψ) ≫ z.u (ComplexEmbedding.conjugate τ) (j.cast hq.symm)) → ψ (s p z) = φ F y v w) := by
  intro E _ _ _ H D l Xo c U τ O _ β Y Z φ hτ hU hl hf
  have hp : D.mult τ = D.p := by rw [Datum.mult, if_pos hτ]
  have hq : D.mult (ComplexEmbedding.conjugate τ) = D.q := conj_mult hτ
  have red : ∀ p : Formalism.L2.Pj.TRing c.F, IsReduced p.R := fun p => (Ideal.isRadical_iff_quotient_reduced _).1 p.rad
  have hex := fun (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) =>
    pointRule (Z := Z) (φ := φ) hτ hU hl hf hp hq p z
  choose s e hse using hex

  have C := fun (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) (F : Type) [Field F] (ψ : p.R →+* F) =>
    hse p z F ψ (fpt z ψ) (fpt_under z ψ) (fpt_snd z ψ)
  have FS : ∀ (p : Formalism.L2.Pj.TRing c.F) (z : Formalism.L2.Pj.FrPt Xo c p.R) (F : Type) [Field F] (ψ : p.R →+* F),
      Set.range (fpt z ψ) ⊆ U → ψ (s p z) ≠ 0 := fun p z F _ ψ h => by
    obtain ⟨v, w, ev, ew, hfr⟩ := GlobalTheory.T.frame_point_vectors E H D l Xo c τ p.R z F ψ (fpt z ψ) hp hq (fpt_under z ψ) (fpt_snd z ψ)
    rw [((C p z F ψ).2 h).2 v w hp hq ev ew]
    exact hl.ne F _ _ v w (hfr U h)
  have zero : ∀ (p : Formalism.L2.Pj.TRing c.F) (x : p.R), (∀ (F : Type) [Field F] (ψ : p.R →+* F), ψ x = 0) → x = 0 :=
    fun p x h => by
      haveI := red p
      exact eq_zero_of_fields x h
  have hee : ∀ p z, e p z * e p z = e p z := fun p z => sub_eq_zero.1 (zero p _ fun F _ ψ => by
    rw [map_sub, map_mul]
    by_cases hr : Set.range (fpt z ψ) ⊆ U
    · rw [((C p z F ψ).2 hr).1]; simp
    · rw [((C p z F ψ).1 hr).1]; simp)
  have hsE : ∀ p z, s p z * e p z = s p z := fun p z => sub_eq_zero.1 (zero p _ fun F _ ψ => by
    rw [map_sub, map_mul]
    by_cases hr : Set.range (fpt z ψ) ⊆ U
    · rw [((C p z F ψ).2 hr).1]; simp
    · rw [((C p z F ψ).1 hr).2]; simp)
  have hunit : ∀ p z, IsUnit (s p z + 1 - e p z) := fun p z => by
    by_contra hn
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    haveI := hm.isPrime
    let ψ : p.R →+* m.ResidueField := algebraMap p.R m.ResidueField
    have h0 : ψ (s p z + 1 - e p z) = 0 := by
      have : s p z + 1 - e p z ∈ RingHom.ker ψ := by
        show _ ∈ RingHom.ker (algebraMap p.R m.ResidueField)
        rwa [Ideal.ker_algebraMap_residueField]
      exact this
    rw [map_sub, map_add, map_one] at h0
    by_cases hr : Set.range (fpt z ψ) ⊆ U
    · rw [((C p z _ ψ).2 hr).1] at h0
      exact FS p z _ ψ hr (by simpa using h0)
    · rw [((C p z _ ψ).1 hr).1, ((C p z _ ψ).1 hr).2] at h0
      simp at h0
  let s' : Formalism.L2.Pj.Rul Xo c := fun p z => e p z * Ring.inverse (s p z + 1 - e p z)
  have hss : ∀ p z, s p z * s' p z = e p z := fun p z => by
    have h1 := Ring.mul_inverse_cancel _ (hunit p z)
    have h2 := hee p z
    have h3 := hsE p z
    show s p z * (e p z * Ring.inverse (s p z + 1 - e p z)) = e p z
    set i := Ring.inverse (s p z + 1 - e p z)
    linear_combination (e p z) * h1 + i * h2
  have hs'E : ∀ p z, s' p z * e p z = s' p z := fun p z => by
    show e p z * _ * e p z = e p z * _
    linear_combination (Ring.inverse (s p z + 1 - e p z)) * hee p z

  have hnat : ∀ (p q : Formalism.L2.Pj.TRing c.F) (f : p.R →ₐ[c.F] q.R) (y : Formalism.L2.Pj.FrPt Xo c p.R)
      (z : Formalism.L2.Pj.FrPt Xo c q.R), Formalism.L2.Pj.FrMap f y z → e q z = f (e p y) ∧ s q z = f (s p y) := fun p q f y z h => by
    have key : ∀ (F : Type) [Field F] (ψ : q.R →+* F), ψ (e q z) = ψ (f (e p y)) ∧ ψ (s q z) = ψ (f (s p y)) := by
      intro F _ ψ
      let ψ' : p.R →+* F := ψ.comp f.toRingHom
      have h1 : under (fpt z ψ) = spMap ψ' ≫ y.x := by
        rw [fpt_under, h.1, ← Category.assoc, ← spMap_comp']
      have h2 : fpt z ψ ≫ pullback.snd _ _ = spMap (ψ'.comp (algebraMap c.F p.R)) := by
        rw [fpt_snd]
        congr 1
        ext a
        simp [ψ']
      have D2 := hse p y F ψ' (fpt z ψ) h1 h2
      have D1 := C q z F ψ
      have e1 : ∀ x : p.R, ψ (f x) = ψ' x := fun _ => rfl
      rw [e1, e1]
      by_cases hr : Set.range (fpt z ψ) ⊆ U
      · obtain ⟨v, w, ev, ew, -⟩ := GlobalTheory.T.frame_point_vectors E H D l Xo c τ q.R z F ψ (fpt z ψ) hp hq (fpt_under z ψ) (fpt_snd z ψ)
        refine ⟨by rw [(D1.2 hr).1, (D2.2 hr).1], ?_⟩
        rw [(D1.2 hr).2 v w hp hq ev ew, (D2.2 hr).2 v w hp hq (fun i => ?_) (fun j => ?_)]
        · rw [ev i, h.2.1, ← Category.assoc, dualMap_spMap_comp]
        · rw [ew j, h.2.1, ← Category.assoc, dualMap_spMap_comp]
      · rw [(D1.1 hr).1, (D1.1 hr).2, (D2.1 hr).1, (D2.1 hr).2]
        exact ⟨rfl, rfl⟩
    exact ⟨sub_eq_zero.1 (zero q _ fun F _ ψ => by rw [map_sub, (key F ψ).1, sub_self]),
      sub_eq_zero.1 (zero q _ fun F _ ψ => by rw [map_sub, (key F ψ).2, sub_self])⟩
  have hnat' : ∀ (p q : Formalism.L2.Pj.TRing c.F) (f : p.R →ₐ[c.F] q.R) (y : Formalism.L2.Pj.FrPt Xo c p.R)
      (z : Formalism.L2.Pj.FrPt Xo c q.R), Formalism.L2.Pj.FrMap f y z → s' q z = f (s' p y) := fun p q f y z h => by
    obtain ⟨h1, h2⟩ := hnat p q f y z h
    have h3 := hss q z
    have h4 := congrArg f (hss p y)
    have h5 := hs'E q z
    have h6 := congrArg f (hs'E p y)
    rw [map_mul] at h4 h6
    rw [← h2] at h4
    rw [← h1] at h4 h6
    linear_combination (f (s' p y)) * h3 - (s' q z) * h4 - h5 + h6
  have hwt : ∀ (p : Formalism.L2.Pj.TRing c.F) (t : Formalism.L2.Pj.Ix D → (p.R)ˣ) (y y' : Formalism.L2.Pj.FrPt Xo c p.R),
      Formalism.L2.Pj.FrBor t y y' → e p y' = e p y ∧
        s p y' * Formalism.L2.Pj.wchar (detE D τ) t = s p y * Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t := fun p t y y' h => by
    have key : ∀ (F : Type) [Field F] (ψ : p.R →+* F), ψ (e p y') = ψ (e p y) ∧
        ψ (s p y' * Formalism.L2.Pj.wchar (detE D τ) t) = ψ (s p y * Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t) := by
      intro F _ ψ
      have h1 : under (fpt y ψ) = spMap ψ ≫ y'.x := by rw [fpt_under, h.1]
      have D2 := hse p y' F ψ (fpt y ψ) h1 (fpt_snd y ψ)
      have D1 := C p y F ψ
      rw [map_mul, map_mul]
      by_cases hr : Set.range (fpt y ψ) ⊆ U
      · obtain ⟨v, w, ev, ew, hfr⟩ := GlobalTheory.T.frame_point_vectors E H D l Xo c τ p.R y F ψ (fpt y ψ) hp hq (fpt_under y ψ) (fpt_snd y ψ)
        obtain ⟨v', w', ev', ew', hfr'⟩ := GlobalTheory.T.frame_point_vectors E H D l Xo c τ p.R y' F ψ (fpt y ψ) hp hq h1 (fpt_snd y ψ)
        obtain ⟨A, B, hA, hB, dA, dB⟩ := GlobalTheory.T.frame_borel_change_vectors E H D l Xo c τ p.R t y y' h F ψ (fpt y ψ) hp hq v v' w w' (fpt_under y ψ) ev ew ev' ew'
        refine ⟨by rw [(D1.2 hr).1, (D2.2 hr).1], ?_⟩
        rw [(D1.2 hr).2 v w hp hq ev ew, (D2.2 hr).2 v' w' hp hq ev' ew', wchar_detE τ hp, wchar_detE _ hq, map_prod, map_prod,
          ← dA, ← dB]
        exact hl.chg F _ _ v w v' w' A B (hfr U hr) (hfr' U hr) hA hB
      · rw [(D1.1 hr).1, (D1.1 hr).2, (D2.1 hr).1, (D2.1 hr).2]
        simp
    have k1 : e p y' - e p y = 0 := zero p _ fun F _ ψ => by rw [map_sub, (key F ψ).1, sub_self]
    have k2 : s p y' * Formalism.L2.Pj.wchar (detE D τ) t - s p y * Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t = 0 :=
      zero p _ fun F _ ψ => by
        have := (key F ψ).2
        exact (map_sub ψ _ _).trans (sub_eq_zero.2 this)
    exact ⟨sub_eq_zero.1 k1, sub_eq_zero.1 k2⟩
  have hwt' : ∀ (p : Formalism.L2.Pj.TRing c.F) (t : Formalism.L2.Pj.Ix D → (p.R)ˣ) (y y' : Formalism.L2.Pj.FrPt Xo c p.R),
      Formalism.L2.Pj.FrBor t y y' →
        s' p y' * Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t = s' p y * Formalism.L2.Pj.wchar (detE D τ) t := fun p t y y' h => by
    obtain ⟨h1, h2⟩ := hwt p t y y' h
    have h3 := hss p y
    have h4 := hss p y'
    have h5 := hs'E p y
    have h6 := hs'E p y'
    rw [h1] at h4 h6
    set W := Formalism.L2.Pj.wchar (detE D τ) t
    set W' := Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t
    linear_combination (-(s' p y' * W')) * h3 + (s' p y * W) * h4 + (-(s' p y') * s' p y) * h2 - (W') * h6 + W * h5
  have hunitW : ∀ (p : Formalism.L2.Pj.TRing c.F) (t : Formalism.L2.Pj.Ix D → (p.R)ˣ) (b : Formalism.L2.Pj.Ix D → ℕ),
      IsUnit (Formalism.L2.Pj.wchar b t) := fun p t b => IsUnit.prod_univ_iff.2 fun i => (t i).isUnit.pow _
  refine ⟨s, s', e, ⟨fun p q f y z h => (hnat p q f y z h).1, fun p t y y' h => ?_⟩, funext fun p => funext fun z => hss p z,
    funext fun p => funext fun z => hsE p z, funext fun p => funext fun z => hs'E p z, ?_, fun p z F _ ψ y h1 h2 => ?_⟩
  · have h0 : Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D 0 0) t = 1 := Finset.prod_eq_one fun i _ => by cases i <;> simp [Formalism.L2.Pj.ex]
    rw [h0, _root_.one_mul]
    exact (hwt p t y y' h).1
  · intro a a' n f ha
    have hE : Formalism.L2.Pj.ex D a' n + detE D τ = Formalism.L2.Pj.ex D a n + detE D (ComplexEmbedding.conjugate τ) := by
      classical
      funext i
      rcases i with _ | ⟨σ, i⟩
      · simp [Formalism.L2.Pj.ex, detE]
      · have := ha (σ, i) i.2
        simp only [Pi.add_apply, Formalism.L2.Pj.ex, detE]
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply] at this
        split_ifs at this ⊢ <;> omega
    have hC : ∀ (p : Formalism.L2.Pj.TRing c.F) (t : Formalism.L2.Pj.Ix D → (p.R)ˣ),
        Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a' n) t * Formalism.L2.Pj.wchar (detE D τ) t =
          Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a n) t * Formalism.L2.Pj.wchar (detE D (ComplexEmbedding.conjugate τ)) t := fun p t => by
      rw [← wchar_add', ← wchar_add', hE]
    refine ⟨fun hf => ⟨fun p q g y z h => ?_, fun p t y y' h => ?_⟩, fun hf => ⟨fun p q g y z h => ?_, fun p t y y' h => ?_⟩⟩
    · show f q z * s q z = g (f p y * s p y)
      rw [hf.1 p q g y z h, (hnat p q g y z h).2, map_mul]
    · show f p y' * s p y' = Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a' n) t * (f p y * s p y)
      have h1 := hf.2 p t y y' h
      have h2 := (hwt p t y y' h).2
      have h3 := hC p t
      refine (hunitW p t (detE D τ)).mul_left_cancel ?_
      rw [h1]
      linear_combination (Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a n) t * f p y) * h2 - (f p y * s p y) * h3
    · show f q z * s' q z = g (f p y * s' p y)
      have a1 : f q z = g (f p y) := hf.1 p q g y z h
      have a2 := hnat' p q g y z h
      exact (congrArg₂ (· * ·) a1 a2).trans (map_mul g _ _).symm
    · show f p y' * s' p y' = Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a n) t * (f p y * s' p y)
      have h1 := hf.2 p t y y' h
      have h2 := hwt' p t y y' h
      have h3 := hC p t
      refine (hunitW p t (detE D (ComplexEmbedding.conjugate τ))).mul_left_cancel ?_
      rw [h1]
      linear_combination (Formalism.L2.Pj.wchar (Formalism.L2.Pj.ex D a' n) t * f p y) * h2 + (f p y * s' p y) * h3
  · have D1 := hse p z F ψ y h1 h2
    exact ⟨fun hr => (D1.1 hr).1, D1.2⟩
end GlobalTheory.CompanionTheory.Ar.Flat
