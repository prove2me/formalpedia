-- Prove2me | solution 1 for GlobalTheory.LTTateC.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:54.141529+00:00
-- url     : https://prove2.me/submissions/51aaf3fd-6179-4c70-b514-e12a0227c8ea

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_7d.hex_48.Thm_GlobalTheory_LTTateC_exists_ringEquiv_Kw
import Theorems.hex_11.hex_44.Thm_GlobalTheory_LTTateC_mem_integer_iff
import Theorems.hex_f7.hex_15.Thm_GlobalTheory_LTTateC_exists_ringEquiv_OL
import Theorems.hex_b9.hex_d8.Thm_GlobalTheory_LTTateC_isUnit_integer_iff
import Theorems.hex_c9.hex_fa.Thm_GlobalTheory_LTTateC_irreducible_iff
import Theorems.hex_16.hex_2d.Thm_P2M_GlobalTheory_LTTateC_hasSum__O_a3b85c698c06
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e3.hex_9d.Thm_GlobalTheory_LTExt_exists_lubinTate_char
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_PY_LTInh_exists_emb
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_7e.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_emb_1690c8e74711
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_32.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Prism GlobalTheory.LTTilt GroundTheory.LocalField.FormalGroup Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.LTTateC
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O),
    GlobalTheory.Pst.Induces Bw → ∀ (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
    (∃ j : w.adicCompletion E →+* Om l, Continuous j ∧
      ∀ x : E, j (algebraMap E (w.adicCompletion E) x) = Bw.j (algebraMap E Ω x)) ∧
    ∀ j : w.adicCompletion E →+* Om l, Continuous j →
      (∀ x : E, j (algebraMap E (w.adicCompletion E) x) = Bw.j (algebraMap E Ω x)) →
      (∀ π : ↥(OL Bw.Kw), Irreducible π →
        ∃ π' : (w.adicCompletion E)ˣ, IsUnifAt w π' ∧ j π' = ((π : ↥Bw.Kw.1) : Om l)) ∧
      (∀ π' : (w.adicCompletion E)ˣ, IsUnifAt w π' →
        ∃ π : ↥(OL Bw.Kw), Irreducible π ∧ j π' = ((π : ↥Bw.Kw.1) : Om l)) ∧
      ∀ (π : ↥(OL Bw.Kw)) (hπ : Irreducible π) (π' : (w.adicCompletion E)ˣ), j π' = ((π : ↥Bw.Kw.1) : Om l) →
        (∃ c : ↥(Dec (F := E) A) →* (w.adicCompletion E)ˣ,
          Continuous (fun g => ((c g : (w.adicCompletion E)ˣ) : w.adicCompletion E)) ∧
          ∀ σ : Weil h, c ⟨σ, Weil_le_Dec h σ.2⟩ = a σ * π' ^ deg σ) ∧
        ∀ c : ↥(Dec (F := E) A) →* (w.adicCompletion E)ˣ,
          Continuous (fun g => ((c g : (w.adicCompletion E)ˣ) : w.adicCompletion E)) →
          (∀ σ : Weil h, c ⟨σ, Weil_le_Dec h σ.2⟩ = a σ * π' ^ deg σ) →
          ∀ g : ↥(GK Bw.Kw),
            (∃ u : ↥(OL Bw.Kw), IsUnit u ∧ ((u : ↥Bw.Kw.1) : Om l) = j (c (Bw.e.symm g) : (w.adicCompletion E)ˣ)) ∧
            ∀ u : ↥(OL Bw.Kw), ((u : ↥Bw.Kw.1) : Om l) = j (c (Bw.e.symm g) : (w.adicCompletion E)ˣ) →
            ∀ (F : PowerSeries ↥(OL Bw.Kw)) (hF : IsLubinTateSeries π F) (v : ℕ → OC l),
              (∀ n, HasSum (fun i => ((intToOC Bw.Kw (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l]))
                (v n : ℂ_[l])) → v 0 = 0 →
              ∀ n, HasSum (fun i => ((intToOC Bw.Kw
                (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries) * v n ^ i : OC l) : ℂ_[l]))
                ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l]) := by
  intro E Ω _ _ _ _ _ l _ w A h O _ _ _ Bw hB a ha
  refine ⟨?_, fun j hj hjE => ?_⟩
  · obtain ⟨j, hj⟩ := GlobalTheory.PY.LTInh.exists_emb Bw h hB (AlgHom.id ℚ_[l] ↥Bw.Kw.1)
    exact ⟨j.1, j.2, hj⟩
  obtain ⟨k, hk⟩ := exists_ringEquiv_Kw Bw j hj hjE
  obtain ⟨e, he⟩ := exists_ringEquiv_OL j hj k hk
  have hje : ∀ y : ↥(OL Bw.Kw), j (e.symm y : w.adicCompletion E) = ((y : ↥Bw.Kw.1) : Om l) := fun y => by
    rw [← hk, ← he, e.apply_symm_apply]
  have hunif : ∀ (π : ↥(OL Bw.Kw)), Irreducible π →
      Valued.v (e.symm π : w.adicCompletion E) = WithZero.exp (-1 : ℤ) := fun π hπ =>
    (irreducible_iff _).1 ((MulEquiv.irreducible_iff e.symm).2 hπ)
  refine ⟨fun π hπ => ?_, fun π' hπ' => ?_, fun π hπ π' hππ => ?_⟩
  · have h0 : (e.symm π : w.adicCompletion E) ≠ 0 := fun h0 => by
      have := hunif π hπ
      rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    exact ⟨Units.mk0 _ h0, hunif π hπ, hje π⟩
  · have hv : Valued.v (π' : w.adicCompletion E) = WithZero.exp (-1 : ℤ) := hπ'
    let p : 𝒪[w.adicCompletion E] := ⟨π', (mem_integer_iff _).2 (by
      rw [hv, ← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)⟩
    refine ⟨e p, (MulEquiv.irreducible_iff e).2 ((irreducible_iff p).2 hv), ?_⟩
    rw [he, hk]
  have hπe : (e.symm π : w.adicCompletion E) = π' := j.injective ((hje π).trans hππ.symm)
  have hπ' : IsUnifAt w π' := by
    show Valued.v (π' : w.adicCompletion E) = _
    rw [← hπe]
    exact hunif π hπ
  obtain ⟨c₀, hc₀, hc₀W, hc₀u, huniq⟩ := GlobalTheory.LTExt.exists_lubinTate_char E Ω w A h a ha π' hπ'
  refine ⟨⟨c₀, hc₀, hc₀W⟩, fun c hc hcW g => ⟨?_, fun u hu F hF v hS h0 n => ?_⟩⟩
  · obtain rfl := huniq c hc hcW
    have hv : Valued.v ((c (Bw.e.symm g) : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := hc₀u _
    let p : 𝒪[w.adicCompletion E] := ⟨_, (mem_integer_iff _).2 hv.le⟩
    refine ⟨e p, ((isUnit_integer_iff p).2 hv).map e, ?_⟩
    rw [he, hk]
  · refine hasSum_σO h Bw hB a ha k (fun x => by rw [hk, hjE]) e he hπ c hc (fun σ => ?_) hF hS h0 g u
      (j.injective ((hje u).trans hu)) n
    rw [hcW, hπe, Units.val_mul, Units.val_zpow_eq_zpow_val]
end GlobalTheory.LTTateC
