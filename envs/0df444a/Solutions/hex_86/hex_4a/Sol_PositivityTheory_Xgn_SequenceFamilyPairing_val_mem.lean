-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceFamilyPairing.val_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:25:55.587151+00:00
-- url     : https://prove2.me/submissions/e5cc8de4-adf5-4c07-82fd-b170c6264364

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompat
import Definitions.hex_91.hex_80.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionAtPoint
import Definitions.hex_1e.hex_a7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyPairing
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_BT_HTBaseChange_dualMap_comp
import Theorems.hex_81.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_dualMap_comp
import Theorems.hex_4c.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_lieBC
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_dualMap_comp
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceFamilyPairing
namespace PositivityTheory.Xgn.SequenceFamilyPairing
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom)
    {Ω R B T : Type} [Field Ω] [CommRing R] [CommRing B] [CommRing T]
    (ξ : Spec (CommRingCat.of Ω) ⟶ X) (x : Spec (CommRingCat.of R) ⟶ X) (t : Spec (CommRingCat.of T) ⟶ X)
    (φ : R →+* Ω) (ψ : R →+* B) (k : B →+* Ω) (s : T →+* B) (g : T →+* Ω)
    (hk : k.comp ψ = φ) (hs : k.comp s = g)
    (hx : Spec.map (CommRingCat.ofHom φ) ≫ x = ξ)
    (ht : Spec.map (CommRingCat.ofHom ψ) ≫ x = Spec.map (CommRingCat.ofHom s) ≫ t)
    {L Li : Type} [AddCommGroup L] [Module R L] [AddCommGroup Li] [Module Ω Li]
    (M₀ : LieModel G x L) (M : LieModel G ξ Li) (j₀ : L → Li)
    (hj₀ : ∀ v, (M.pt (j₀ v)).left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ (M₀.pt v).left)
    (u₀ : Module.Dual R L) (u : Module.Dual Ω Li) (hu : ∀ v, u (j₀ v) = φ (u₀ v))
    (e : Li) (v : epsAt t ⟶ G) (hv : IsTanAt G t v)
    (he : (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap g)) ≫ v.left) : u e ∈ k.range := by
  obtain ⟨L', _, _, ⟨M'⟩⟩ := lieModel_exists X G B (Spec.map (CommRingCat.ofHom ψ) ≫ x)
  obtain ⟨L'', _, _, ⟨M''⟩⟩ := lieModel_exists X G T t
  have hξ : ξ = Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ x := by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hk, hx]
  obtain ⟨β, hβ, -, hsp, hext⟩ := HTPull.lieBC ψ x _ rfl hsm M₀ M'
  obtain ⟨j', hj', hjs, -, -⟩ := HTPull.lieBC k _ ξ hξ hsm M' M
  obtain ⟨j₂, hj₂, -, -, -⟩ := HTPull.lieBC s t _ ht hsm M'' M'
  obtain ⟨u', hu'⟩ := hext u₀
  have hjj : ∀ l, j' (β l) = j₀ l := fun l => M.inj (Over.OverMorphism.ext (by
    rw [hj', hβ, hj₀, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, HTPull.dualMap_comp, hk]))
  have hall : ∀ e' : L', u (j' e') = k (u' e') := by
    intro e'
    have he' : e' ∈ Submodule.span B (Set.range β) := by rw [hsp]; trivial
    induction he' using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l, rfl⟩ := h
      rw [hjj, hu, hu', ← hk]
      rfl
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hjs, hb]
  obtain ⟨l, rfl⟩ := M''.onto v hv
  have e1 : e = j' (j₂ l) := M.inj (Over.OverMorphism.ext (by
    rw [he, hj', hj₂, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, HTPull.dualMap_comp, hs]))
  rw [e1, hall]
  exact ⟨_, rfl⟩
end PositivityTheory.Xgn.SequenceFamilyPairing
