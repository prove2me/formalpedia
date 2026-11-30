-- Prove2me | solution 1 for GlobalTheory.KaLift.etZ_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:59:09.602927+00:00
-- url     : https://prove2.me/submissions/62d95373-6951-40ee-8230-4101882403d6

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_95.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCompleteDiscreteValuationRingWithResidues
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TransversalZerosLiftOfIsAdicCompleteStatement
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsInvariantOfSplitZerosTorsionStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_KaLift_eq_of_apply_eq
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_KaLift_mem_nonzeroLocus_of_via
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_KeyKa_EtBaseChange_fst_valT_translate
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_KeyKa_EtBaseChange_le_inf_pull
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_KeyKa_EtBaseChange_snd_map
import Theorems.hex_fb.hex_53.Thm_GlobalTheory_KeyKa_EtBaseChange_snd_pow_mul
import Theorems.hex_ae.hex_b3.Thm_GlobalTheory_KeyKa_EtBaseChange_translate_comp
import Theorems.hex_4b.hex_91.Thm_GlobalTheory_KeyKa_EtBaseChange_translate_le
import Theorems.hex_83.hex_72.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_eq
import Theorems.hex_c6.hex_49.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_spMap
import Theorems.hex_ee.hex_7c.Thm_GlobalTheory_KeyKa_EtBaseChange_valT_via
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_28.hex_8d.Thm_GlobalTheory_TorsionUnique_HasDeg_mul
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaLift
open EtBaseChange
namespace GlobalTheory.KaLift
theorem _root_.solution {R R' : Type} [Field R] [Field R'] {x : KeyIn R} {x' : KeyIn R'} {f : R →+* R'} {φ w} {n d : ℕ}
    (hg : x.P.g = x'.P.g) {s : Fin x.P.g → RR x n} {s' : Fin x'.P.g → RR x' n} (z : Fin d → Pt x)
    {z' : Fin d → Pt x'} {ch' : Fin d → x'.P.L.ι} (H : KeyVia x' x f φ w)
    (hs : ∀ i, SecVia x' x φ w (s' (i.cast hg)) (s i)) (hz' : ∀ a, (z' a).left ≫ φ = spMap f ≫ (z a).left)
    (E : EtZ x' s' z' ch') : ∃ ch, EtZ x s z ch := by
  obtain ⟨_, _, F, hp, _, _, _, hF₁, hF₂, hv⟩ := H
  obtain ⟨hch', hzero, hz₃, hz₄, hz₅⟩ := E
  have hch : ∀ a, ∃ i, ⊤ ≤ (z a).left ⁻¹ᵁ x.P.L.U i := fun a => by
    obtain ⟨i, hi⟩ := exists_chart x.P.isLB ((z a).left (IsLocalRing.closedPoint R))
    exact ⟨i, fun p _ => ((IsLocalRing.specializes_closedPoint p).map (z a).left.continuous).mem_open
      (x.P.L.U i).isOpen hi⟩
  choose ch hz₁ using hch
  have hφ : ∀ a, ⊤ ≤ ((z' a).left ≫ φ) ⁻¹ᵁ x.P.L.U (ch a) := fun a p _ => by
    rw [hz' a]
    exact hz₁ a (show spMap f p ∈ ⊤ from trivial)
  have hW := fun a => le_inf_pull (T := R') (z' a).left (ch a) (ch' a) (hφ a) (hch' a)
  let u : Fin d → R'ˣ := fun a => Units.map (valH (T := R') (z' a).left _ (hW a)).toMonoidHom (w.s (fun _ => ch a, ch' a))
  have hu : ∀ a, valT (T := R') (z' a).left ((x.P.L.pull φ).U (fun _ => ch a) ⊓ x'.P.L.U (ch' a))
      (w.s (fun _ => ch a, ch' a)).val = u a := fun a => valT_eq _ _ (hW a) _
  have hz₂ : ∀ a i, valT (T := R) (z a).left (x.P.L.U (ch a)) ((s i).f (ch a)) = 0 := fun a i => by
    have e := valT_via (T := R') (hs i) (z' a).left (ch a) (ch' a) (hφ a) (hch' a)
    rw [hzero, mul_zero] at e
    refine f.injective (Eq.trans ?_ (e.trans (map_zero f).symm))
    exact ((congrArg (fun q => valT (T := R') q (x.P.L.U (ch a)) ((s i).f (ch a))) (hz' a)).trans
      (valT_spMap f (z a).left (hz₁ a) _)).symm
  have hjac : ∀ a, jac x' s' (z' a) (ch' a) * (u a : R') ^ (x.P.g * n) = f (jac x s (z a) (ch a)) := fun a => by
    have ent : ∀ i k : Fin x.P.g, f (TrivSqZeroExt.snd (valT (T := DualNumber R) ((toUnit (epsR R) ≫ z a) * x.v k).left
        (x.P.L.U (ch a)) ((s i).f (ch a)))) = (u a : R') ^ n * TrivSqZeroExt.snd (valT (T := DualNumber R')
          ((toUnit (epsR R') ≫ z' a) * x'.v (k.cast hg)).left (x'.P.L.U (ch' a)) ((s' (i.cast hg)).f (ch' a))) :=
        fun i k => by
      have c := translate_comp hp F hF₁ (z a) (z' a) (hz' a) (x.v k) (x'.v (k.cast hg)) (hv (k.cast hg))
      have l₁ := translate_le (z a) (x.v k) (x.basis.1 _) (hz₁ a)
      have l₂ := translate_le (z' a) (x'.v (k.cast hg)) (x'.basis.1 _) (hch' a)
      have l₃ : ⊤ ≤ (((toUnit (epsR R') ≫ z' a) * x'.v (k.cast hg)).left ≫ φ) ⁻¹ᵁ x.P.L.U (ch a) := fun p _ => by
        rw [c]
        exact l₁ (show spMap F p ∈ ⊤ from trivial)
      have e := valT_via (T := DualNumber R') (hs i) _ (ch a) (ch' a) l₃ l₂
      have e₂ := (congrArg (fun q => valT (T := DualNumber R') q (x.P.L.U (ch a)) ((s i).f (ch a))) c).trans
        (valT_spMap F _ l₁ _)
      refine (snd_map f F hF₁ hF₂ _).symm.trans ((congrArg TrivSqZeroExt.snd (e₂.symm.trans e)).trans ?_)
      refine (snd_pow_mul _ _ _ ((fst_valT_translate (z' a) (x'.v _) (x'.basis.1 _) (hch' a) _).trans
        (hzero a _))).trans ?_
      exact congrArg (· ^ n * _) ((fst_valT_translate (z' a) (x'.v _) (x'.basis.1 _) (hW a) _).trans (hu a))
    unfold jac
    rw [RingHom.map_det, ← Matrix.det_submatrix_equiv_self (finCongr hg), _root_.mul_comm, _root_.mul_comm x.P.g n,
      pow_mul]
    have hc : x.P.g = Fintype.card (Fin x.P.g) := (Fintype.card_fin _).symm
    refine (congrArg (fun m => ((u a : R') ^ n) ^ m * _) hc).trans ((Matrix.det_smul _ _).symm.trans ?_)
    congr 1
    ext i k
    exact (ent i k).symm
  refine ⟨ch, hz₁, hz₂, fun a => ?_, fun a a' h p e => ?_, fun y hy => ?_⟩
  · refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have := hjac a
    rw [h0, map_zero] at this
    exact ((hz₃ a).mul ((u a).isUnit.pow _)).ne_zero this
  · have hid : spMap (RingHom.id R) = 𝟙 (Sp R) := Spec.map_id _
    obtain rfl : p = IsLocalRing.closedPoint R := Subsingleton.elim _ _
    have e₁ := eq_of_apply_eq x.P.A.hom (RingHom.id R) Function.surjective_id (z a).left (z a').left
      ((Over.w (z a)).trans hid.symm) ((Over.w (z a')).trans hid.symm) e
    have e₂ : (z' a).left = (z' a').left := hp.1.hom_ext (by rw [hz', hz', e₁]) ((Over.w _).trans (Over.w _).symm)
    exact hz₄ a a' h (IsLocalRing.closedPoint R') (by rw [e₂])
  · obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback hp.1 y (IsLocalRing.closedPoint R')
      (Subsingleton.elim (α := PrimeSpectrum R) _ _)
    subst hy'
    obtain ⟨a, p, rfl⟩ := hz₅ y' fun i h => hy (i.cast hg.symm) (mem_nonzeroLocus_of_via (hs (i.cast hg.symm)) y' h)
    exact ⟨a, spMap f p, (congrArg (fun q => q p) (hz' a)).symm⟩
end GlobalTheory.KaLift
