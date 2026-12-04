-- Prove2me | solution 1 for GlobalTheory.KaLift.exists_kaVal_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:14.697799+00:00
-- url     : https://prove2.me/submissions/ffb94ded-c651-4c4b-ba10-debc108dbd03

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
import Theorems.hex_b7.hex_4f.Thm_GlobalTheory_KaLift_epi_spMap
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_KaLift_exists_finset_descend
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_KaLift_eq_of_apply_eq
import Theorems.hex_c2.hex_ed.Thm_GlobalTheory_KaLift_apply_closedPoint_eq
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_55.hex_9b.Thm_GlobalTheory_KaLift_exists_torsion_lift
import Theorems.hex_6f.hex_c6.Thm_GlobalTheory_KaLift_etZ_descend
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_80.Thm_GlobalTheory_T_exists_invariant_of_split_zeros_torsion
import Theorems.hex_d1.hex_f0.Thm_GlobalTheory_T_exists_transversal_zeros_of_residue_zeros_of_isAdicComplete
import Theorems.hex_19.hex_64.Thm_GlobalTheory_exists_complete_discreteValuationRing_with_residues
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
namespace GlobalTheory.KaLift
theorem _root_.solution : Out.Laws → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [IsAlgClosed Ω] (r : O →+* Ω) (x : KeyIn O) (xk : KeyIn Ω) φ w (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (d : ℕ) (hg : xk.P.g = x.P.g) (s : Fin x.P.g → RR x n) (sk : Fin xk.P.g → RR xk n) (zk : Fin d → Pt xk) (chk : Fin d → xk.P.L.ι), RingHom.ker r = IsLocalRing.maximalIdeal O → admitted x.P.g n l l' al → IsUnit ((degProd x.P.g n l l' : ℕ) : O) → KeyVia xk x r φ w → (∀ i, SecVia xk x φ w (sk i) (s (i.cast hg))) → EtZ xk sk zk chk → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (j : O →+* O') (r' : O' →+* Ω) (x' : KeyIn O') (φ' : _) (w' : _) (hg' : x'.P.g = x.P.g) (s' : Fin x'.P.g → RR x' n) (u : O'ˣ), Function.Injective j ∧ IsLocalHom j ∧ r'.comp j = r ∧ KeyVia x' x j φ' w' ∧ (∀ i, SecVia x' x φ' w' (s' i) (s (i.cast hg'))) ∧ KaVal x' n l l' al s' u := by
  intro laws O _ _ _ Ω _ _ r x xk φ w n l l' al d hg s sk zk chk hker hadm hN H hs E
  classical
  haveI := x.P.isAb.smooth
  haveI : LocallyOfFiniteType x.P.A.hom := inferInstance
  have hNΩ : ((degProd x.P.g n l l' : ℕ) : Ω) ≠ 0 := by
    have := (hN.map r).ne_zero
    rwa [map_natCast] at this
  have hN1 : 1 ≤ degProd x.P.g n l l' := Nat.pos_of_ne_zero fun h => hNΩ (by rw [h, Nat.cast_zero])
  obtain ⟨-, -, -, het, hcard⟩ := laws.mulN (Sp O) x.P _ hN1
  haveI := het (by
    have := hN.map (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom
    rwa [map_natCast] at this)
  have hc := hcard Ω (spMap r) hNΩ
  haveI := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ (Nat.one_le_iff_ne_zero.1 hN1)))
  let e := (Finite.equivFinOfCardEq hc).symm
  have hp : IsPullback φ xk.P.A.hom x.P.A.hom (spMap r) := H.choose_spec.choose_spec.choose_spec.1.1
  choose S₁ hS₁ using fun a => exists_finset_descend x.P.A.hom r ((zk a).left ≫ φ) (by
    rw [Category.assoc, hp.w, ← Category.assoc, Over.w]
    exact Category.id_comp _)
  choose S₂ hS₂ using fun b => exists_finset_descend x.P.A.hom r (e b).1.left (Over.w (e b).1)
  obtain ⟨O', _, _, _, j, r', hcomp, hj, hloc, hrj, hker', hS⟩ :=
    exists_complete_discreteValuationRing_with_residues O Ω r
      (Finset.univ.biUnion S₁ ∪ Finset.univ.biUnion S₂) hker
  let σ : IsLocalRing.ResidueField O' →+* Ω :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal O') r' fun a ha => by rwa [← hker'] at ha
  have hσ : σ.comp (IsLocalRing.residue O') = r' := RingHom.ext fun _ => rfl
  have ht : σ.comp ((IsLocalRing.residue O').comp j) = r := by rw [← RingHom.comp_assoc, hσ, hrj]
  have hS' : ∀ a ∈ Finset.univ.biUnion S₁ ∪ Finset.univ.biUnion S₂, a ∈ Set.range σ := fun a ha => by
    obtain ⟨b, rfl⟩ := hS a ha
    exact ⟨IsLocalRing.residue O' b, rfl⟩
  choose q₁ hq₁ hq₁' using fun a => hS₁ a _ σ _ ht fun c hc =>
    hS' c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hc⟩))
  choose q₂ hq₂ hq₂' using fun a => hS₂ a _ σ _ ht fun c hc =>
    hS' c (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hc⟩))
  obtain ⟨x', hx'⟩ := KeyPow.keyIn_baseChange laws.polBaseChange O O' x j
  obtain ⟨φ', w', H'⟩ := (KeyVia.main _ _ x x' j).1.1 hx'
  have hg' : x'.P.g = x.P.g := H'.choose_spec.choose
  choose s' hs' using fun i : Fin x'.P.g => (((KeyVia.main _ _ x x' j).2 φ' w' H').1 n (s (i.cast hg'))).exists
  obtain ⟨y, hy⟩ := KeyPow.keyIn_baseChange laws.polBaseChange O' _ x' (IsLocalRing.residue O')
  obtain ⟨φ₂, w₂, H₂⟩ := (KeyVia.main _ _ x' y _).1.1 hy
  have hg₂ : y.P.g = x'.P.g := H₂.choose_spec.choose
  choose s₂ hs₂ using fun i : Fin y.P.g => (((KeyVia.main _ _ x' y _).2 φ₂ w₂ H₂).1 n (s' (i.cast hg₂))).exists
  obtain ⟨φ₁, w₁, H₁, hφ₁, sec₁⟩ := keyVia_cancel (f' := r') H' (hrj.symm ▸ H)
  obtain ⟨φ₃, w₃, H₃, hφ₃, sec₃⟩ := keyVia_cancel (f' := σ) H₂ (hσ.symm ▸ H₁)
  have hg₃ : y.P.g = xk.P.g := (hg₂.trans hg').trans hg.symm
  have hG' : IsGrpPullback x'.P.A x.P.A (spMap j) φ' := H'.choose_spec.choose_spec.choose_spec.1
  have hp₂ : IsPullback φ₂ y.P.A.hom x'.P.A.hom (spMap (IsLocalRing.residue O')) :=
    H₂.choose_spec.choose_spec.choose_spec.1.1
  have hp₃ : IsPullback φ₃ xk.P.A.hom y.P.A.hom (spMap σ) := H₃.choose_spec.choose_spec.choose_spec.1.1
  have hp₄ := hp₂.paste_horiz hG'.1
  have hw : ∀ a, q₁ a ≫ x.P.A.hom = 𝟙 _ ≫ spMap (IsLocalRing.residue O') ≫ spMap j := fun a => by
    rw [hq₁', spMap_comp, Category.id_comp]
  let z : Fin d → Pt y := fun a => Over.homMk (hp₄.lift (q₁ a) (𝟙 _) (hw a)) (hp₄.lift_snd _ _ _)
  have hz : ∀ a, (zk a).left ≫ φ₃ = spMap σ ≫ (z a).left := fun a => by
    refine hp₄.hom_ext ?_ ?_
    · have e₁ : (z a).left ≫ φ₂ ≫ φ' = q₁ a := hp₄.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, e₁, hq₁, ← Category.assoc φ₃, hφ₃, hφ₁]
    · have e₁ : (z a).left ≫ y.P.A.hom = 𝟙 _ := Over.w _
      have e₂ : (zk a).left ≫ xk.P.A.hom = 𝟙 _ := Over.w _
      rw [Category.assoc, Category.assoc, e₁, hp₃.w, ← Category.assoc, e₂]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨ch₂, E₂⟩ := etZ_descend hg₃ (s := s₂) z H₃
    (fun i => sec₃ n _ _ _ (hs₂ i) (sec₁ n _ _ _ (hs' (i.cast hg₂)) (hs (i.cast hg₃)))) hz E
  obtain ⟨z', ch', E'⟩ := GlobalTheory.T.exists_transversal_zeros_of_residue_zeros_of_isAdicComplete O' x' y φ₂ w₂ n d hg₂ s' s₂ z ch₂ H₂ hs₂ E₂
  haveI := epi_spMap σ
  have htor : ∀ b, q₂ b ≫ (Out.mulA x.P.A (degProd x.P.g n l l')).left =
      spMap (IsLocalRing.residue O') ≫ spMap j ≫ eSec x.P.A := fun b => by
    have e₁ : (e b).1 ≫ Out.mulA x.P.A (degProd x.P.g n l l') = 1 := by
      rw [Out.mulA, MonObj.comp_pow, Category.comp_id, (e b).2]
    rw [← cancel_epi (spMap σ), ← Category.assoc, hq₂, ← Category.assoc, ← Category.assoc, ← spMap_comp, ← spMap_comp,
      hσ, hrj]
    exact congrArg CommaMorphism.left e₁
  choose ξ hξ hξ' using fun b => exists_torsion_lift hG' H'.choose (degProd x.P.g n l l') (q₂ b) (htor b)
  have hdist : ∀ b b', b ≠ b' → ∀ p : Sp O', (ξ b).left p ≠ (ξ b').left p := fun b b' hb p hp' => hb (by
    haveI := x'.P.isAb.proper
    have e₁ := apply_closedPoint_eq x'.P.A.hom (ξ b).left (ξ b').left (Over.w _) (Over.w _) p hp'
    have e₂ : spMap (IsLocalRing.residue O') (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint O' :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue O')
    have e₃ : ∀ c, (spMap (IsLocalRing.residue O') ≫ (ξ c).left) ≫ x'.P.A.hom = spMap (IsLocalRing.residue O') :=
      fun c => (Category.assoc _ _ _).trans ((congrArg (spMap (IsLocalRing.residue O') ≫ ·) (Over.w (ξ c))).trans
        (Category.comp_id _))
    have e₄ := eq_of_apply_eq x'.P.A.hom _ IsLocalRing.residue_surjective _ _ (e₃ b) (e₃ b')
      ((congrArg (ξ b).left e₂).trans (e₁.trans (congrArg (ξ b').left e₂).symm))
    have e₅ : q₂ b = q₂ b' := by rw [← hξ' b, ← hξ' b', ← Category.assoc, e₄, Category.assoc]
    refine e.injective (Subtype.ext (Over.OverMorphism.ext ?_))
    rw [← hq₂ b, ← hq₂ b', e₅])
  have hcast : degProd x'.P.g n l l' ^ (2 * x'.P.g) = degProd x.P.g n l l' ^ (2 * x.P.g) := by rw [hg']
  obtain ⟨u, hu⟩ := GlobalTheory.T.exists_invariant_of_split_zeros_torsion laws O' x' n l l' al d s' z' ch' (fun b => ξ (b.cast hcast)) (hg'.symm ▸ hadm)
    (by
      have := hN.map j
      rwa [map_natCast, ← hg'] at this) E' (fun b => (congrArg (fun g => _ ^ degProd g n l l') hg').trans (hξ _))
    (fun b b' hb => hdist _ _ fun h => hb (Fin.cast_injective hcast h))
  exact ⟨O', _, ‹_›, ‹_›, j, r', x', φ', w', hg', s', u, hj, hloc, hrj, H', hs', hu⟩
end GlobalTheory.KaLift
