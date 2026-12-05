-- Prove2me | solution 1 for GlobalTheory.HL.ProdStruct.product_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:47.473752+00:00
-- url     : https://prove2.me/submissions/c50e8f1a-4d05-4ccb-a910-2d5b9b5e3ca6

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_7b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesTermsOrbitsLocalStatement
import Definitions.hex_b3.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeMassEqFinprodLocalStatement
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeUniqueTermAlmostAllPlacesStatement
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_4f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetMassLeAndFiniteStatement
import Definitions.hex_dd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTermsStatement
import Definitions.hex_e0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolumeStatement
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_60.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryNormalisesStabilStatement
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeMassEqOneOfSingleOrbitStatement
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAmplitudeSummandAtTermOrbitStatement
import Definitions.hex_64.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumProdOfLocalChoicesBijectionStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianAmplitudeMassProductStructure
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_HL_ProdStruct_orb_eq_iff
import Theorems.hex_2f.hex_a4.Thm_GlobalTheory_HL_ProdStruct_std_one
import Theorems.hex_cb.hex_06.Thm_GlobalTheory_HL_ProdStruct_term_of_LRel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_HL_FrameClose_inv_mem
import Theorems.hex_ca.hex_f5.Thm_GlobalTheory_T_amplitude_mass_eq_one_of_single_orbit
import Theorems.hex_36.hex_3c.Thm_GlobalTheory_T_coordinateLattice_unique_term_almost_all_places
import Theorems.hex_3b.hex_dd.Thm_GlobalTheory_T_globalHermitianFrames_terms_orbits_local
import Theorems.hex_13.hex_62.Thm_GlobalTheory_T_hermitianDoubleCoset_mass_le_and_finite
import Theorems.hex_0b.hex_9c.Thm_GlobalTheory_T_hermitianFrames_stabilizer_acts_on_terms
import Theorems.hex_93.hex_64.Thm_GlobalTheory_T_hermitianLattice_mass_eq_finprod_local
import Theorems.hex_15.hex_57.Thm_GlobalTheory_T_localAmplitude_summand_at_term_orbit
import Theorems.hex_7c.hex_6e.Thm_GlobalTheory_T_numberField_lattice_determined_by_local_lattices
import Theorems.hex_ac.hex_c9.Thm_GlobalTheory_T_sum_prod_of_local_choices_bijection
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
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.ProdStruct
attribute [local instance] instLf instChar0
namespace GlobalTheory.HL.ProdStruct
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig), ∀ (r k : ℕ) (G : GFrames A r k), 4 * r + 7 ≤ k → ∀ d : G.Dat, (∃ Λ₀, G.IsTerm d Λ₀) → ∀ P : ∀ p, Submodule (A.L p).O (G.S p).V → Prop, (∀ p, ∀ h ∈ (G.S p).St, ∀ Λ, (G.S p).IsTerm (d p) Λ → P p Λ → P p (h • Λ)) → {p | ∃ Λ, (G.S p).IsTerm (d p) Λ ∧ ¬ P p Λ}.Finite → G.amp d (fun Λ => ∀ p, P p (A.lat p Λ)) = ∏ᶠ p, (G.S p).amp (d p) (P p) ∧ G.mass d (fun Λ => ∀ p, P p (A.lat p Λ)) = ∏ᶠ p, (G.S p).mass (d p) (P p) ∧ {p | (G.S p).amp (d p) (P p) ≠ 1 ∨ (G.S p).mass (d p) (P p) ≠ 1}.Finite ∧ {o : Quot G.LRel | G.IsTerm d o.out}.Finite := by
  intro F E _ _ _ _ _ sig A r k G hk d hex P hPinv hPfin
  obtain ⟨Λ₀, hΛ₀⟩ := id hex
  have orb := GlobalTheory.T.globalHermitianFrames_terms_orbits_local A r k G hk d hex
  have hstd := GlobalTheory.T.coordinateLattice_unique_term_almost_all_places A r k G hk
  have hrec := GlobalTheory.T.numberField_lattice_determined_by_local_lattices A _ Λ₀ hΛ₀.1
  have hfin := (hstd.union hrec.2.2).union hPfin
  set s := hfin.toFinset with hs_def

  have KF : ∀ p, p ∉ s → ∀ Λ Λ', (G.S p).IsTerm (d p) Λ → (G.S p).IsTerm (d p) Λ' →
      (∃ h ∈ (G.S p).St, Λ' = h • Λ) ∧ (G.S p).mu Λ = 1 ∧ (G.S p).om (d p) Λ = 1 ∧ P p Λ := by
    intro p hp Λ Λ' hΛ hΛ'
    simp only [hs_def, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hp
    obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hp
    obtain ⟨_, _, hK, d₀, hW, hom, _, hall, _, hdat⟩ := hs1
    have hlat : IsLat (A.L p) (Submodule.span (A.L p).O (Set.range fun i => (Pi.single i 1 : (G.S p).V))) := by
      rw [← hs2]; exact hrec.2.1 p
    have t := std_one (A.L p) r k (G.S p) _ d₀ hlat hK ⟨(1, 1), hW⟩ hom hall hdat (d p) Λ Λ' hΛ hΛ'
    exact ⟨t.1, t.2.1, t.2.2, by by_contra hc; exact hs3 ⟨Λ, hΛ, hc⟩⟩
  have L1 : ∀ p, p ∉ s → (G.S p).amp (d p) (P p) = 1 ∧ (G.S p).mass (d p) (P p) = 1 := fun p hp =>
    GlobalTheory.T.amplitude_mass_eq_one_of_single_orbit (A.L p) r k (G.S p) (d p) (P p) ⟨_, hΛ₀.2 p⟩
      (fun Λ Λ' h1 h2 => (KF p hp Λ Λ' h1 h2).1)
      (fun Λ h1 => ⟨(KF p hp Λ Λ h1 h1).2.2.2, (KF p hp Λ Λ h1 h1).2.1, (KF p hp Λ Λ h1 h1).2.2.1⟩)
  have hmuG : ∀ Γ, G.IsTerm d Γ → G.mu Γ = ∏ p ∈ s, (G.S p).mu (A.lat p Γ) := by
    intro Γ hΓ
    rw [(GlobalTheory.T.hermitianLattice_mass_eq_finprod_local A r k G hk Γ hΓ.1).2]
    apply finprod_eq_prod_of_mulSupport_subset
    intro p hp
    by_contra hps
    exact hp (KF p hps _ _ (hΓ.2 p) (hΓ.2 p)).2.1
  have homG : ∀ Γ, G.IsTerm d Γ → G.om d Γ = ∏ p ∈ s, (G.S p).om (d p) (A.lat p Γ) := by
    intro Γ hΓ
    unfold GFrames.om
    apply finprod_eq_prod_of_mulSupport_subset
    intro p hp
    by_contra hps
    exact hp (KF p hps _ _ (hΓ.2 p) (hΓ.2 p)).2.2.1
  have hPinv' : ∀ p, ∀ Λ, ∀ h ∈ (G.S p).St,
      ((G.S p).IsTerm (d p) (h • Λ) ∧ P p (h • Λ)) ↔ ((G.S p).IsTerm (d p) Λ ∧ P p Λ) := by
    intro p Λ h hh
    constructor
    · rintro ⟨h1, h2⟩
      have e := GlobalTheory.T.hermitianFrames_stabilizer_acts_on_terms (A.L p) r k (G.S p) (d p) _ h1 h⁻¹ ((G.S p).St.inv_mem hh)
      rw [inv_smul_smul] at e
      exact ⟨e.1, by simpa using hPinv p h⁻¹ ((G.S p).St.inv_mem hh) _ h1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(GlobalTheory.T.hermitianFrames_stabilizer_acts_on_terms (A.L p) r k (G.S p) (d p) _ h1 h hh).1, hPinv p h hh Λ h1 h2⟩
  let O := fun p => MulAction.orbitRel.Quotient (G.S p).St (Submodule (A.L p).O (G.S p).V)
  let Φ : Quot G.LRel → ∀ p, O p := fun c p => Quotient.mk'' (A.lat p c.out)
  let U : ∀ p, Set (O p) := fun p => {o | (G.S p).IsTerm (d p) o.out}
  let Tq : Set (Quot G.LRel) := {c | G.IsTerm d c.out}
  let gC : ∀ p, O p → ℂ := fun p o => if (G.S p).IsTerm (d p) o.out ∧ P p o.out then
    ((G.S p).mu o.out : ℂ) * (G.S p).om (d p) o.out else 0
  let gM : ∀ p, O p → ℝ≥0∞ := fun p o => if (G.S p).IsTerm (d p) o.out ∧ P p o.out then
    ENNReal.ofReal ((G.S p).mu o.out) else 0
  have hcls : ∀ Γ, G.IsTerm d Γ → ∀ p, (G.S p).IsTerm (d p) (Quotient.mk'' (A.lat p Γ) : O p).out ∧
      gC p (Quotient.mk'' (A.lat p Γ)) = (if P p (A.lat p Γ) then
        ((G.S p).mu (A.lat p Γ) : ℂ) * (G.S p).om (d p) (A.lat p Γ) else 0) ∧
      gM p (Quotient.mk'' (A.lat p Γ)) = (if P p (A.lat p Γ) then ENNReal.ofReal ((G.S p).mu (A.lat p Γ)) else 0) := by
    intro Γ hΓ p
    have t := GlobalTheory.T.localAmplitude_summand_at_term_orbit (A.L p) r k (G.S p) (d p) (fun Λ => (G.S p).IsTerm (d p) Λ ∧ P p Λ) (hPinv' p)
      (A.lat p Γ) (hΓ.2 p) ((GlobalTheory.T.numberField_lattice_determined_by_local_lattices A _ Γ hΓ.1).2.1 p) _ rfl
    simp only [and_self_left, hΓ.2 p, true_and] at t
    exact ⟨t.1, t.2.2.1, t.2.2.2⟩
  have hUfin : ∀ p ∈ s, (U p).Finite := fun p _ => (GlobalTheory.T.hermitianDoubleCoset_mass_le_and_finite (A.L p) r k (G.S p) (by omega) (d p)).2
  have hinj : ∀ c ∈ Tq, ∀ c' ∈ Tq, (∀ p ∈ s, Φ c p = Φ c' p) → c = c' := by
    intro c hc c' hc' he
    have hc1 : G.IsTerm d c.out := hc
    have hc2 : G.IsTerm d c'.out := hc'
    have hrel : G.LRel c.out c'.out := by
      rw [orb.2.1 c.out c'.out hc1 hc2.1]
      intro p
      by_cases hp : p ∈ s
      · exact (orb_eq_iff _ _ _).1 (he p hp).symm
      · exact (KF p hp _ _ (hc1.2 p) (hc2.2 p)).1
    rw [← Quot.out_eq c, ← Quot.out_eq c']
    exact Quot.sound hrel
  have hmaps : ∀ c ∈ Tq, ∀ p ∈ s, Φ c p ∈ U p := fun c hc p _ => (hcls c.out hc p).1
  have hsurj : ∀ x : ∀ p, O p, (∀ p ∈ s, x p ∈ U p) → ∃ c ∈ Tq, ∀ p ∈ s, Φ c p = x p := by
    intro x hx
    obtain ⟨Γ, hΓ, hloc⟩ := orb.1 (fun p => if p ∈ s then (x p).out else A.lat p Λ₀) (by
      intro p
      by_cases hp : p ∈ s
      · simp only [hp, if_true]; exact hx p hp
      · simp only [hp, if_false]; exact hΛ₀.2 p)
    have hr : G.LRel Γ (Quot.mk G.LRel Γ).out :=
      orb.2.2.1.symm ((Equivalence.eqvGen_iff orb.2.2.1).1 (Quot.eqvGen_exact (Quot.out_eq _)))
    have hct : G.IsTerm d (Quot.mk G.LRel Γ).out := term_of_LRel G hk hex hΓ hr
    have hloc2 := (orb.2.1 Γ _ hΓ hct.1).1 hr
    refine ⟨Quot.mk G.LRel Γ, hct, fun p hp => ?_⟩
    obtain ⟨h1, hh1, e1⟩ := hloc2 p
    obtain ⟨h2, hh2, e2⟩ := hloc p
    simp only [hp, if_true] at e2
    show (Quotient.mk'' (A.lat p (Quot.mk G.LRel Γ).out) : O p) = x p
    rw [e1, e2, ← mul_smul, (orb_eq_iff _ _ _).2 ⟨h1 * h2, (G.S p).St.mul_mem hh1 hh2, rfl⟩, Quotient.out_eq']
  haveI : ∀ p, Nonempty (O p) := fun p => ⟨Quotient.mk'' ⊥⟩
  have T5C := GlobalTheory.T.sum_prod_of_local_choices_bijection s Φ Tq U hUfin hinj hmaps hsurj gC
  have T5M := GlobalTheory.T.sum_prod_of_local_choices_bijection s Φ Tq U hUfin hinj hmaps hsurj gM
  have hPs : ∀ Γ, G.IsTerm d Γ → ((∀ p, P p (A.lat p Γ)) ↔ ∀ p ∈ s, P p (A.lat p Γ)) := fun Γ hΓ =>
    ⟨fun h p _ => h p, fun h p => if hp : p ∈ s then h p hp else (KF p hp _ _ (hΓ.2 p) (hΓ.2 p)).2.2.2⟩
  have hsumC : G.amp d (fun Λ => ∀ p, P p (A.lat p Λ)) = ∑' c, if c ∈ Tq then ∏ p ∈ s, gC p (Φ c p) else 0 := by
    unfold GFrames.amp
    apply tsum_congr
    intro c
    by_cases hc : c ∈ Tq
    · have hc' : G.IsTerm d c.out := hc
      rw [if_pos hc, show (∏ p ∈ s, gC p (Φ c p)) = ∏ p ∈ s, (if P p (A.lat p c.out) then
          ((G.S p).mu (A.lat p c.out) : ℂ) * (G.S p).om (d p) (A.lat p c.out) else 0) from
          Finset.prod_congr rfl (fun p _ => (hcls c.out hc' p).2.1), Finset.prod_ite_zero]
      simp only [hc', true_and, hPs _ hc']
      split_ifs
      · rw [hmuG _ hc', homG _ hc', Complex.ofReal_prod, Finset.prod_mul_distrib]
      · rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1)]
  have hsumM : G.mass d (fun Λ => ∀ p, P p (A.lat p Λ)) = ∑' c, if c ∈ Tq then ∏ p ∈ s, gM p (Φ c p) else 0 := by
    unfold GFrames.mass
    apply tsum_congr
    intro c
    by_cases hc : c ∈ Tq
    · have hc' : G.IsTerm d c.out := hc
      rw [if_pos hc, show (∏ p ∈ s, gM p (Φ c p)) = ∏ p ∈ s, (if P p (A.lat p c.out) then
          ENNReal.ofReal ((G.S p).mu (A.lat p c.out)) else 0) from
          Finset.prod_congr rfl (fun p _ => (hcls c.out hc' p).2.2), Finset.prod_ite_zero]
      simp only [hc', true_and, hPs _ hc']
      split_ifs
      · rw [hmuG _ hc', ENNReal.ofReal_prod_of_nonneg]
        intro p _
        unfold Frames.mu invVol
        positivity
      · rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1)]
  have hampC : ∀ p, (G.S p).amp (d p) (P p) = ∑' o : O p, if o ∈ U p then gC p o else 0 := by
    intro p
    unfold Frames.amp
    apply tsum_congr
    intro o
    by_cases ho : (G.S p).IsTerm (d p) o.out
    · have : o ∈ U p := ho
      rw [if_pos this]
    · have : o ∉ U p := ho
      rw [if_neg this, if_neg (fun h => ho h.1)]
  have hampM : ∀ p, (G.S p).mass (d p) (P p) = ∑' o : O p, if o ∈ U p then gM p o else 0 := by
    intro p
    unfold Frames.mass
    apply tsum_congr
    intro o
    by_cases ho : (G.S p).IsTerm (d p) o.out
    · have : o ∈ U p := ho
      rw [if_pos this]
    · have : o ∉ U p := ho
      rw [if_neg this, if_neg (fun h => ho h.1)]
  refine ⟨?_, ?_, ?_, T5C.1⟩
  · rw [hsumC, T5C.2, finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun p hp => by
      by_contra hps; exact hp (L1 p hps).1)]
    exact Finset.prod_congr rfl (fun p _ => (hampC p).symm)
  · rw [hsumM, T5M.2, finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun p hp => by
      by_contra hps; exact hp (L1 p hps).2)]
    exact Finset.prod_congr rfl (fun p _ => (hampM p).symm)
  · refine s.finite_toSet.subset (fun p hp => ?_)
    by_contra hps
    rcases hp with h | h
    · exact h (L1 p hps).1
    · exact h (L1 p hps).2
end GlobalTheory.HL.ProdStruct
