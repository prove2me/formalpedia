-- Prove2me | solution 1 for GlobalTheory.BKLatticeCochain.lift_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:42.313577+00:00
-- url     : https://prove2.me/submissions/f59cd6ca-a75e-44c6-940a-67290f6baa25

import Mathlib
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Definitions.hex_5e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlochKatoCocycleIffOrthogonalLattice
import Theorems.hex_74.hex_46.Thm_GlobalTheory_BKLatticeCochain_incl_dot
import Theorems.hex_b4.hex_b0.Thm_GlobalTheory_BKLatticeCochain_inv_smul_mem_iff
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_BKLatticeCochain_mem_HfD_iff
import Theorems.hex_06.hex_35.Thm_GlobalTheory_BKLatticeCochain_cobO_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open GlobalTheory GlobalTheory.BKLatticeCochain
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions TensorProduct Matrix
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL] {r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) [Algebra Qp LL]
variable {H : Type} [Group H] [TopologicalSpace H] (e : H ≃* G) (he : Continuous e) (he' : Continuous e.symm)
include he he'
namespace GlobalTheory.BKLatticeCochain
theorem _root_.solution [TopologicalSpace Qp] [TopologicalSpace LL] [IsTopologicalRing LL] [IsDomain O]
    [IsDiscreteValuationRing O] (hG : GoodO (Qp := Qp) LL O) (hBK : bkBCore PD)
    (ρ ρ' : Representation LL G (Fin r → LL)) (M M' : H → Matrix (Fin r) (Fin r) O) (χ : H → O)
    (hρ : ∀ g x, ρ (e g) x = ((M g).map (algebraMap O LL)).mulVec x)
    (hρ' : ∀ g x, ρ' (e g) x = ((M' g).map (algebraMap O LL)).mulVec x)
    (cρ : ∀ x, Continuous fun g => ρ g x) (cρ' : ∀ x, Continuous fun g => ρ' g x)
    (hχ : ∀ g, algebraMap O LL (χ g) = ((cycLL PD LL (e g) : LLˣ) : LL))
    (hM : ∀ g, (M g).transpose * M' g = χ g • (1 : Matrix (Fin r) (Fin r) O)) (hdR : IsDR PD ρ)
    (ϖ : O) (hϖ : Irreducible ϖ) (y : H → Fin r → O)
    (hy : ∀ a, IsLocallyConstant fun g => IsLocalRing.residue O (y g a))
    (hyc : ∀ g h a, y (g * h) a - (y g a + (M' g).mulVec (y h) a) ∈ IsLocalRing.maximalIdeal O) :
    (∃ y' : H → Fin r → O, (fun g a => algebraMap O LL (y' (e.symm g) a)) ∈ finiteCocycles PD ρ' ∧
        ∀ g a, y' g a - y g a ∈ IsLocalRing.maximalIdeal O) ↔
      ∀ d : H → Fin r → O, (fun g a => algebraMap O LL (d (e.symm g) a)) ∈ finiteCocycles PD ρ →
        ∃ f : H → KmodO O, IsLocallyConstant f ∧ ∀ g h,
          (Submodule.Quotient.mk ((algebraMap O (FractionRing O) ϖ)⁻¹ *
            algebraMap O (FractionRing O) (d g ⬝ᵥ (M' g).mulVec (y h))) : KmodO O) =
            χ g • f h - f (g * h) + f g := by
  obtain ⟨_, -, hfr⟩ := hG.1
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  have h0 : algebraMap O LL ϖ ≠ 0 := fun h => hϖ.ne_zero (hinj (h.trans (map_zero _).symm))
  let L1 := GlobalTheory.TateTopCompare.rangeLattice (O := O) hinj (cycLL PD LL) fun g => ⟨χ (e.symm g), by
    rw [hχ, e.apply_symm_apply]⟩
  let L := stdLattice hinj ρ fun g => ⟨M (e.symm g), fun x => by rw [← hρ, e.apply_symm_apply]⟩
  let L' := stdLattice hinj ρ' fun g => ⟨M' (e.symm g), fun x => by rw [← hρ', e.apply_symm_apply]⟩
  have hD : IsDualLat1 PD L L' (dotProductBilin LL LL) := by
    refine ⟨⟨fun g x x' => ?_, fun x hx => ?_, fun x hx => ?_, rfl⟩, fun x => ⟨?_, fun h => ?_⟩⟩
    · obtain ⟨g, rfl⟩ := e.surjective g
      change ρ (e g) x ⬝ᵥ ρ' (e g) x' = _ * (x ⬝ᵥ x')
      rw [hρ, hρ', ← hχ, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.transpose_map, ← Matrix.map_mul, hM]
      simp [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum,
        mul_left_comm]
    · funext a
      simpa using hx (Pi.single a 1)
    · funext a
      simpa using hx (Pi.single a 1)
    · rintro ⟨z, rfl⟩ _ ⟨z', rfl⟩
      exact ⟨_, incl_dot z' z⟩
    · refine (mem_range_incl _).2 fun a => ?_
      obtain ⟨o, ho⟩ := h (incl LL (Pi.single a (1 : O))) ⟨_, rfl⟩
      refine ⟨o, ?_⟩
      rw [← ho]
      simp [incl_apply, dotProduct, Pi.single_apply, apply_ite (algebraMap O LL)]
  let c : G → (Fin r → LL) ⧸ L'.T := fun g =>
    Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ • incl LL (y (e.symm g)))
  have key : ∀ u u' : Fin r → O, (Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ • incl LL u) : (Fin r → LL) ⧸ L'.T) =
      Submodule.Quotient.mk ((algebraMap O LL ϖ)⁻¹ • incl LL u') ↔ ∀ a, u a - u' a ∈ IsLocalRing.maximalIdeal O := by
    intro u u'
    rw [Submodule.Quotient.eq, ← smul_sub, ← map_sub]
    exact inv_smul_mem_iff hinj hϖ _
  have hc : c ∈ divisibleCocycles L' := by
    constructor
    · refine IsLocallyConstant.comp_continuous (f := e.symm) (g := fun g => (Submodule.Quotient.mk
        ((algebraMap O LL ϖ)⁻¹ • incl LL (y g)) : (Fin r → LL) ⧸ L'.T)) ?_ he'
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have := Filter.eventually_all.2 fun a => (hy a).eventually_eq g
      filter_upwards [this] with g' hg'
      refine (key _ _).2 fun a => ?_
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hg' a, sub_self]
    · intro g g'
      obtain ⟨g, rfl⟩ := e.surjective g
      obtain ⟨g', rfl⟩ := e.surjective g'
      change (Submodule.Quotient.mk _ : (Fin r → LL) ⧸ L'.T) =
        Submodule.Quotient.mk (_ + ρ' (e g) ((algebraMap O LL ϖ)⁻¹ • incl LL (y (e.symm (e g')))))
      rw [map_smul, hρ', incl_mulVec, ← smul_add, ← map_add, key, ← map_mul]
      simp only [MulEquiv.symm_apply_apply]
      exact hyc g g'
  have main : c ∈ HfD PD L' ↔ ∀ d ∈ latticeFiniteCocycles PD L, CobO PD L1 (cupLD L' (dotProductBilin LL LL) d c) :=
    (hBK LL O hG L1 rfl (vecRep ρ cρ) (vecRep ρ' cρ') L L' (dotProductBilin LL LL) hdR hD).1 c hc
  have cup : ∀ d : H → Fin r → O, CobO PD L1 (cupLD L' (dotProductBilin LL LL) (fun g => incl LL (d (e.symm g))) c) ↔ _ :=
    fun d => cobO_iff PD e he he' L1 rfl χ hχ _ (fun g h => (algebraMap O (FractionRing O) ϖ)⁻¹ *
      algebraMap O (FractionRing O) (d g ⬝ᵥ (M' g).mulVec (y h))) fun g h => by
        have h1 : (Submodule.Quotient.mk (liftD L' (c (e h))) : (Fin r → LL) ⧸ L'.T) = c (e h) :=
          (Submodule.Quotient.mk_surjective L'.T (c (e h))).choose_spec
        obtain ⟨t, ht⟩ := (Submodule.Quotient.eq _).1 h1
        refine ⟨d g ⬝ᵥ (M' g).mulVec t, ?_⟩
        change incl LL (d (e.symm (e g))) ⬝ᵥ ρ' (e g) (liftD L' (c (e h))) = _
        rw [eq_sub_iff_add_eq] at ht
        rw [← ht, map_add, map_smul, hρ', hρ', incl_mulVec, incl_mulVec, dotProduct_add, dotProduct_smul, incl_dot,
          incl_dot, add_comm]
        simp
  refine Iff.trans ?_ (main.trans ?_)
  · rw [mem_HfD_iff PD L' cρ']
    constructor
    · rintro ⟨y', h1, h2⟩
      exact ⟨_, (finiteCocycles PD ρ').smul_mem (algebraMap O LL ϖ)⁻¹ h1, fun g => ((key _ _).2 (h2 _)).symm⟩
    · rintro ⟨z, hz, h⟩
      have h1 : ∀ g, ∃ t, incl LL t = (algebraMap O LL ϖ)⁻¹ • incl LL (y (e.symm g)) - z g :=
        fun g => (Submodule.Quotient.eq _).1 (h g)
      choose t ht using h1
      refine ⟨fun g => y g - ϖ • t (e g), ?_, fun g a => ?_⟩
      · convert (finiteCocycles PD ρ').smul_mem (algebraMap O LL ϖ) hz using 1
        funext g
        change incl LL (y (e.symm g) - ϖ • t (e (e.symm g))) = algebraMap O LL ϖ • z g
        rw [e.apply_symm_apply, map_sub, map_smul, ht, ← algebraMap_smul LL ϖ, smul_sub, smul_inv_smul₀ h0,
          sub_sub_cancel]
      · rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton']
        exact ⟨-t (e g) a, by simp [mul_comm]⟩
  · constructor
    · intro h d hd
      exact (cup d).1 (h _ ⟨⟨hd.1, fun g _ => ⟨_, rfl⟩⟩, hd⟩)
    · rintro h d ⟨⟨-, h1⟩, hd⟩
      choose t ht using fun g => h1 g (Set.mem_univ g)
      have h2 : d = fun g => incl LL (t (e (e.symm g))) := funext fun g => by
        rw [e.apply_symm_apply, ht]
      have h3 := h (fun g => t (e g)) (by
        have : d ∈ finiteCocycles PD ρ := hd
        rw [h2] at this
        exact this)
      rw [h2]
      exact (cup fun g => t (e g)).2 h3
end GlobalTheory.BKLatticeCochain
