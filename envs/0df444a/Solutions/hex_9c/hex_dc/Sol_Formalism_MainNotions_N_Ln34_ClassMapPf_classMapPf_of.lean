-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ClassMapPf.classMapPf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:59.018393+00:00
-- url     : https://prove2.me/submissions/a6df1f0b-8fa5-46b2-b375-2f113f3451b0

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_7e.hex_17.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ClassMapPf
import Theorems.hex_7d.hex_c2.Thm_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf_local
import Theorems.hex_c0.hex_2a.Thm_P2M_Formalism_MainNotions_N_Ln34_ClassMapPf_classMapPf__span_f2735e552de0
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ClassMapPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Ln34.ClassMapPf
theorem _root_.solution (π' : LetA O n) (E : ZMod n → Polynomial O) (e s' h' M : ℕ) (c : ZMod n)
    (hs1 : W.s = 1) (hp2 : PD.p ≠ 2) (hs' : 1 ≤ s') (hM : 1 ≤ M)
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E) (hF : FrobPiN W T π' M)
    (h2a : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T) (h2b : Formalism.MainNotions.DeltaInvariantLattices.p2b W T) (h7 : Formalism.MainNotions.DeltaInvariantLattices.p7 W T)
    (hres : Formalism.MainNotions.CrystallineLiftingBounds.coreResK W) :
    ClassMap W T π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c := by
  have hγK : W.gamK = W.gam := W.gamK_eq_one hs1 hp2
  obtain ⟨_, _, ⟨wπ, hwπ⟩, _, ⟨wq, hwq⟩, _, ⟨wγ, hwγ⟩, _⟩ := hp9
  have hQ : W.Q = W.q := by
    show (W.φA ^ (W.s - 1)) W.q = W.q
    rw [hs1]
    first | rfl | simp
  have hNγ : ∀ x ∈ W.N T, W.γD T W.gam x ∈ W.N T := by
    exact fun x hx => W.N_Γ T W.gam x hx
  have hsm : ∀ (a : LetA O n) (y : W.DD T), W.γD T W.gam (a • y) = letγ (W.γ₀ W.gam) a • W.γD T W.gam y := by
    intro a y
    rw [← algebraMap_smul W.EE a y, W.γD_smul, W.γE_ext, algebraMap_smul]
  have hγπ : letγ (W.γ₀ W.gam) π' = π' * (1 + (wγ : LetA O n) * Formalism.MainNotions.DeltaInvariantLattices.Eat E π') := by
    have h0 := hwγ
    rw [sub_eq_iff_eq_add] at h0
    rw [show letγ (W.γ₀ W.gam) π' = W.γA W.gam π' from rfl, h0]
    ring
  have hγ : ∀ x ∈ PiNS W T π' M, W.γD T W.gamK x ∈ PiNS W T π' M := by
    intro x hx
    rw [hγK]
    obtain ⟨hxa, hxD⟩ := Submodule.mem_inf.mp
      (show x ∈ (Formalism.MainNotions.DeltaInvariantLattices.aN W T (π' ^ M)).restrictScalars O ⊓ DelS W T from hx)
    have hD : W.γD T W.gam x ∈ DelS W T := by
      simp only [DelS, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        sub_eq_zero] at hxD ⊢
      intro δ hδ
      rw [← W.γD_mul, mul_comm, W.γD_mul, hxD δ hδ]
    rw [Submodule.restrictScalars_mem] at hxa
    obtain ⟨y, hyN, rfl⟩ := Submodule.mem_map.mp hxa
    show _ ∈ (Formalism.MainNotions.DeltaInvariantLattices.aN W T (π' ^ M)).restrictScalars O ⊓ DelS W T
    refine Submodule.mem_inf.mpr ⟨?_, hD⟩
    rw [Submodule.restrictScalars_mem]
    refine Submodule.mem_map.mpr ⟨((1 : LetA O n) + (wγ : LetA O n) * Formalism.MainNotions.DeltaInvariantLattices.Eat E π') ^ M •
      W.γD T W.gam y, (W.N T).smul_mem _ (hNγ y hyN), ?_⟩
    show π' ^ M • ((1 + (wγ : LetA O n) * Formalism.MainNotions.DeltaInvariantLattices.Eat E π') ^ M • W.γD T W.gam y) =
      W.γD T W.gam (π' ^ M • y)
    rw [hsm, map_pow, hγπ, mul_pow, mul_smul]
  have hker : ∀ w : ↥(W.wachCocyclesDelta T), (∃ m : W.DD T, Formalism.MainNotions.DeltaInvariantLattices.DInv W T m ∧
      (w : W.DD T × W.DD T) = (W.φD T m - m, W.γD T W.gamK m - m)) → W.clK T w = 0 :=
    fun w hw => ((h2a hs1 hp2).2 w).mpr hw
  have hE : Formalism.MainNotions.DeltaInvariantLattices.Eat E π' = ((wq⁻¹ : (LetA O n)ˣ) : LetA O n) * W.q := by
    rw [hwq, ← mul_assoc, Units.inv_mul, one_mul]
  have hf : ∀ pr : ↥(W.wachCocyclesDelta T), pr.1.1 ∈ InvS W T π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c →
      pr.1.2 ∈ PiNS W T π' M → W.clK T pr ∈ latticeFiniteCohomology PD T.L := by
    intro pr hy hz
    refine (h2b (W.clK T pr)).mpr ?_
    rw [hres hs1 hp2 T pr]
    simp only [InvS, LamPS, Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem] at hy
    obtain ⟨⟨⟨hyφ, _⟩, _⟩, _⟩ := hy
    have hNl : W.Nl T (c - 1) ≤ W.N T := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
      exact (W.N T).smul_mem (letE (c - 1) : LetA O n) hv
    obtain ⟨k, hk⟩ := classMapPf_φspan W T _ hNl _ hyφ
    have hk' : W.Q ^ k • (Formalism.MainNotions.DeltaInvariantLattices.Eat E π' ^ h' • pr.1.1) ∈ W.N T := hk
    have hu1 : (wq : LetA O n) ^ h' * ((wq⁻¹ : (LetA O n)ˣ) : LetA O n) ^ h' = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hcoef : W.q ^ (h' + k) = (wq : LetA O n) ^ h' * W.Q ^ k * Formalism.MainNotions.DeltaInvariantLattices.Eat E π' ^ h' := by
      rw [hQ, hE, mul_pow]
      linear_combination (-(W.q ^ (h' + k))) * hu1
    have hmem := (W.N T).smul_mem ((wq : LetA O n) ^ h') hk'
    rw [smul_smul, smul_smul, ← hcoef] at hmem
    have e0 : (W.φA ^ 0) W.Q = W.q := by rw [pow_zero]; exact hQ
    have hJ : ((Multiset.replicate (h' + k) 0).map fun j => (W.φA ^ j) W.Q).prod • pr.1.1 ∈ W.N T := by
      simp only [Multiset.map_replicate, Multiset.prod_replicate, e0]
      exact hmem
    have hz' : pr.1.2 ∈ Formalism.MainNotions.DeltaInvariantLattices.aN W T letπ := by
      obtain ⟨hza, _⟩ := Submodule.mem_inf.mp
        (show pr.1.2 ∈ (Formalism.MainNotions.DeltaInvariantLattices.aN W T (π' ^ M)).restrictScalars O ⊓ DelS W T from hz)
      rw [Submodule.restrictScalars_mem] at hza
      obtain ⟨u, hu, hzu⟩ := Submodule.mem_map.mp hza
      refine Submodule.mem_map.mpr ⟨((wπ : LetA O n) ^ M * letπ ^ (s' * M - 1)) • u,
        (W.N T).smul_mem _ hu, ?_⟩
      rw [← hzu]
      show (letπ : LetA O n) • (((wπ : LetA O n) ^ M * letπ ^ (s' * M - 1)) • u) = π' ^ M • u
      rw [smul_smul, hwπ]
      congr 1
      have hsM : 1 ≤ s' * M := Nat.mul_pos hs' hM
      obtain ⟨t, ht⟩ : ∃ t, s' * M = t + 1 := ⟨s' * M - 1, (Nat.sub_add_cancel hsM).symm⟩
      rw [mul_pow, ← pow_mul, ht, Nat.add_sub_cancel]
      ring
    exact h7 _ _ _ hJ hz' _
  exact classMapPf_local W T π' (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') h' M c hF hγ hker hf
end Formalism.MainNotions.N.Ln34.ClassMapPf
