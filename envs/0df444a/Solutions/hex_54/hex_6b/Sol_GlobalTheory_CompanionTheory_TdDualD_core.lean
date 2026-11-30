-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:17:37.240209+00:00
-- url     : https://prove2.me/submissions/a4ec745e-894a-4057-bd50-5ad5c16358f3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_ae.hex_c1.Thm_GlobalTheory_CompanionTheory_TdDualD_lq_mk
import Theorems.hex_3e.hex_96.Thm_GlobalTheory_CompanionTheory_TdDualD_cup_congr1
import Theorems.hex_02.hex_47.Thm_GlobalTheory_CompanionTheory_TdDualD_XX_nonempty
import Theorems.hex_3f.hex_3b.Thm_GlobalTheory_CompanionTheory_TdDualD_XX_step
import Theorems.hex_7b.hex_94.Thm_GlobalTheory_CompanionTheory_TdDualD_exists_limit
import Theorems.hex_21.hex_b6.Thm_GlobalTheory_CompanionTheory_TdDualD_eq_zero_of_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_be.hex_b1.Thm_GlobalTheory_TateTop_Gen_mono
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_TateTop_IsCoc_add
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_8e.hex_bb.Thm_ReciprocityTheory_DiscreteGroups_PeuVal_exists_compatible_seq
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
namespace GlobalTheory.CompanionTheory.TdDualD
theorem _root_.solution [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] [CompactSpace G]
    {Cob : (G × G → LL) → Prop}
    (hCob : ∀ z z' : G × G → LL, (∀ x, ∃ a : O, z x - z' x = algebraMap O LL a) → (Cob z ↔ Cob z'))
    {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O}
    (hϖ : algebraMap O LL ϖ ≠ 0) (hadic : IsAdicComplete (Ideal.span {ϖ}) ↥L.T)
    (hbasis : (nhds (0 : V)).HasBasis (fun _ : ℕ => True) (fun n => (fun x => ϖ ^ n • x) '' (L.T : Set V)))
    (htor : ∀ v : V', ∃ n : ℕ, ϖ ^ n • v ∈ L'.T)
    (hfin : ∀ r, Finite ↥(quotientCocycles L _ (Ip_stable L ϖ r)))
    (hdual : ∀ r, ∀ S', BQ L' _ (Ip_stable L' ϖ r) ≤ S' → S' ≤ quotientCocycles L' _ (Ip_stable L' ϖ r) →
      ∀ c' ∈ quotientCocycles L' _ (Ip_stable L' ϖ r),
      (∀ c ∈ quotientCocycles L _ (Ip_stable L ϖ r), (∀ s ∈ S', Cob (cupQ L L' P ϖ r c s)) →
        Cob (cupQ L L' P ϖ r c c')) → c' ∈ S')
    {S : Submodule O (G → V' ⧸ L'.T)} (hBS : BD L' ≤ S) (hSZ : S ≤ divisibleCocycles L')
    {c : G → V' ⧸ L'.T} (hc : c ∈ divisibleCocycles L')
    (H : ∀ d ∈ latticeCocycles L, (∀ s ∈ S, Cob (cupLD L' P d s)) → Cob (cupLD L' P d c)) : c ∈ S := by
  by_contra hcS
  have tor1 : ∀ e : V' ⧸ L'.T, ∃ n : ℕ, ϖ ^ n • e = 0 := by
    intro e
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    obtain ⟨n, hn⟩ := htor v
    exact ⟨n, by rw [← Submodule.Quotient.mk_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 hn⟩
  have kill : ∀ s ∈ divisibleCocycles L', ∃ N : ℕ, ∀ h, ϖ ^ N • s h = 0 := by
    intro s hs
    choose nn hnn using tor1
    have hf := hs.1.range_finite
    refine ⟨hf.toFinset.sup nn, fun h => ?_⟩
    have hle : nn (s h) ≤ hf.toFinset.sup nn := Finset.le_sup (by simp)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hnn, smul_zero]
  have mono : ∀ (e : V' ⧸ L'.T) (a b : ℕ), a ≤ b → ϖ ^ a • e = 0 → ϖ ^ b • e = 0 := by
    intro e a b hab he
    rw [← Nat.sub_add_cancel hab, pow_add, mul_smul, he, smul_zero]
  obtain ⟨r₀, hr₀⟩ := kill c hc
  have hck : ∀ n h, ϖ ^ (r₀ + n) • c h = 0 :=
    fun n h => mono _ _ _ (Nat.le_add_right r₀ n) (hr₀ h)
  obtain ⟨f, hfX, hf⟩ := ReciprocityTheory.DiscreteGroups.PeuVal.exists_compatible_seq
    (Y := fun n => G → ↥L.T ⧸ Ip L ϖ (r₀ + n))
    (fun n => XX Cob L L' P ϖ S c (r₀ + n))
    (fun n d g => stp L ϖ (r₀ + n) (d g))
    (fun n => XX_nonempty hCob hP hϖ (r₀ + n) (hdual (r₀ + n)) hBS hSZ hc hcS (hck n))
    (fun n => by
      haveI := hfin (r₀ + n)
      exact (Set.toFinite (quotientCocycles L _ (Ip_stable L ϖ (r₀ + n)) : Set _)).subset fun d hd => hd.1)
    (fun n d hd => XX_step hCob hP (r₀ + n) (hck n) hd)
  choose t ht using fun g => exists_limit L hadic r₀ (fun n => f n g) (fun n => congrFun (hf n) g)
  have hzero : ∀ w : ↥L.T, (∀ n, w ∈ Ip L ϖ (r₀ + n)) → w = 0 := fun w hw =>
    eq_zero_of_mem L hadic w fun n => Ip_anti (Nat.le_add_left n r₀) (hw n)
  have hcont : Continuous fun g => (t g : V) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    have hF : Filter.Tendsto (fun g => (t g : V) - (t g₀ : V)) (nhds g₀) (nhds 0) := by
      rw [hbasis.tendsto_right_iff]
      intro n _
      filter_upwards [(hfX n).1.1.eventually_eq g₀] with g hg
      have h1 : t g - t g₀ ∈ Ip L ϖ n := Ip_anti (Nat.le_add_left n r₀)
        ((Submodule.Quotient.eq _).1 (by rw [ht g n, ht g₀ n, hg]))
      obtain ⟨y, hy⟩ := mem_Ip.1 h1
      exact ⟨y, y.2, by simpa using (congrArg Subtype.val hy).symm⟩
    have h2 : Filter.Tendsto (fun g => ((t g : V) - (t g₀ : V)) + (t g₀ : V)) (nhds g₀)
        (nhds (0 + (t g₀ : V))) := hF.add tendsto_const_nhds
    simpa [ContinuousAt] using h2
  have hcoc : ∀ g h, (t (g * h) : V) = (t g : V) + ρ g (t h : V) := by
    intro g h
    have h0 : t (g * h) - (t g + actT L g (t h)) = 0 := by
      refine hzero _ fun n => ?_
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
        ht, ht, show (Submodule.Quotient.mk (actT L g (t h)) : ↥L.T ⧸ Ip L ϖ (r₀ + n)) =
          actQ L _ (Ip_stable L ϖ (r₀ + n)) g (Submodule.Quotient.mk (t h)) from
          (Submodule.mapQ_apply _ _ _ _).symm, ht, (hfX n).1.2 g h, sub_self]
    have h3 : (t (g * h) : V) = (t g : V) + ((actT L g (t h) : ↥L.T) : V) := by
      simpa using congrArg Subtype.val (sub_eq_zero.1 h0)
    exact h3
  have hdZ : (fun g => (t g : V)) ∈ latticeCocycles L :=
    ⟨⟨hcont, hcoc⟩, fun g _ => (t g).2⟩
  have hclose : ∀ n g, ∃ y : ↥L.T, (fun g => (t g : V)) g - (fun g => (lq L _ (f n g) : V)) g =
      ϖ ^ (r₀ + n) • (y : V) := by
    intro n g
    have h1 : t g - lq L _ (f n g) ∈ Ip L ϖ (r₀ + n) := by
      rw [← Submodule.Quotient.eq, ht, lq_mk]
    obtain ⟨y, hy⟩ := mem_Ip.1 h1
    exact ⟨y, by simpa using congrArg Subtype.val hy⟩
  refine (hfX 0).2.2 ((hCob _ _ (cup_congr1 hP _ _ c (hck 0) (hclose 0))).1
    (H _ hdZ fun s hs => ?_))
  obtain ⟨N, hN⟩ := kill s (hSZ hs)
  have hkill : ∀ h, ϖ ^ (r₀ + N) • s h = 0 := fun h => mono _ _ _ (Nat.le_add_left N r₀) (hN h)
  exact (hCob _ _ (cup_congr1 hP _ _ s hkill (hclose N))).2 ((hfX N).2.1 s hs hkill)
end GlobalTheory.CompanionTheory.TdDualD
