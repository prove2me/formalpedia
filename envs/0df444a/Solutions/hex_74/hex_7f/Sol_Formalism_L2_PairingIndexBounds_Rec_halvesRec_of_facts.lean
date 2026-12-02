-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.halvesRec_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:11:19.955363+00:00
-- url     : https://prove2.me/submissions/8c1e26bf-b4c3-473a-aca8-430b18736b5f

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_56.hex_57.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_CentralCharacterLocalHolds
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Theorems.hex_49.hex_40.Thm_P2M_Formalism_L2_PairingIndexBounds_Rec_conj_conj__d43fc80a2e35
import Theorems.hex_9e.hex_1f.Thm_Formalism_L2_PairingIndexBounds_Rec_lowB_YY
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_21.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_La_index_finite
import Theorems.hex_66.hex_b8.Thm_Formalism_L2_PairingIndexBounds_Rec_HfS_apply
import Theorems.hex_01.hex_a5.Thm_Formalism_L2_PairingIndexBounds_Rec_YP_eq
import Theorems.hex_38.hex_b8.Thm_Formalism_L2_PairingIndexBounds_Rec_local_global_comparison_holds
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hG : GenHalves) (hLa : LaEqMap) (hMM : MMeq) (hPhi : PhiInj) (hU : UnifElt)
    (hC : CcLoc) (hEq : EqOffBound) (hYY : YYBound) (hUA : UAdm) (hUY : UYY) (hGD : GoodDual)
    (hA : HfIntRec) (hB : SelfDualRec) : HalvesRec := by
  intro D cc δ hcc hδ hδ0 N N' L₀ L₀' hAdm P hP s hs
  classical
  obtain ⟨π, hπ0, hπP, hcop, hπb⟩ := hU D P hP
  obtain ⟨γ, hγ0, hγI, t, htP, ht⟩ := hC D cc hcc P

  have key : ∀ {M : ℕ} (Lx Ly : Submodule (𝓞 D.host.E) (Fin M → D.host.E)) (j : ℕ),
      (∀ x ∈ Lx, (π * cO D π) ^ j • x ∈ Ly) → ∀ k, j ≤ k → ∀ x ∈ Lx, (π * cO D π) ^ k • x ∈ Ly := by
    intro M Lx Ly j h k hk x hx
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul]
    exact Ly.smul_mem _ (h x hx)
  have hb : ∀ q ∈ s, ∃ j : ℕ, ∀ k, j ≤ k → (∀ x ∈ q.1, (π * cO D π) ^ k • x ∈ L₀) ∧
      (∀ x ∈ L₀', (π * cO D π) ^ k • x ∈ q.2) ∧ (∀ x ∈ q.2, (π * cO D π) ^ k • x ∈ L₀') ∧
      (∀ x ∈ L₀, (π * cO D π) ^ k • x ∈ q.1) := by
    intro q hq
    obtain ⟨j1, h1, h2⟩ := hEq D P π hπP N q.1 L₀ (hs q hq).2.1
    obtain ⟨j2, h3, h4⟩ := hEq D P π hπP N' q.2 L₀' (hs q hq).2.2
    exact ⟨j1 + j2, fun k hk => ⟨key _ _ _ h1 _ (by omega), key _ _ _ h4 _ (by omega),
      key _ _ _ h3 _ (by omega), key _ _ _ h2 _ (by omega)⟩⟩
  choose! jf hjf using hb
  set J := s.sup jf with hJ
  set w : 𝓞 D.host.E := (π * cO D π) ^ J with hw
  have hwb : ∀ q ∈ s, (∀ x ∈ q.1, w • x ∈ L₀) ∧ (∀ x ∈ L₀', w • x ∈ q.2) ∧ (∀ x ∈ q.2, w • x ∈ L₀') ∧
      (∀ x ∈ L₀, w • x ∈ q.1) := fun q hq => hjf q hq J (Finset.le_sup hq)

  let Yf : Option {q // q ∈ s} → Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E) :=
    fun o => match o with
      | none => YYl D L₀ L₀'
      | some q => YYl D q.1.1 q.1.2
  have hww : (π * cO D π) ^ (J + J) = w * w := by rw [pow_add]
  have hbd1 : ∀ o, ∀ y ∈ YYl D L₀ L₀', (π * cO D π) ^ (J + J) • y ∈ Yf o := by
    intro o y hy
    rw [hww]
    match o with
    | none => exact Submodule.smul_mem _ _ hy
    | some q => exact hYY D w N N' q.1.1 L₀ q.1.2 L₀' (hwb q.1 q.2).1 (hwb q.1 q.2).2.1 y hy
  have hbd2 : ∀ o, ∀ y ∈ Yf o, (π * cO D π) ^ (J + J) • y ∈ YYl D L₀ L₀' := by
    intro o y hy
    rw [hww]
    match o with
    | none => exact Submodule.smul_mem _ _ hy
    | some q => exact hYY D w N N' L₀ q.1.1 L₀' q.1.2 (hwb q.1 q.2).2.2.2 (hwb q.1 q.2).2.2.1 y hy
  have hlow : ∀ o, ∃ d : 𝓞 D.host.E, d ≠ 0 ∧ LowB d (Yf o : Set (Matrix (Fin N') (Fin N) D.host.E)) := by
    intro o
    match o with
    | none => exact lowB_YY D L₀ L₀' hAdm
    | some q => exact lowB_YY D q.1.1 q.1.2 (hs q.1 q.2).1
  have HG := hG (𝓞 D.host.E) D.host.E P (Fin N') (Fin N) (ccE D cc) γ t π (cO D π) (J + J)
    (Option {q // q ∈ s}) (YYl D L₀ L₀') Yf hγ0 hγI htP ht hπ0 hπP hπb hcop (lowB_YY D L₀ L₀' hAdm) hlow hbd1 hbd2
  have hπE0 : algebraMap (𝓞 D.host.E) D.host.E π ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)]; exact hπ0
  have hπbE0 : algebraMap (𝓞 D.host.E) D.host.E (cO D π) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)]
    rintro h0; exact hπb (h0 ▸ P.asIdeal.zero_mem)
  set u : D.host.E := (algebraMap (𝓞 D.host.E) D.host.E (cO D π) / algebraMap (𝓞 D.host.E) D.host.E π) ^ (J + J)
    with hu
  have hu0 : u ≠ 0 := pow_ne_zero _ (div_ne_zero hπbE0 hπE0)
  have hc1 : D.host.conj (algebraMap (𝓞 D.host.E) D.host.E (cO D π)) = algebraMap (𝓞 D.host.E) D.host.E π :=
    conj_conj' D _
  have hc2 : D.host.conj (algebraMap (𝓞 D.host.E) D.host.E π) = algebraMap (𝓞 D.host.E) D.host.E (cO D π) := rfl
  have hu1 : u * D.host.conj u = 1 := by
    rw [hu, map_pow, map_div₀, hc1, hc2, ← mul_pow]
    have e : algebraMap (𝓞 D.host.E) D.host.E (cO D π) / algebraMap (𝓞 D.host.E) D.host.E π *
        (algebraMap (𝓞 D.host.E) D.host.E π / algebraMap (𝓞 D.host.E) D.host.E (cO D π)) = 1 := by
      field_simp
    rw [e, one_pow]
  have hu1' : u⁻¹ * D.host.conj u⁻¹ = 1 := by rw [map_inv₀, ← mul_inv, hu1, inv_one]
  have hinj : Function.Injective (Phi D cc δ N N') := hPhi D cc δ N N' hδ0
  have hAdmA := hUA D N N' L₀ L₀' u hu1 hAdm
  have hAdmB := hUA D N N' L₀ L₀' u⁻¹ hu1' hAdm
  have hLaeq : ∀ (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
      La D (tor0 D cc δ) L L' = (ccE D cc • YYl D L L').toAddSubgroup.map (Phi D cc δ N N') := fun L L' => by
    rw [hLa, hMM]
  have hAeq : La D (tor0 D cc δ) L₀ (sLat D u L₀') =
      (ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N') := by
    rw [hLaeq, hUY D N N' L₀ L₀' u hu0]
  have hBeq : La D (tor0 D cc δ) L₀ (sLat D u⁻¹ L₀') =
      (ccE D cc • sMod u⁻¹ (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N') := by
    rw [hLaeq, hUY D N N' L₀ L₀' u⁻¹ (inv_ne_zero hu0)]
  obtain ⟨hHerm, -, -, -, hSC⟩ := local_global_comparison_holds D (tor0 D cc δ) N N'
  have hIA := hA D cc hcc δ hδ hδ0 N N' L₀ _ hAdmA
  have hIB := hA D cc hcc δ hδ hδ0 N N' L₀ _ hAdmB
  have intOf : ∀ Λ : AddSubgroup (VC D N N'), IO.HfInt (tor0 D cc δ) Λ →
      ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ m : ℤ, altE (HfS D (tor0 D cc δ) N N') x y = m := by
    intro Λ hI x hx y hy
    obtain ⟨a, b, -, hab⟩ := hI x hx y hy
    exact ⟨b, by simp only [altE, HfS_apply, hab]; simp⟩
  have good : ∀ (o : Option {q // q ∈ s}) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → YYl D L L' = Yf o →
      GoodLat (HfS D (tor0 D cc δ) N N') (al D (tor0 D cc δ))
        ((ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N'))
        ((ccE D cc • sMod u⁻¹ (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N')) (La D (tor0 D cc δ) L L') := by
    intro o L L' hLL hY
    obtain ⟨c1, c2, -, -, -⟩ := HG o
    have hΛ : La D (tor0 D cc δ) L L' = (ccE D cc • Yf o).toAddSubgroup.map (Phi D cc δ N N') := by
      rw [hLaeq, hY]
    have hsum : La D (tor0 D cc δ) L L' ≤
        (La D (tor0 D cc δ) L L' ⊓ (ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N')) ⊔
        (La D (tor0 D cc δ) L L' ⊓ (ccE D cc • sMod u⁻¹ (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N')) := by
      rw [hΛ]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hz
      obtain ⟨a, ha, b, hb, rfl⟩ := c1 y hy
      rw [map_add]
      exact AddSubgroup.add_mem_sup
        ⟨AddSubgroup.mem_map_of_mem _ (Submodule.mem_inf.1 ha).1, AddSubgroup.mem_map_of_mem _ (Submodule.mem_inf.1 ha).2⟩
        ⟨AddSubgroup.mem_map_of_mem _ (Submodule.mem_inf.1 hb).1, AddSubgroup.mem_map_of_mem _ (Submodule.mem_inf.1 hb).2⟩
    have hsd : ∀ v : VC D N N', (∀ y ∈ La D (tor0 D cc δ) L L', ∃ b : ℤ, altE (HfS D (tor0 D cc δ) N N') v y = b) →
        v ∈ La D (tor0 D cc δ) L L' :=
      fun v hv => hB D cc hcc δ hδ hδ0 N N' L L' hLL v hv
    obtain ⟨d1, d2⟩ := hGD (VC D N N') (HfS D (tor0 D cc δ) N N') _ _ _ hHerm (intOf _ (hAeq ▸ hIA))
      (intOf _ (hBeq ▸ hIB)) hsum hsd
    refine ⟨hSC _ (hA D cc hcc δ hδ hδ0 N N' L L' hLL), hsum, ?_, d1, d2⟩
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := AddSubgroup.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
    rw [hΛ] at hab ⊢
    rw [← map_add, AddSubgroup.mem_map_iff_mem hinj] at hab
    exact AddSubgroup.mem_map_of_mem _ (c2 a' ha' b' hb' hab)
  have einf : ∀ X Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E),
      (X ⊓ Y).toAddSubgroup = X.toAddSubgroup ⊓ Y.toAddSubgroup := fun X Y => rfl
  let φ : ((ccE D cc • sMod u (YYl D L₀ L₀')).toAddSubgroup.map (Phi D cc δ N N')) →
      Matrix (Fin N') (Fin N) (EP D P) :=
    fun a => matI P ((algebraMap (𝓞 D.host.E) D.host.E γ)⁻¹ • Function.invFun (Phi D cc δ N N') (a : VC D N N'))
  refine ⟨_, _, φ, hAeq ▸ hSC _ hIA, hBeq ▸ hSC _ hIB, good none L₀ L₀' hAdm rfl, fun q hq => ?_⟩
  have hq' := hs q hq
  obtain ⟨-, -, c3, c4, c5⟩ := HG (some ⟨q, hq⟩)
  refine ⟨good (some ⟨q, hq⟩) q.1 q.2 hq'.1 rfl, ?_, ?_, ?_⟩
  · haveI := IO.La_index_finite cc hcc δ L₀ q.1 L₀' q.2 hAdm hq'.1
    exact AddSubgroup.index_ne_zero_of_finite
  · intro a
    obtain ⟨a', ha', hΦa⟩ := AddSubgroup.mem_map.1 a.2
    have hinv : Function.invFun (Phi D cc δ N N') (a : VC D N N') = a' := by
      rw [← hΦa]; exact Function.leftInverse_invFun hinj a'
    change _ ↔ matI P ((algebraMap (𝓞 D.host.E) D.host.E γ)⁻¹ •
      Function.invFun (Phi D cc δ N N') (a : VC D N N')) ∈ _
    rw [hinv, ← hΦa, hLaeq, AddSubgroup.mem_map_iff_mem hinj, YP_eq]
    exact c3 a' ha'
  · rw [volP, volA, hLaeq, hLaeq, ← AddSubgroup.map_inf_eq _ _ _ hinj, ← AddSubgroup.map_inf_eq _ _ _ hinj,
      AddSubgroup.relIndex_map_map_of_injective _ _ hinj, AddSubgroup.relIndex_map_map_of_injective _ _ hinj,
      YP_eq, YP_eq, ← einf, ← einf]
    have c4' := c4
    have c5' := c5
    simp only [AddSubgroup.relIndex] at c4' c5' ⊢
    rw [c4', c5']
end Formalism.L2.PairingIndexBounds.Rec
