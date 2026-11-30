-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_ratSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:23.505193+00:00
-- url     : https://prove2.me/submissions/6a61d1e5-e0ca-43dc-a914-1621faa4b753

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_N
import Theorems.hex_e5.hex_2d.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg___d1ce35831051
import Theorems.hex_30.hex_ba.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg___0fd02b2b6111
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map
import Theorems.hex_ed.hex_34.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_smul
import Theorems.hex_2f.hex_54.Thm_Formalism_MainNotions_LiftingTheory_lifta_interN
import Theorems.hex_d0.hex_d7.Thm_Formalism_MainNotions_LiftingTheory_lifta_qpow_bij
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_LiftingTheory_lifta_inv_of_q
import Theorems.hex_05.hex_97.Thm_Formalism_MainNotions_LiftingTheory_lifta_X_eq
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_LiftingTheory_lifta_Qq
import Theorems.hex_12.hex_45.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_map_N__7c87859b8349
import Theorems.hex_25.hex_92.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
import Theorems.hex_f2.hex_8d.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_avg__N_7c1290df0878
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (R : lifta_Ring W) (hs : W.s = 1)
    {T₀ T₁ T₂ : LocLat G Qp LL O}
    (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (M : ℕ) (g₀ : lifta_Good W T₀ M)
    (g₁ : lifta_Good W T₁ M) (g₂ : lifta_Good W T₂ M) (hE : liftb_DDExact W ι π)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (d : O) (hd1 : d * (W.DelF.card : O) = 1) (h9 : P9π₀ W)
    (hm0 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₀ W.π₀)
    (hCK : ∀ y ∈ W.NΔ T₂, ∃ x ∈ W.NΔ T₁, W.map π x = (PD.p ^ e : ℕ) • y) :
    Formalism.CoboundaryTransfers.RatSurj (lifta_ses (ℓ := ℓ) W R ι π M g₀ g₁ g₂ hE hsat) := by
  intro y z hyz
  obtain ⟨⟨hyQ, m, hm, hz⟩, hd1'⟩ := hyz
  have hyQ' : qp W ^ M • y ∈ W.NΔ T₂ := hyQ
  have hz' : z = W.π₀ • m := hz
  have hm' : m ∈ W.NΔ T₂ := hm
  have hcoc : (W.γ T₂ y - y) - (W.φD T₂ z - z) = 0 := hd1'
  obtain ⟨n₁, hn₁, hπn₁⟩ := hCK _ hyQ'
  obtain ⟨m₁, hm₁, hπm₁⟩ := hCK m hm'
  obtain ⟨y₁, hy₁⟩ := (lifta_qpow_bij W R T₁ M).2 n₁
  have hy₁' : qp W ^ M • y₁ = n₁ := hy₁
  have hy₁Δ : ∀ δ ∈ W.DelF, W.γD T₁ δ y₁ = y₁ :=
    lifta_inv_of_q W R T₁ M y₁ (by rw [hy₁']; exact hn₁.2)
  have hz₁Δ : ∀ δ ∈ W.DelF, W.γD T₁ δ (W.π₀ • m₁) = W.π₀ • m₁ :=
    (invariant_smul_mem_invariants' W T₁ W.π₀ R.πΔ m₁ hm₁).2
  have hπy₁ : W.map π y₁ = (PD.p ^ e : ℕ) • y := by
    apply (lifta_qpow_bij W R T₂ M).1
    change qp W ^ M • W.map π y₁ = qp W ^ M • ((PD.p ^ e : ℕ) • y)
    rw [← liftb_map_smul, hy₁', hπn₁, smul_comm]
  have hπz₁ : W.map π (W.π₀ • m₁) = (PD.p ^ e : ℕ) • z := by
    rw [liftb_map_smul, hπm₁, hz', smul_comm]
  obtain ⟨mX, hmX, hmXe⟩ := lifta_π₀_X W R hs T₂ m hm'.1
  obtain ⟨m₁X, hm₁X, hm₁Xe⟩ := lifta_π₀_X W R hs T₁ m₁ hm₁.1
  obtain ⟨w, hw, _, k, y₀, hy₀, z₀, hz₀, hk⟩ := hd hses ((PD.p ^ e : ℕ) • y) ((PD.p ^ e : ℕ) • z)
    (by
      change W.Q ^ M • ((PD.p ^ e : ℕ) • y) ∈ W.N T₂
      rw [smul_comm]
      exact (W.N T₂).smul_of_tower_mem _ ((lifta_Qq W R hs T₂ M y).2 hyQ'.1))
    ⟨(PD.p ^ e : ℕ) • mX, (W.N T₂).smul_of_tower_mem _ hmX, by
      change W.X • ((PD.p ^ e : ℕ) • mX) = _
      rw [smul_comm, hmXe, hz']⟩
    (by
      have h0 : (y, z) ∈ W.divisibleCocycles T₂ := (liftb_mem_Z1D W T₂ y z).2 hcoc
      exact (W.divisibleCocycles T₂).smul_of_tower_mem (PD.p ^ e : ℕ) h0)
    y₁ (W.π₀ • m₁)
    (by
      change W.Q ^ M • y₁ ∈ W.N T₁
      exact (lifta_Qq W R hs T₁ M y₁).2 (by rw [hy₁']; exact hn₁.1))
    ⟨m₁X, hm₁X, hm₁Xe⟩ hπy₁ hπz₁
  have hy₀' : qp W ^ M • y₀ ∈ W.N T₀ := (lifta_Qq W R hs T₀ M y₀).1 hy₀
  obtain ⟨z₀', hz₀', hz₀e⟩ := hz₀
  have hz₀e' : z₀ = (letπ : LetA O n) • z₀' := by rw [← lifta_X_eq W hs]; exact hz₀e.symm
  have hk' : (PD.p ^ k : ℕ) • w = (W.γ T₀ y₀ - y₀) - (W.φD T₀ z₀ - z₀) := by
    rw [← hk, liftb_ns]

  set Y₀ := lifta_avg W T₀ d y₀ with hY₀
  set Z₀ := lifta_avg W T₀ d z₀ with hZ₀
  have hQY₀ : qp W ^ M • Y₀ ∈ W.NΔ T₀ := by
    rw [hY₀, ← lifta_avg_smul W T₀ d _ (W.AΔ.pow_mem (lifta_qΔ W R.πΔ) M)]
    exact lifta_avg_N W T₀ d _ hy₀'
  have hZ₀N : Z₀ ∈ W.NΔ T₀ :=
    lifta_avg_N W T₀ d _ (by rw [hz₀e']; exact (W.N T₀).smul_mem _ hz₀')
  obtain ⟨x', hx', hx'e⟩ := lifta_interN W T₀ h9 hm0 Z₀ hZ₀N
    (lifta_avg_πN W T₀ d z₀ ⟨z₀', hz₀', hz₀e'⟩)
  have havg : (PD.p ^ k : ℕ) • lifta_avg W T₀ d w = (W.γ T₀ Y₀ - Y₀) - (W.φD T₀ Z₀ - Z₀) := by
    rw [← map_nsmul, hk', map_sub, map_sub, map_sub, lifta_avg_φ]
    have : lifta_avg W T₀ d (W.γ T₀ y₀) = W.γ T₀ (lifta_avg W T₀ d y₀) := lifta_avg_γ W T₀ d W.gam y₀
    rw [this]
  have hιavg : W.map ι (lifta_avg W T₀ d w) =
      (W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.π₀ • m₁) - W.π₀ • m₁) := by
    rw [lifta_avg_map, hw, map_sub, map_sub, map_sub, lifta_avg_φ]
    have h1 : lifta_avg W T₁ d (W.γ T₁ y₁) = W.γ T₁ (lifta_avg W T₁ d y₁) :=
      lifta_avg_γ W T₁ d W.gam y₁
    rw [h1, lifta_avg_fix W T₁ d hd1 y₁ hy₁Δ, lifta_avg_fix W T₁ d hd1 _ hz₁Δ]
  have hπι : ∀ x, W.map π (W.map ι x) = 0 := fun x => (hE.2 _).2 ⟨x, rfl⟩
  refine ⟨k + e, (PD.p ^ k : ℕ) • y₁ - W.map ι Y₀, (PD.p ^ k : ℕ) • (W.π₀ • m₁) - W.map ι Z₀,
    ⟨⟨?_, ?_⟩, ?_⟩, 0, (W.NΔ T₂).zero_mem, ?_, ?_⟩
  · change qp W ^ M • ((PD.p ^ k : ℕ) • y₁ - W.map ι Y₀) ∈ W.NΔ T₁
    rw [smul_sub, smul_comm, hy₁', ← liftb_map_smul]
    exact (W.NΔ T₁).sub_mem ((W.NΔ T₁).smul_of_tower_mem _ hn₁) (lifta_map_NΔ W ι g₀.crys g₁.crys _ hQY₀)
  · refine ⟨(PD.p ^ k : ℕ) • m₁ - W.map ι x', (W.NΔ T₁).sub_mem ((W.NΔ T₁).smul_of_tower_mem _ hm₁)
      (lifta_map_NΔ W ι g₀.crys g₁.crys _ hx'), ?_⟩
    change _ = W.π₀ • ((PD.p ^ k : ℕ) • m₁ - W.map ι x')
    rw [smul_sub, ← liftb_map_smul, ← hx'e, smul_comm]
  · change (W.γ T₁ ((PD.p ^ k : ℕ) • y₁ - W.map ι Y₀) - ((PD.p ^ k : ℕ) • y₁ - W.map ι Y₀)) -
      (W.φD T₁ ((PD.p ^ k : ℕ) • (W.π₀ • m₁) - W.map ι Z₀) -
        ((PD.p ^ k : ℕ) • (W.π₀ • m₁) - W.map ι Z₀)) = 0
    have hγι : W.γ T₁ (W.map ι Y₀) = W.map ι (W.γ T₀ Y₀) := (W.map_γ ι W.gam Y₀).symm
    have hφι : W.φD T₁ (W.map ι Z₀) = W.map ι (W.φD T₀ Z₀) := (W.map_φ ι Z₀).symm
    have h1 : W.map ι ((PD.p ^ k : ℕ) • lifta_avg W T₀ d w) =
        (W.map ι (W.γ T₀ Y₀) - W.map ι Y₀) - (W.map ι (W.φD T₀ Z₀) - W.map ι Z₀) := by
      rw [havg, map_sub, map_sub, map_sub]
    rw [map_nsmul, hιavg] at h1
    rw [map_sub, map_sub, map_nsmul, map_nsmul, hγι, hφι]
    have h3 : ((PD.p ^ k : ℕ) • W.γ T₁ y₁ - W.map ι (W.γ T₀ Y₀) - ((PD.p ^ k : ℕ) • y₁ - W.map ι Y₀)) -
        ((PD.p ^ k : ℕ) • W.φD T₁ (W.π₀ • m₁) - W.map ι (W.φD T₀ Z₀) -
          ((PD.p ^ k : ℕ) • (W.π₀ • m₁) - W.map ι Z₀)) =
        (PD.p ^ k : ℕ) • ((W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.π₀ • m₁) - W.π₀ • m₁)) -
          ((W.map ι (W.γ T₀ Y₀) - W.map ι Y₀) - (W.map ι (W.φD T₀ Z₀) - W.map ι Z₀)) := by
      rw [smul_sub, smul_sub, smul_sub]
      abel
    rw [h3, h1, sub_self]
  · change W.map π ((PD.p ^ k : ℕ) • y₁ - W.map ι Y₀) =
      (((PD.p : ℕ) : ℤ_[ℓ]) ^ (k + e)) • y + (W.φD T₂ 0 - 0)
    rw [map_sub, hπι, map_nsmul, hπy₁, liftb_ns, map_zero, pow_add, mul_smul]
    simp
  · change W.map π ((PD.p ^ k : ℕ) • (W.π₀ • m₁) - W.map ι Z₀) =
      (((PD.p : ℕ) : ℤ_[ℓ]) ^ (k + e)) • z + (W.γ T₂ 0 - 0)
    rw [map_sub, hπι, map_nsmul, hπz₁, liftb_ns, map_zero, pow_add, mul_smul]
    simp
end Formalism.MainNotions.LiftingTheory
