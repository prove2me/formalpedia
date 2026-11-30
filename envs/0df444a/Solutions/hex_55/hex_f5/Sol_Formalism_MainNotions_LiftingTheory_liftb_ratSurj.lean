-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.liftb_ratSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:28:13.453534+00:00
-- url     : https://prove2.me/submissions/65d0ec39-27d6-4bbe-ac95-890da5f3c0f2

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_08.hex_95.Thm_Formalism_MainNotions_LiftingTheory_liftb_Qpow_bij
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local instance] liftb_modZ
attribute [local instance] liftb_towZO liftb_towZA
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) {T₀ T₁ T₂ : LocLat G Qp LL O}
    (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (M : ℕ) (g₀ : liftb_Good W T₀ M)
    (g₁ : liftb_Good W T₁ M) (g₂ : liftb_Good W T₂ M) (hE : liftb_DDExact W ι π)
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (hCK : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁, W.map π x = (PD.p ^ e : ℕ) • y) :
    Formalism.CoboundaryTransfers.RatSurj (liftb_ses (ℓ := ℓ) W ι π M g₀ g₁ g₂ hE hsat) := by
  intro y z hyz
  obtain ⟨⟨hyQ, m, hm, hz⟩, hd1⟩ := hyz
  have hyQ' : W.Q ^ M • y ∈ W.N T₂ := hyQ
  have hz' : z = W.X • m := hz
  have hm' : m ∈ W.N T₂ := hm
  have hd1' : (W.γ T₂ y - y) - (W.φD T₂ z - z) = 0 := hd1
  obtain ⟨n₁, hn₁, hπn₁⟩ := hCK _ hyQ'
  obtain ⟨m₁, hm₁, hπm₁⟩ := hCK m hm'
  obtain ⟨y₁, hy₁⟩ := (liftb_Qpow_bij W T₁ M).2 n₁
  have hy₁' : W.Q ^ M • y₁ = n₁ := hy₁
  have hπy₁ : W.map π y₁ = (PD.p ^ e : ℕ) • y := by
    apply (liftb_Qpow_bij W T₂ M).1
    change W.Q ^ M • W.map π y₁ = W.Q ^ M • ((PD.p ^ e : ℕ) • y)
    rw [← liftb_map_smul, hy₁', hπn₁, smul_comm]
  have hπz₁ : W.map π (W.X • m₁) = (PD.p ^ e : ℕ) • z := by
    rw [liftb_map_smul, hπm₁, hz', smul_comm]
  obtain ⟨w, hw, _, k, y₀, hy₀, z₀, hz₀, hk⟩ := hd hses ((PD.p ^ e : ℕ) • y) ((PD.p ^ e : ℕ) • z)
    (by
      change W.Q ^ M • ((PD.p ^ e : ℕ) • y) ∈ W.N T₂
      rw [smul_comm]
      exact (W.N T₂).smul_of_tower_mem _ hyQ')
    ⟨(PD.p ^ e : ℕ) • m, (W.N T₂).smul_of_tower_mem _ hm', by
      change W.X • ((PD.p ^ e : ℕ) • m) = _
      rw [hz', smul_comm]⟩
    (by
      have h0 : (y, z) ∈ W.divisibleCocycles T₂ := (liftb_mem_Z1D W T₂ y z).2 hd1'
      have := (W.divisibleCocycles T₂).smul_of_tower_mem (PD.p ^ e : ℕ) h0
      exact this)
    y₁ (W.X • m₁) (by change W.Q ^ M • y₁ ∈ W.N T₁; rw [hy₁']; exact hn₁) ⟨m₁, hm₁, rfl⟩ hπy₁ hπz₁
  have hy₀' : W.Q ^ M • y₀ ∈ W.N T₀ := hy₀
  obtain ⟨z₀', hz₀', hz₀e⟩ := hz₀
  have hz₀e' : W.X • z₀' = z₀ := hz₀e
  have hk' : (PD.p ^ k : ℕ) • w = (W.γ T₀ y₀ - y₀) - (W.φD T₀ z₀ - z₀) := by
    rw [← hk, liftb_ns]
  have hπι : ∀ x, W.map π (W.map ι x) = 0 := fun x => (hE.2 _).2 ⟨x, rfl⟩
  refine ⟨k + e, (PD.p ^ k : ℕ) • y₁ - W.map ι y₀, (PD.p ^ k : ℕ) • (W.X • m₁) - W.map ι z₀,
    ⟨⟨?_, ?_⟩, ?_⟩, 0, (W.N T₂).zero_mem, ?_, ?_⟩
  · change W.Q ^ M • ((PD.p ^ k : ℕ) • y₁ - W.map ι y₀) ∈ W.N T₁
    rw [smul_sub, smul_comm, hy₁', ← liftb_map_smul]
    exact (W.N T₁).sub_mem ((W.N T₁).smul_of_tower_mem _ hn₁) (W.map_N ι g₀.crys g₁.crys _ hy₀')
  · refine ⟨(PD.p ^ k : ℕ) • m₁ - W.map ι z₀', (W.N T₁).sub_mem ((W.N T₁).smul_of_tower_mem _ hm₁)
      (W.map_N ι g₀.crys g₁.crys _ hz₀'), ?_⟩
    change _ = W.X • ((PD.p ^ k : ℕ) • m₁ - W.map ι z₀')
    rw [smul_sub, ← liftb_map_smul, hz₀e', smul_comm]
  · change (W.γ T₁ ((PD.p ^ k : ℕ) • y₁ - W.map ι y₀) - ((PD.p ^ k : ℕ) • y₁ - W.map ι y₀)) -
      (W.φD T₁ ((PD.p ^ k : ℕ) • (W.X • m₁) - W.map ι z₀) -
        ((PD.p ^ k : ℕ) • (W.X • m₁) - W.map ι z₀)) = 0
    have hγι : W.γ T₁ (W.map ι y₀) = W.map ι (W.γ T₀ y₀) := (W.map_γ ι W.gam y₀).symm
    have hφι : W.φD T₁ (W.map ι z₀) = W.map ι (W.φD T₀ z₀) := (W.map_φ ι z₀).symm
    have h1 : W.map ι ((PD.p ^ k : ℕ) • w) =
        (W.map ι (W.γ T₀ y₀) - W.map ι y₀) - (W.map ι (W.φD T₀ z₀) - W.map ι z₀) := by
      rw [hk', map_sub, map_sub, map_sub]
    rw [map_nsmul, hw] at h1
    rw [map_sub, map_sub, map_nsmul, map_nsmul, hγι, hφι]
    have h3 : ((PD.p ^ k : ℕ) • W.γ T₁ y₁ - W.map ι (W.γ T₀ y₀) - ((PD.p ^ k : ℕ) • y₁ - W.map ι y₀)) -
        ((PD.p ^ k : ℕ) • W.φD T₁ (W.X • m₁) - W.map ι (W.φD T₀ z₀) -
          ((PD.p ^ k : ℕ) • (W.X • m₁) - W.map ι z₀)) =
        (PD.p ^ k : ℕ) • ((W.γ T₁ y₁ - y₁) - (W.φD T₁ (W.X • m₁) - W.X • m₁)) -
          ((W.map ι (W.γ T₀ y₀) - W.map ι y₀) - (W.map ι (W.φD T₀ z₀) - W.map ι z₀)) := by
      rw [smul_sub, smul_sub, smul_sub]
      abel
    rw [h3, h1, sub_self]
  · change W.map π ((PD.p ^ k : ℕ) • y₁ - W.map ι y₀) =
      (((PD.p : ℕ) : ℤ_[ℓ]) ^ (k + e)) • y + (W.φD T₂ 0 - 0)
    rw [map_sub, hπι, map_nsmul, hπy₁, liftb_ns, map_zero, pow_add, mul_smul]
    simp
  · change W.map π ((PD.p ^ k : ℕ) • (W.X • m₁) - W.map ι z₀) =
      (((PD.p : ℕ) : ℤ_[ℓ]) ^ (k + e)) • z + (W.γ T₂ 0 - 0)
    rw [map_sub, hπι, map_nsmul, hπz₁, liftb_ns, map_zero, pow_add, mul_smul]
    simp
end Formalism.MainNotions.LiftingTheory
