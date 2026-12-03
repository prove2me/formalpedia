-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.isLattice_of_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:11:33.657145+00:00
-- url     : https://prove2.me/submissions/3201adf4-7b18-48de-8c82-69510e38f7cf

import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0f.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Br_finiteAdeleRing_nontrivial
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_20.hex_dc.Thm_Formalism_UG_P_inclE_injective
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution (Lb Lc : Submodule (𝓞 E) (Fin n → E)) (hfin : Module.Finite (𝓞 E) Lb)
    (hspan : Submodule.span E (Lb : Set (Fin n → E)) = ⊤) (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (hy : ∀ x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F,
      x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Lc ↔
      (y⁻¹).1 *ᵥ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Lb) :
    Submodule.IsLattice E Lc := by
  have hN := Formalism.UG.P.global_lattice_isLattice_holds F E (Fin n) Lb hfin hspan y
  have hle : Lc ≤ Formalism.UG.CS.globLat y Lb := fun z hz => (hy _).1 (Submodule.subset_span ⟨z, hz, rfl⟩)
  have hfg : Lc.FG := by
    have : IsNoetherian (𝓞 E) (Formalism.UG.CS.globLat y Lb) := isNoetherian_of_fg_of_noetherian _ hN.fg
    exact isNoetherian_submodule.1 this Lc hle
  refine ⟨hfg, ?_⟩
  by_contra hne
  obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  set ι : E →+* E ⊗[F] FiniteAdeleRing (𝓞 F) F := inclE (F := F) (FiniteAdeleRing (𝓞 F) F) with hι
  set a : Fin n → E := fun i => f (fun j => if i = j then 1 else 0) with ha
  have hfa : ∀ x : Fin n → E, f x = ∑ i, a i * x i := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  set aA : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F := fun i => ι (a i) with haA
  have hdot : ∀ z : Fin n → E, aA ⬝ᵥ (fun i => ι (z i)) = ι (f z) := by
    intro z
    rw [hfa, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul ι _ _).symm
  have c1 : ∀ x ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F)
      (tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) Lc, aA ⬝ᵥ x = 0 := by
    intro x hx
    unfold latS at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      have h0 : f z = 0 := hfk (Submodule.subset_span hz)
      exact (hdot z).trans (by rw [h0, map_zero])
    | zero => exact dotProduct_zero _
    | add x x' _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
    | smul s x _ h1 =>
      rw [Subring.smul_def, dotProduct_smul, h1, smul_zero]
  have c2 : ∀ z ∈ Lb, (aA ᵥ* y.1) ⬝ᵥ (fun i => ι (z i)) = 0 := by
    intro z hz
    rw [← Matrix.dotProduct_mulVec]
    refine c1 _ ((hy _).2 ?_)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  have c3 : ∀ z : Fin n → E, (aA ᵥ* y.1) ⬝ᵥ (fun i => ι (z i)) = 0 := by
    intro z
    have hz : z ∈ Submodule.span E (Lb : Set (Fin n → E)) := by rw [hspan]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => exact c2 z hz
    | zero =>
      have : (fun i => ι ((0 : Fin n → E) i)) = 0 := by funext i; exact map_zero ι
      rw [this, dotProduct_zero]
    | add z z' _ _ h1 h2 =>
      have : (fun i => ι ((z + z') i)) = (fun i => ι (z i)) + fun i => ι (z' i) := by funext i; exact map_add ι _ _
      rw [this, dotProduct_add, h1, h2, add_zero]
    | smul e z _ h1 =>
      have : (fun i => ι ((e • z) i)) = ι e • fun i => ι (z i) := by funext i; exact map_mul ι _ _
      rw [this, dotProduct_smul, h1, smul_zero]
  have c4 : aA ᵥ* y.1 = 0 := by
    funext j
    have h := c3 (Pi.single j 1)
    have e : (fun i => ι ((Pi.single j (1 : E) : Fin n → E) i)) = Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, map_zero]
    rw [e, dotProduct_single, mul_one] at h
    exact h
  have c5 : aA = 0 := by
    have h := congrArg (fun r => r ᵥ* (y⁻¹).1) c4
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h
    rwa [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at h
  have hnt : Nontrivial (FiniteAdeleRing (𝓞 F) F) := Formalism.L2.GlobalTheoryTheory.Br.finiteAdeleRing_nontrivial (F := F)
  have c6 : ∀ i, a i = 0 := fun i =>
    Formalism.UG.P.inclE_injective F E (FiniteAdeleRing (𝓞 F) F) ((congrFun c5 i).trans (map_zero ι).symm)
  refine LinearMap.ext fun x => ?_
  rw [hfa, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [c6 i, zero_mul]
end Formalism.MainNotions.G.ChF
