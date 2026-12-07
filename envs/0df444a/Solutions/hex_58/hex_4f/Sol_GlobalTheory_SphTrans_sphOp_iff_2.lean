-- Prove2me | solution 2 for GlobalTheory.SphTrans.sphOp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:24:03.607901+00:00
-- url     : https://prove2.me/submissions/196350ac-3342-4d54-85ae-c2c0ff5e6c99

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_5c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentPreservesLatticeHat
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Theorems.hex_0f.hex_c9.Thm_GlobalTheory_SphTrans_lamHat_loc
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SphTrans_transfer
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_HeckeTrans_conj_inv
import Theorems.hex_0e.hex_9b.Thm_GlobalTheory_HeckeTrans_finE_unswap
import Theorems.hex_1e.hex_84.Thm_GlobalTheory_HeckeTrans_frame_inv
import Theorems.hex_18.hex_06.Thm_GlobalTheory_HeckeTrans_lat_inv
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_HeckeTrans_map_conj
import Theorems.hex_e4.hex_9e.Thm_GlobalTheory_HeckeTrans_map_mul_one
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_HeckeTrans_mulVec_map_inv
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_HeckeTrans_swap_unswap
import Theorems.hex_10.hex_7b.Thm_GlobalTheory_HeckeTrans_transfer
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_a0.hex_5f.Thm_GlobalTheory_LatLoc_lamHat_loc
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
open GlobalTheory GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.SphTrans
theorem _root_.solution : ∀ {D : D7} (V V' : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (β' : GL (Fin V'.rank) (Lev.EAf D)) (Pg : Finset (Pl D.host.E)) (j : Matrix (Fin V'.rank) (Fin V.rank) (Lev.EAf D)) (Φ : GfC V ≃ₜ* GfC V') (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)) (N N' : ℕ), IsBaseFrame V β Λ N → IsBaseFrame V' β' Λ' N' → GlobalTheory.CuspMult.IsFinIso V V' β β' Pg j Φ → ∀ (P : Pl D.host.E), ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ((N' : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ∀ (d : List ℤ) (B : Finset (GfC V)), GlobalTheory.Hk3.SphOp V P d (B.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ GlobalTheory.Hk3.SphOp V' P d ((B.map Φ.toEquiv.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro D V V' β β' Pg j Φ Λ Λ' N N' hB hB' hI P hN hN' d B
  obtain ⟨hr, u, hu, -⟩ := hI.frame
  obtain ⟨⟨j', h1, h2⟩, hlat⟩ := frame_inv (Formalism.L2.Herm.intAf D.host.F D.host.E) β β' (finCongr hr)
    (intGL D.host.F D.host.E V'.rank u) u.val (u⁻¹).val rfl rfl j hu
  have h1' := map_mul_one (unswap D) h1
  have h2' := map_mul_one (unswap D) h2
  have hc : ∀ g : GfC V, HMul.hMul (finMat D.sp.cm.sig V'.gram (Φ g : GA D V')) (j.map (unswap D)) =
      HMul.hMul (j.map (unswap D)) (finMat D.sp.cm.sig V.gram (g : GA D V)) := fun g => by
    have hc := map_conj (unswap D) (hI.conj g)
    rwa [finE_unswap, finE_unswap] at hc
  obtain ⟨-, -, T3, -⟩ := GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V
  have hff : ∀ e f, IsPrimeIdem P e f → f * f = f := fun e f h => (T3 P e f h).1
  have hL : ∀ e f, IsPrimeIdem P e f → ∀ y, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V ↔
      finPart D f • (j.map (unswap D)).mulVec y ∈ Formalism.L2.NTheta.LamHat V' := by
    intro e f he y
    refine ((lamHat_loc V β Λ N hB hN he (hff e f he) y).2.trans (hlat _)).trans
      (Iff.trans ?_ (lamHat_loc V' β' Λ' N' hB' hN' he (hff e f he) _).2.symm)
    rw [mulVec_map_inv (unswap D) (swapAE D) swap_unswap]
  have loc : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V :=
    fun e f he y => (lamHat_loc V β Λ N hB hN he (hff e f he) y).1
  have loc' : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V', finPart D f • y ∈ Formalism.L2.NTheta.LamHat V' :=
    fun e f he y => (lamHat_loc V' β' Λ' N' hB' hN' he (hff e f he) y).1
  have hRR : ∀ k : GfC V, (k : GA D V) ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
      (Φ k : GA D V') ∈ (B.map Φ.toEquiv.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ := fun k =>
    (Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : GfC V ↪ GA D V)).trans
      ((Finset.mem_map' Φ.toEquiv.toEmbedding).symm.trans
        (Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : GfC V' ↪ GA D V')).symm)
  constructor
  · refine transfer hr.symm _ _ h1' h2' Φ.toMulEquiv hc hL loc loc' (fun k hk => ?_) hRR
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hk
    exact g.2
  · refine transfer hr _ _ h2' h1' Φ.toMulEquiv.symm (fun g => ?_) (fun e f he => lat_inv h1' (hL e f he)) loc' loc
      (fun k hk => ?_) (fun k => ?_)
    · obtain ⟨g, rfl⟩ := Φ.toMulEquiv.surjective g
      rw [MulEquiv.symm_apply_apply]
      exact conj_inv h1' h2' (hc g)
    · obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hk
      exact g.2
    · obtain ⟨g, rfl⟩ := Φ.toMulEquiv.surjective k
      rw [MulEquiv.symm_apply_apply]
      exact (hRR g).symm
end GlobalTheory.SphTrans
