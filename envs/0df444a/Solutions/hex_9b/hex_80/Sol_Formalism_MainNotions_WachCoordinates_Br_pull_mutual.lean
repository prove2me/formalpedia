-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.pull_mutual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:22.715786+00:00
-- url     : https://prove2.me/submissions/24ef76ed-158e-45c6-87a0-dd244e480bb4

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_2b.hex_16.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Pp___324e204b7f9e
import Theorems.hex_cd.hex_a2.Thm_Formalism_MainNotions_WachCoordinates_Br_q_mem_Pp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (L : Formalism.ExponentWindows.E.Lat B' n' V) (m h : ZMod n' → ℕ) (hM : ∀ i, L.P5M i (m i))
    (hh : ∀ i, L.FrobeniusCobounded i (h i)) (c : ZMod n') {r : ℕ} (e : Fin r → V)
    (he : Submodule.span (PowerSeries O') (Set.range e) = L.N c) (k : ℕ) :
    ∃ α ∈ Pp B', ∃ β ∈ Pp B', (∀ a, β • L.phiIt c k (e a) ∈ L.N (c + ((k : ℕ) : ZMod n'))) ∧
      ∀ x ∈ L.N (c + ((k : ℕ) : ZMod n')),
        α • x ∈ Submodule.span (PowerSeries O') (Set.range fun a => L.phiIt c k (e a)) := by
  induction k with
  | zero =>
    have h0 : c + ((0 : ℕ) : ZMod n') = c := by simp
    refine ⟨1, one_mem _, 1, one_mem _, fun a => ?_, fun x hx => ?_⟩
    · rw [h0, one_smul, ← he]
      exact Submodule.subset_span ⟨a, rfl⟩
    · rw [h0, ← he] at hx
      rw [one_smul]
      exact hx
  | succ k ih =>
    obtain ⟨α, hα, β, hβ, h1, h2⟩ := ih
    have hi : c + ((k + 1 : ℕ) : ZMod n') - 1 = c + ((k : ℕ) : ZMod n') := by
      push_cast
      ring
    refine ⟨B'.φ α * B'.q ^ h (c + ((k + 1 : ℕ) : ZMod n')), mul_mem (Pp_φ hα) (pow_mem q_mem_Pp _),
      B'.q ^ m (c + ((k + 1 : ℕ) : ZMod n')) * B'.φ β, mul_mem (pow_mem q_mem_Pp _) (Pp_φ hβ),
      fun a => ?_, fun x hx => ?_⟩
    · have h3 := hM (c + ((k + 1 : ℕ) : ZMod n')) (β • L.phiIt c k (e a)) (by rw [hi]; exact h1 a)
      rw [L.φ_semi, smul_smul] at h3
      exact h3
    · have h4 : Submodule.span (PowerSeries O')
          (L.φ (c + ((k + 1 : ℕ) : ZMod n')) '' (L.N (c + ((k + 1 : ℕ) : ZMod n') - 1) : Set V)) ≤
          (Submodule.span (PowerSeries O') (Set.range fun a => L.phiIt c (k + 1) (e a))).comap
            (LinearMap.lsmul (PowerSeries O') V (B'.φ α)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, hi] at hy
        obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun (PowerSeries O')).1 (h2 y hy)
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, ← L.φ_semi, ← hcf, map_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        rw [L.φ_semi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have h5 := h4 (hh _ x hx)
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_smul] at h5
      exact h5
end Formalism.MainNotions.WachCoordinates.Br
