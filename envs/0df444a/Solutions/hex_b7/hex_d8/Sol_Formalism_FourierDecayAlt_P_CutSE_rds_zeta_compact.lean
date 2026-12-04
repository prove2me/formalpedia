-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_zeta_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:43.703695+00:00
-- url     : https://prove2.me/submissions/8700826f-240e-4bd1-9e56-8343e4473295

import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_43.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACHaarPos
import Definitions.hex_0d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSFund
import Theorems.hex_d7.hex_69.Thm_Formalism_FourierDecayAlt_P5_Rad_glev_last_uwb
import Theorems.hex_ce.hex_13.Thm_Formalism_FourierDecayAlt_P5_Rad_zetaL_last
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_7d.hex_49.Thm_Formalism_FourierDecayAlt_P_B7_continuous_mulM
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_0b.hex_e4.Thm_Formalism_FourierDecayAlt_P_DiscFubiniVolume_hp1
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_42.hex_87.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_contOn_E
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_bb.hex_10.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_uw_inv_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_14.hex_b0.Thm_Formalism_FourierDecayAlt_P_b2_rank_one_coord
import Theorems.hex_67.hex_75.Thm_Formalism_FourierDecayAlt_P_b2_rank_one_mem
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {Kz : Set ℂ} (hKz : IsCompact Kz)
    (hKzA : Kz ⊆ JCx2.rbO (Tz k r D.z) (Tz k r D.z')) :
    ∃ K' : Set (Mx k r), IsCompact K' ∧ K' ⊆ Qx5.Dp k r D.z D.z' ∧
      ∀ g ∈ Glev k r (Fin.last r), 0 < GGl k r D.z D.z' g → zetaL k r D.z D.z' (Fin.last r) g ∈ Kz → g ∈ K' := by
  have hmem := Formalism.FourierDecayAlt.P.b2_rank_one_mem k r D.z D.z' D.μsec D.z_mem D.z'_mem D.sec
  let SW : Set (Mt k r) := {x | (Matrix.of x : Mx k r) ∈ UWset k r D.z}
  let SW' : Set (Mt k r) := {x | (Matrix.of x : Mx k r) ∈ UWset k r D.z'}
  let F : ℂ × (Mt k r × Mt k r) → Mt k r := fun p =>
    JCx2.rbMul (JCx2.rbMul (p.2.1, JCx2.rbEf k r D.μsec p.1), p.2.2)
  have hF : ∀ p : ℂ × (Mt k r × Mt k r),
      (Matrix.of (F p) : Mx k r) = Matrix.of p.2.1 * NF.muZ k r D.μsec p.1 * Matrix.of p.2.2 := fun p => rfl
  have hSW : IsCompact SW := Formalism.FourierDecayAlt.P.B2x3.compactW k r D.z D.z_mem D.T_pos
  have hSW' : IsCompact SW' := Formalism.FourierDecayAlt.P.B2x3.compactW k r D.z' D.z'_mem D.T'_pos
  have hS : IsCompact (Kz ×ˢ (SW ×ˢ SW')) := hKz.prod (hSW.prod hSW')
  have hEc : ContinuousOn (JCx2.rbEf k r D.μsec) (JCx2.rbO (Tz k r D.z) (Tz k r D.z')) :=
    JCx2.rb_contOn_E fun i j => (D.sec.1 i j).continuousOn
  have hFc : ContinuousOn F (Kz ×ˢ (SW ×ˢ SW')) := by
    have hA : ContinuousOn (fun p : ℂ × (Mt k r × Mt k r) =>
        (p.2.1, JCx2.rbEf k r D.μsec p.1)) (Kz ×ˢ (SW ×ˢ SW')) :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk
        (hEc.comp continuousOn_fst fun p hp => hKzA hp.1)
    have hB : ContinuousOn (fun p : ℂ × (Mt k r × Mt k r) =>
        (JCx2.rbMul (p.2.1, JCx2.rbEf k r D.μsec p.1), p.2.2)) (Kz ×ˢ (SW ×ˢ SW')) :=
      (Formalism.FourierDecayAlt.P.B7.continuous_mulM.comp_continuousOn hA).prodMk
        (continuous_snd.comp continuous_snd).continuousOn
    exact Formalism.FourierDecayAlt.P.B7.continuous_mulM.comp_continuousOn hB
  refine ⟨F '' (Kz ×ˢ (SW ×ˢ SW')), hS.image_of_continuousOn hFc, ?_, ?_⟩
  · rintro g ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    have hζ : Tz k r D.z * Tz k r D.z' < Complex.normSq p.1 := hKzA hp1
    obtain ⟨-, hherm⟩ := hmem p.1 hζ ((Matrix.of p.2.1 : Mx k r)⁻¹) (Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hp2)
      (Matrix.of p.2.2) hp3
    have hinvinv : ((Matrix.of p.2.1 : Mx k r)⁻¹)⁻¹ = Matrix.of p.2.1 :=
      Matrix.inv_eq_right_inv (Formalism.FourierDecayAlt.P.NFRadRedS.uw_inv_mul hp2)
    rw [hinvinv] at hherm
    show 0 < GGl k r D.z D.z' (Matrix.of (F p))
    rw [hF]
    unfold GGl
    rw [P5.Rad.zetaL_last]
    erw [hherm]
    exact sub_pos.2 hζ
  · intro g hg hG hζK
    have hu := P5.Rad.glev_last_uwb hg
    have hζA : Tz k r D.z * Tz k r D.z' < Complex.normSq (herm (Hpk k r) (g.mulVec D.z') D.z) := by
      unfold GGl at hG
      rw [P5.Rad.zetaL_last] at hG
      linarith
    obtain ⟨h, hh, h', hh', hgeq⟩ := Formalism.FourierDecayAlt.P.b2_rank_one_coord k r D.z D.z' D.μsec D.k_pos D.z_mem
      D.z'_mem D.T_pos D.T'_pos D.sec g hu hζA
    rw [P5.Rad.zetaL_last] at hζK
    refine ⟨(herm (Hpk k r) (g.mulVec D.z') D.z, ((h⁻¹ : Mx k r), (h' : Mx k r))),
      ⟨hζK, Formalism.QuantumDeterminants.WeylGroupFacts.uw_inv hh, hh'⟩, ?_⟩
    show (Matrix.of (F _) : Mx k r) = g
    rw [hF]
    exact hgeq.symm
end Formalism.FourierDecayAlt.P.CutSE
