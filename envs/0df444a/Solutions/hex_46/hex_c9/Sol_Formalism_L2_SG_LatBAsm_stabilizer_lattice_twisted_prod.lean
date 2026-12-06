-- Prove2me | solution 1 for Formalism.L2.SG.LatBAsm.stabilizer_lattice_twisted_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:18:05.10153+00:00
-- url     : https://prove2.me/submissions/b619abb9-0875-4980-a477-b930449893ab

import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Theorems.hex_0b.hex_bb.Thm_Formalism_L2_SG_LatBAsm_Iq_ne
import Theorems.hex_35.hex_b6.Thm_Formalism_L2_SG_LatBAsm_exists_sigma
import Theorems.hex_81.hex_90.Thm_Formalism_L2_SG_LatBAsm_factor_q
import Theorems.hex_09.hex_c7.Thm_Formalism_L2_SG_LatBAsm_gS_odd
import Theorems.hex_cd.hex_50.Thm_Formalism_L2_SG_LatBAsm_prod_cfac
import Theorems.hex_0a.hex_c9.Thm_Formalism_L2_SG_LatBAsm_recov_congr
import Theorems.hex_97.hex_a6.Thm_Formalism_L2_SG_LatBAsm_recov_eq
import Theorems.hex_09.hex_7c.Thm_Formalism_L2_SG_Pf_StabIntLat_coordX_Xmat
import Theorems.hex_4d.hex_1c.Thm_Formalism_L2_SG_Pf_StabIntLat_exists_of_coord
import Theorems.hex_51.hex_5e.Thm_Formalism_L2_SG_Pf_StabIntLat_hpr_lt
import Theorems.hex_b6.hex_f8.Thm_Formalism_L2_SG_Pf_StabIntLat_mem_stabInt_iff_twist
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_6c.hex_2f.Thm_P2M_Formalism_L2_SG_LatBAsm__q_le_76145d23a06d
import Theorems.hex_58.hex_eb.Thm_P2M_Formalism_L2_SG_LatBAsm_relIndex__q_125f90a44562
import Theorems.hex_3c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_StabIntLat__A_lowdep_7c4acd213b10
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LatBAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : Formalism.L2.SG.NGCut.StabilizerCovolume.StabilizerLatticeTwistedProduct := by
  intro D X Y u u' hg3 _hP t _ht _hG w _hw
  classical
  have hodd : Odd (Formalism.MainNotions.S.Lat.gS D) := gS_odd hg3
  obtain ⟨σι, hσι⟩ := exists_sigma X
  obtain ⟨v0⟩ : Nonempty (InfinitePlace X.B.I.F) := inferInstance
  refine ⟨hpr w, fun p => Units.mk0 (Iq w p) (Iq_ne w p), Λq w,
    fun p => (Λq w p).relIndex ((Iq w p : Submodule (𝓞 D.host.E) D.host.E)).toAddSubgroup,
    fun p y v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)),
    σι, fun p q h => hpr_lt w h, hσι, fun p a ha => Λq_le w p ha, fun p => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    show (Λq w p).relIndex _ ≠ 0
    rw [relIndex_Λq]
    split_ifs
    · exact pow_ne_zero _ (Formalism.MainNotions.LocalModelPeriodLattices.gS_pos D).ne'
    · exact one_ne_zero
  · intro p x x' h
    show (fun v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) x))) =
      fun v => Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) x'))
    rw [τA_lowdep w p (fun q hq => recov_congr _ x x' q (h q hq))]
  · intro y
    constructor
    · rintro ⟨β, hβ, rfl⟩ p
      obtain ⟨hlo, b, hb, hW⟩ : ((β : Formalism.L2.SG.PairVal.GLR D)) ∈ Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w) := β.2
      have hmem := (mem_stabInt_iff_twist w Y.δ Y.M Y.agree hodd u u' (β : Formalism.L2.SG.PairVal.GLR D) hlo hb hW).mp hβ p
      have hrec : recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) (fun v p => Formalism.L2.SG.Pf.VolPinAsm.phiV X v
          (((ptMat w)⁻¹ * (((β : Formalism.L2.SG.PairVal.GLR D)) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) p.1.1 p.1.2)) =
          coordX w ((ptMat w)⁻¹ * (((β : Formalism.L2.SG.PairVal.GLR D)) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) := by
        funext q
        exact recov_eq _ v0 _ q _ (fun v => rfl)
      refine AddSubgroup.mem_map.mpr ⟨_, hmem, ?_⟩
      funext v
      show 1 * _ = _ - Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) _))
      rw [hrec, one_mul, map_sub]
      rfl
    · intro hy
      have hz : ∀ p, ∃ a : D.host.E, (∀ v, y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v a) ∧
          a - τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) ∈ Λq w p := by
        intro p
        obtain ⟨l, hl, he⟩ := AddSubgroup.mem_map.mp (hy p)
        refine ⟨τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) + l, fun v => ?_, by simpa using hl⟩
        have hv := congrFun he v
        change 1 * Formalism.L2.SG.Pf.VolPinAsm.phiV X v l = y v p -
          Formalism.L2.SG.Pf.VolPinAsm.phiV X v (τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)) at hv
        rw [map_add]
        linear_combination -hv
      have hzv : ∀ p v, y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y p) := by
        intro p v
        obtain ⟨a, ha, -⟩ := hz p
        rw [recov_eq _ v0 y p a ha]
        exact ha v
      have hzL : ∀ p, recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y p -
          τA w p (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y) ∈ Λq w p := by
        intro p
        obtain ⟨a, ha, hl⟩ := hz p
        rw [recov_eq _ v0 y p a ha]
        exact hl
      obtain ⟨β, hlo, hup, hW, hX⟩ := exists_of_coord w (recov (Formalism.L2.SG.Pf.VolPinAsm.phiV X) y)
      refine ⟨⟨β, show β ∈ Formalism.L2.SG.Pf.StabilizerIndexVolumes.StSet (ptMat w) from ⟨hlo, _, hup, hW⟩⟩, ?_, ?_⟩
      · show β ∈ _
        rw [mem_stabInt_iff_twist w Y.δ Y.M Y.agree hodd u u' β hlo hup hW, hX, coordX_Xmat]
        exact hzL
      · funext v p
        show y v p = Formalism.L2.SG.Pf.VolPinAsm.phiV X v
          (((ptMat w)⁻¹ * ((β : Formalism.L2.SG.PairVal.GLR D) : Formalism.L2.SG.PairVal.MatR D) * ptMat w) p.1.1 p.1.2)
        rw [hX, hzv p v]
        congr 1
        exact (congrFun (coordX_Xmat w _) p).symm
  · have := Formalism.MainNotions.LocalModelPeriodLattices.rdE_pos D
    unfold Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
    exact div_nonneg (div_nonneg (div_nonneg Real.pi_pos.le (by linarith)) (Nat.cast_nonneg _)) Real.pi_pos.le
  · exact (Finset.prod_congr rfl fun p _ => factor_q X w p).trans (prod_cfac w)
