-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibD.dict_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:19.918829+00:00
-- url     : https://prove2.me/submissions/881caf02-e3ab-4e44-ae2c-6140301b1f7d

import Mathlib
import Definitions.hex_d9.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DdPowConj
import Definitions.hex_b5.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SgnConjIntUp
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_d6.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdSPow
import Theorems.hex_cf.hex_f4.Thm_Formalism_L2_SG_Pf_FibD_ddPow_conj
import Theorems.hex_49.hex_c6.Thm_Formalism_L2_SG_Pf_FibD_diff_avoid
import Theorems.hex_93.hex_a7.Thm_Formalism_L2_SG_Pf_FibD_lOf_eq
import Theorems.hex_43.hex_a9.Thm_Formalism_L2_SG_Pf_FibD_mem_aaF
import Theorems.hex_be.hex_3c.Thm_Formalism_L2_SG_Pf_FibD_mem_ddS_pow
import Theorems.hex_66.hex_9f.Thm_Formalism_L2_SG_Pf_FibD_sg_entry
import Theorems.hex_09.hex_2e.Thm_Formalism_L2_SG_Pf_FibQ_sgn_conj_intUp
import Theorems.hex_ce.hex_6d.Thm_Formalism_L2_SG_Pf_LocalDenominators_conjF_invol
import Theorems.hex_e5.hex_0c.Thm_Formalism_L2_SG_Pf_StabIntSh_glob_iff
import Theorems.hex_f9.hex_33.Thm_Formalism_L2_SG_Pf_StabIntSh_locGlob
import Theorems.hex_02.hex_07.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeG
import Theorems.hex_2c.hex_e2.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeL
import Theorems.hex_71.hex_99.Thm_Formalism_L2_SG_Pf_StabIntSh_loc_iff
import Theorems.hex_8c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_shapeNZ
import Theorems.hex_e1.hex_8f.Thm_Formalism_L2_SG_Pf_TupGlob_isUpUni_of
import Theorems.hex_15.hex_df.Thm_P2M_Formalism_L2_SG_Pf_FibD__Of_eq_513cffe7d420
import Theorems.hex_4e.hex_4e.Thm_PI_NRCW_ddS_ne_zero
import Theorems.hex_40.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_star_eq_conjF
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
open scoped Classical Matrix
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
theorem solution (Zd : LocDat D) : Formalism.L2.SG.Pf.TupGlob.Dict Zd := by
  intro A B hA hB hloc
  have hAu : IsLoUni A := fun i j => ⟨hA.2 i j, fun h => h ▸ hA.1 i⟩
  have hBu : IsUpUni B := Formalism.L2.SG.Pf.TupGlob.isUpUni_of hB
  have hsh : ∀ p, Formalism.L2.SG.Pf.StabIntSh.LocEntryShape D p A B := fun p =>
    (Formalism.L2.SG.Pf.StabIntSh.loc_iff Formalism.L2.SG.Pf.StabIntSh.locShapeL Formalism.L2.SG.Pf.StabIntSh.locShapeG (p := p)
      Zd.agree hAu hBu).1
      ⟨by rw [lOf_eq]; exact (hloc p).1, by rw [ρOf_eq]; exact Formalism.L2.SG.Pf.FibQ.sgn_conj_intUp Zd p (hloc p).2⟩
  have hES := (Formalism.L2.SG.Pf.StabIntSh.glob_iff Formalism.L2.SG.Pf.StabIntSh.locGlob Formalism.L2.SG.Pf.StabIntSh.shapeNZ A B).1 hsh
  refine ⟨fun c b hcb x hx => ?_, fun c b hcb x hx => ?_, fun P hP c b => ?_⟩
  · rw [Matrix.conjTranspose_apply, PI.UnitaryGroupMassFormula.CntFormula.star_eq_conjF]
    exact mem_aaF hcb hx (ddPow_conj Zd (by have := b.isLt; omega) (hES b c hcb).1)
  · rw [sg_entry]
    exact mem_aaF hcb hx (hES b c hcb).2.1
  · rcases lt_trichotomy c b with h | h | h
    · have hq := (hES b c h).2.2
      unfold Formalism.L2.SG.Pf.StabIntSh.qdPow Formalism.L2.SG.Pf.StabIntSh.qq at hq
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.mem_singleton_mul] at hq
      obtain ⟨z, hz, hzy⟩ := hq
      obtain ⟨t, ht, htP⟩ := diff_avoid P hP
      have hk : b.val - c.val ≤ D.R.rS := by have := b.isLt; omega
      have hz' := ddPow_conj Zd hk hz
      have hprod := FractionalIdeal.mul_mem_mul (mem_ddS_pow t ht (b.val - c.val)) hz'
      unfold Formalism.L2.SG.Pf.StabIntSh.ddPow at hprod
      rw [← zpow_natCast, ← zpow_add₀ (PI.NRCW.ddS_ne_zero D), add_neg_cancel, zpow_zero] at hprod
      obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 hprod
      refine ⟨(algebraMap (𝓞 D.host.F) (𝓞 D.host.E) t) ^ (b.val - c.val), fun hs => htP (P.isPrime.mem_of_pow_mem _ hs),
        o, ?_⟩
      rw [Matrix.conjTranspose_apply, PI.UnitaryGroupMassFormula.CntFormula.star_eq_conjF, sg_entry]
      have e1 : D.conjF (A b c) - Formalism.L2.SG.Pf.StabIntSh.bt D B c b =
          D.conjF (algebraMap (𝓞 D.host.E) D.host.E ((gS D : ℕ) : 𝓞 D.host.E) * z) := by
        have := congrArg D.conjF hzy
        simpa only [map_sub, Formalism.L2.SG.Pf.LocalDenominators.conjF_invol] using this
      rw [e1, map_mul, map_natCast, map_natCast, mul_left_comm, ← ho]
    · subst h
      refine ⟨1, fun h1 => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), 0, ?_⟩
      rw [Matrix.conjTranspose_apply, sg_entry]
      simp [Formalism.L2.SG.Pf.StabIntSh.bt, hA.1 c, hB.1 c, ← pow_add, ← two_mul, pow_mul]
    · refine ⟨1, fun h1 => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), 0, ?_⟩
      rw [Matrix.conjTranspose_apply, sg_entry]
      simp [Formalism.L2.SG.Pf.StabIntSh.bt, hA.2 b c h, hB.2 b c h]
