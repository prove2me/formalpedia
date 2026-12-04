-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.allStartSelf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:30:38.422565+00:00
-- url     : https://prove2.me/submissions/71da43f8-3ec4-4cd0-845e-0b8e93c587a7

import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_31.hex_f9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallMain
import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_3b.hex_94.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePStartSelf
import Theorems.hex_ae.hex_41.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_lim_endo
import Theorems.hex_f9.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_lin_of_lim
import Theorems.hex_8c.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_StartSelf_subst_lg_comp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_2a.hex_89.Thm_Formalism_L2_FormalSeriesBounds_AllStart_coeff_one_subst
import Theorems.hex_29.hex_9c.Thm_Formalism_L2_FormalSeriesBounds_AllStart_linAct_sum
import Theorems.hex_df.hex_44.Thm_Formalism_L2_FormalSeriesBounds_InL_sub
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_e3.hex_28.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mono
import Theorems.hex_85.hex_13.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_sum
import Theorems.hex_ee.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_mono
import Theorems.hex_e0.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_comp1
import Theorems.hex_37.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_sub
import Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
import Theorems.hex_49.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_sub
import Theorems.hex_b1.hex_72.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_subst
import Theorems.hex_1d.hex_4c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_of_nat
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol
import Theorems.hex_df.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_subst_singlePointUncurry
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0 RowTiePProj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hLie : ProjLieSelfSt) : AllStartSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p g w hw
  obtain ⟨ε, hε, hε1, hεx⟩ := p.em_unr

  obtain ⟨E, hEI, hE0, hEhom, hET⟩ := StartSelf.lim_endo Y p.em p.em_int p.hd p.em_conj ε hε hεx (fun _ => 1)
    (fun N a => by rw [sub_self, map_zero]; exact VF.Ge.zero _)
  have hElim : ∀ (N : ℕ) i μ, ∃ n0 : ℕ, ∀ n ≥ n0,
      V.Ge N (MvPowerSeries.coeff μ (E i) - MvPowerSeries.coeff μ (Y.B.A.act (ε ^ V.l ^ n) i)) := by
    intro N i μ
    obtain ⟨n0, h⟩ := hET i μ N
    exact ⟨n0, fun n hn => by simpa only [one_mul] using h n hn⟩
  have hEfix : ∀ c, linAct E (p.e c) = p.e c := fun c => by
    have h := StartSelf.lin_of_lim Y p (fun _ => 1) ε hε1 (fun _ => 1)
      (fun a => by simp only [map_one]; exact tends_const 1) E hET c
    rwa [one_smul] at h
  have hEspan := hLie C V O dd Y d I0 p ε hε hε1 hεx E hElim

  choose Mm hMm using fun N : ℕ => p.gm_lim (N + 1)
  have hΦ : ∀ col : Fin 2, ∃ φ : Pt C 1 dd, (∀ i, IntS V (φ i)) ∧ (∀ i, MvPowerSeries.constantCoeff (φ i) = 0) ∧
      (comp1 φ (addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C (n := 2) dd 1)) =
        addOf Y.B.G.F (comp1 φ (pt C (n := 2) dd 0)) (comp1 φ (pt C (n := 2) dd 1))) ∧
      ∀ c, linAct φ (p.e c) = p.gm (p.ty0 c) col g • p.e c := by
    intro col
    have hM : ∀ (N : ℕ) a, V.Ge ((N + 1 : ℕ) : ℝ) (p.em a (Mm (N + 1) col g - Mm N col g)) := by
      intro N a
      have e2 : p.em a (Mm (N + 1) col g - Mm N col g) =
          (p.gm a col g - p.em a (Mm N col g)) - (p.gm a col g - p.em a (Mm (N + 1) col g)) := by
        rw [map_sub]; ring
      rw [e2]
      exact (hMm N a col g).sub ((hMm (N + 1) a col g).mono (by push_cast; linarith))
    obtain ⟨φ, hφI, hφ0, hφhom, hφT⟩ := StartSelf.lim_endo Y p.em p.em_int p.hd p.em_conj ε hε hεx
      (fun N => Mm N col g) hM
    refine ⟨φ, hφI, hφ0, hφhom, fun c => StartSelf.lin_of_lim Y p (fun N => Mm N col g) ε hε1
      (fun a => p.gm a col g) (fun a => tends_of_nat fun N => ⟨N, fun n hn => (hMm n a col g).mono ?_⟩) φ hφT c⟩
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  choose Φ hΦI hΦ0 hΦhom hΦlin using hΦ

  let v : Fin dd → C := ∑ c, w c • p.e c
  have hvI : ∀ j, V.Ge 0 (v j) := fun j => by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact VF.Ge.sum fun c _ => (hw c).mul_int (p.e_int c j)
  let P : Fin 1 × Fin dd → PowerSeries C := fun q => MvPowerSeries.C (v q.2) * MvPowerSeries.X ()
  have hP0 : ∀ q, MvPowerSeries.constantCoeff (P q) = 0 := fun q => by simp [P]
  have hPI : ∀ q, IntS V (P q) := fun q μ => by
    simp only [P, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    split_ifs
    · rw [mul_one]; exact hvI q.2
    · rw [mul_zero]; exact VF.Ge.zero 0
  have hPS := MvPowerSeries.hasSubst_of_constantCoeff_zero hP0
  let a : ℕ → Fin dd → C := fun n j => PowerSeries.coeff n (MvPowerSeries.subst P (Y.lg j))
  have ha1 : ∀ j, a 1 j = v j := fun j => by
    show MvPowerSeries.coeff (Finsupp.single () 1) (MvPowerSeries.subst P (Y.lg j)) = v j
    have e1 : Y.lg j = MvPowerSeries.X ((0 : Fin 1), j) + (Y.lg j - MvPowerSeries.X ((0 : Fin 1), j)) := by ring
    have h0 := AllStart.coeff_one_subst (Y.lg j - MvPowerSeries.X ((0 : Fin 1), j))
      (fun μ hμ => by rw [map_sub, Y.lg_lin j μ hμ, sub_self]) P hP0
    rw [e1, MvPowerSeries.subst_add hPS, MvPowerSeries.subst_X hPS, map_add, h0, add_zero]
    simp [P, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  let b : ℕ → I0 → C := fun n => Classical.choose (hEspan (a n))
  have hb : ∀ n, linAct E (a n) = ∑ c, b n c • p.e c := fun n => Classical.choose_spec (hEspan (a n))
  let Linl : ℕ → I0 → C := fun n c => if n = 1 then w c else b n c
  have hEa : ∀ n, linAct E (a n) = ∑ c, Linl n c • p.e c := by
    intro n
    by_cases hn : n = 1
    · subst hn
      rw [show a 1 = v from funext ha1]
      show linAct E (∑ c, w c • p.e c) = _
      rw [AllStart.linAct_sum]
      exact Finset.sum_congr rfl fun c _ => by simp only [Linl, if_pos rfl, hEfix c]
    · rw [hb n]
      simp only [Linl, if_neg hn]
  have hkey : ∀ n (col : Fin 2) x, ∑ j, OActLog.linM (Φ col) x j * ∑ k, OActLog.linM E j k * a n k =
      ∑ c, (Y.rawSelf p).u g c (col, x) * Linl n c := by
    intro n col x
    have hl : ∑ j, OActLog.linM (Φ col) x j * ∑ k, OActLog.linM E j k * a n k =
        linAct (Φ col) (linAct E (a n)) x := rfl
    rw [hl, hEa n, AllStart.linAct_sum]
    simp only [hΦlin col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => by
      show _ = p.gm (p.ty0 c) col g * p.e c x * Linl n c
      ring

  let Q : Fin 1 × Fin dd → PowerSeries C := fun q => MvPowerSeries.subst P (E q.2)
  have hQ0 : ∀ q, MvPowerSeries.constantCoeff (Q q) = 0 := fun q => constantCoeff_subst_zero hP0 (hE0 q.2)
  have hQI : ∀ q, IntS V (Q q) := fun q => IntS.subst hP0 hPI (hEI q.2)
  let Γ : Fin 2 × Fin dd → PowerSeries C := fun y => MvPowerSeries.subst Q (Φ y.1 y.2)
  have hΓ0 : ∀ y, MvPowerSeries.constantCoeff (Γ y) = 0 := fun y => constantCoeff_subst_zero hQ0 (hΦ0 y.1 y.2)
  have hΓ : IsCv V Γ := fun y => ⟨hΓ0 y, fun n => IntS.subst hQ0 hQI (hΦI y.1 y.2) (Finsupp.single () n)⟩
  have hlog : ∀ y, alongCv Γ ((Y.rawSelf p).lg y) =
      ∑ c, (Y.rawSelf p).u g c y • PowerSeries.mk (fun n => Linl n c) := by
    rintro ⟨col, x⟩
    have h1 : alongCv Γ ((Y.rawSelf p).lg (col, x)) =
        MvPowerSeries.subst (fun q : Fin 1 × Fin dd => MvPowerSeries.subst Q (Φ col q.2)) (Y.lg x) := by
      show MvPowerSeries.subst Γ (inCol col (un1 (Y.lg x))) = _
      rw [subst_inCol hΓ0, subst_singlePointUncurry (fun i => hΓ0 (col, i))]
    have h2 : ∀ j, MvPowerSeries.subst Q (Y.lg j) = ∑ k, OActLog.linM E j k • MvPowerSeries.subst P (Y.lg k) :=
      fun j => StartSelf.subst_lg_comp Y E hE0 hEhom P hP0 j
    rw [h1, StartSelf.subst_lg_comp Y (Φ col) (hΦ0 col) (hΦhom col) Q hQ0 x]
    simp only [h2]
    refine PowerSeries.ext fun n => ?_
    simp only [map_sum, map_smul, smul_eq_mul, PowerSeries.coeff_mk]
    exact hkey n col x
  let RHS : I0 → PowerSeries C := fun q =>
    (0 : PowerSeries C) - alongCv Γ ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) q)) +
      ∑ c : I0, if (Y.rawSelf p).ty g c = (Y.rawSelf p).ty (1 - g) q then
        (Y.rawSelf p).sg1 ((Y.rawSelf p).u g c) ((Y.rawSelf p).u (1 - g) q) • PowerSeries.mk (fun n => Linl n c) else 0
  let L : ℕ → I0 ⊕ I0 → C := fun n k => Sum.elim (fun c => Linl n c) (fun q => PowerSeries.coeff n (RHS q)) k
  refine ⟨L, ⟨Γ, fun _ => 0, hΓ, fun q => ⟨by simp, fun n => by simpa using VF.Ge.zero (V := V) 0⟩, hlog, ?_⟩, ?_⟩
  · intro q
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk]
    rfl
  · intro c
    show (if 1 = 1 then w c else b 1 c) = w c
    rw [if_pos rfl]
end Formalism.L2.FormalSeriesBounds
