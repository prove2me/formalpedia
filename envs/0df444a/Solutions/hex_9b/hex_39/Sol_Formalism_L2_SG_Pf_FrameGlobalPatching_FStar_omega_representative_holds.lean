-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omega_representative_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:49:24.447816+00:00
-- url     : https://prove2.me/submissions/49e10e0f-fa47-4a4b-8f31-f0752a742ca6

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_05.hex_a3.Thm_Formalism_L2_SG_Corank_finrank_VS
import Theorems.hex_89.hex_78.Thm_Formalism_L2_SG_Corank_tu_ne_zero
import Theorems.hex_d0.hex_73.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_inv_dc
import Theorems.hex_ed.hex_b7.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_inv_eqv
import Theorems.hex_66.hex_9f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_pair_core
import Theorems.hex_ea.hex_89.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_qu_dc
import Theorems.hex_9f.hex_98.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_qu_of_det
import Theorems.hex_d3.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omRep_repF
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open OmR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
theorem solution : OmRep u u' F0 what₂ := by
  intro hrows γ Z _ hdγ _ F' hP Ω' Ωγ h' hγ
  obtain ⟨-, γ', ⟨p, hp1, hp2, hpS⟩, hrep⟩ := hP
  have hrepγ := omRep_repF γ
  obtain ⟨lam, mem, cls⟩ := γ
  obtain ⟨lam', mem', cls'⟩ := γ'
  simp only [Corank.Pair.pfst] at hp1
  simp only [Corank.Pair.psnd] at hp2
  cases hp1
  cases hp2
  obtain ⟨hPγ, eγ⟩ := hrepγ
  obtain ⟨hP', e'⟩ := hrep
  have r1 := Quot.eqvGen_exact eγ
  have r2 := Quot.eqvGen_exact e'
  have hRL := hrows.1 p.lam p.mem
  have hΛ : Submodule.IsLattice D.host.E p.lam := hRL.2.1.1
  have hLF : IsLift p.lam (lf D F0) := hRL.2.1.2.2.1

  have i1 := (inv_eqv r1 (Inv (lf D F0) Ωγ) fun _ _ h => inv_dc h).1 ⟨Ωγ, hγ, by simp⟩
  have q1 := (inv_eqv r1 (QU (lf D F0)) fun _ _ h => qu_dc h).1 (qu_of_det _ _ hdγ)

  have i2 := (inv_eqv r2 (Inv (lf D F0) Ω') fun _ _ h => inv_dc h).1 ⟨Ω', h', by simp⟩
  obtain ⟨v', hv', hv'γ⟩ := i1
  obtain ⟨v'', hv'', hv''Ω⟩ := i2
  obtain ⟨w, hw, hw''⟩ := pair_core hΛ (lf D F0) p.fst.1 p.snd.1 p.beta D.R.k hLF p.fst.2.1 p.snd.2.1 p.G_fst
    (Corank.finrank_VS D) (Corank.tu_ne_zero u) hpS.1 hpS.2 hv''
  have e : v' = w := sub_eq_zero.1 (q1 _ (Submodule.sub_mem _ hv'.1 hw.1) fun a => by
    rw [map_sub, hv'.2, hw.2, sub_self])
  subst e
  have : Ω' - Ωγ = (v' - Ωγ) + (v'' - v') - (v'' - Ω') := by abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.add_mem _ hv'γ hw'') hv''Ω
