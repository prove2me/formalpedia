-- Prove2me | solution 1 for GlobalTheory.BKGal.UnitModel.isPotential_phi_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:59.154437+00:00
-- url     : https://prove2.me/submissions/b58b3d54-6c65-44aa-a266-397b5962f1e3

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Theorems.hex_5f.hex_9f.Thm_GlobalTheory_BKReal_PiSys_iB_of_mem
import Theorems.hex_55.hex_6c.Thm_GlobalTheory_BKReal_PiSys_iC_of_mem
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_BKReal_toBcris_apply
import Theorems.hex_78.hex_43.Thm_GlobalTheory_BKReal_toW_phi
import Theorems.hex_79.hex_6c.Thm_GlobalTheory_BKReal_toW_toCris_of_mem_L
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_e0.hex_ec.Thm_GlobalTheory_BK_PhiMod_zeta_phi_sub
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.UnitModel
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G]
variable [TameDescentExponentData K l e a]
namespace GlobalTheory.BKGal.UnitModel
theorem _root_.solution {s : G →* GQ l} {η H : ℕ} {D : BKDat O K l e a ι η H} {T : LocLat G ℚ_[l] K O}
    (R : GalDat t ϖ s D T) {m : Vec K a ι} (hm : m ∈ D.Minv) : R.IsPotential (D.phi m - m) 0 := by
  have hL := D.phi_mem_L hm.1
  have hS : D.phi m ∈ D.MMl := D.ext_mono ((A_le_S l e).trans (le_away _ _)) hL
  refine ⟨sub_mem (mem_ME_of_mem_L hL) (mem_ME_of_mem_M hm.1), toW t ϖ D.toPhiMod ⟨m, mem_ME_of_mem_M hm.1⟩, ⟨_, hS⟩,
    R.jB (toBcris t ϖ D.toPhiMod ⟨_, hS⟩), ?_, fun g => ?_, (D.zeta_phi_sub m).symm, ?_, (sub_self _).symm⟩
  · rw [← toW_phi t ϖ D.toPhiMod hm.1, ← map_sub]
    rfl
  · change D.desc.act g (D.phi m) = D.phi m
    rw [D.desc.act_phi, hm.2 g]
  · refine ⟨1, fun i => ϖ.iTot t K (coordL D.toPhiMod _ ⟨_, hL⟩ i), by rw [map_one]; exact isUnit_one, ?_, ?_⟩
    · rw [map_one, one_smul, ← toW_phi t ϖ D.toPhiMod hm.1]
      exact (toW_toCris_of_mem_L t ϖ D.toPhiMod hL (D.ext_mono (A_le_S l e) hL)).1
    · rw [map_one, one_smul]
      refine congrArg _ (funext fun i => ?_)
      rw [toBcris_apply, toB, AlgHom.comp_apply, ← ϖ.iC_of_mem t K, ← ϖ.iB_of_mem t K]
      rfl
end GlobalTheory.BKGal.UnitModel
