-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:33:15.384323+00:00
-- url     : https://prove2.me/submissions/db749a84-09d0-4dc6-8e07-e4e58a3fce93

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_4d.hex_2a.Thm_CrystallineSemistableComparison_B_clAct_d
import Theorems.hex_73.hex_64.Thm_CrystallineSemistableComparison_B_cl_mem_of_pow
import Theorems.hex_80.hex_b9.Thm_CrystallineSemistableComparison_B_ClD_aug_act
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open CrystallineSemistableComparison.B.ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution : (cx G).ResUpTo 1 (aug G D.ε) := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun z hz => ?_, fun p z hz => ?_⟩
  · funext s
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (G.map (GlobalTheory.CatH.toLast i s)).hom (D.ε _ x) = 0
    rw [Fin.sum_univ_two, D.hε, D.hε]
    simp
  · rw [one_smul]
    refine (Submodule.mem_bot R).1 (cl_mem_of_pow D.ρ₀ ⊥ (fun a v hv => by
      rw [(Submodule.mem_bot R).1 hv, map_zero]; exact Submodule.zero_mem _) D.f D.span x fun k => ?_)
    obtain ⟨n, hn⟩ := D.ker (sng k) x (congrFun hx (ComposableArrows.mk₀ (sng k)))
    have hn' : D.ρ₀ ((∏ j ∈ ({k} : Finset (Fin m)), D.f j) ^ n) x = 0 := hn
    rw [Finset.prod_singleton] at hn'
    exact ⟨n, (Submodule.mem_bot R).2 hn'⟩
  · obtain ⟨x, hx⟩ := cl_mem_of_pow (clAct G D.ρ 0) (LinearMap.range (aug G D.ε))
      (by rintro a _ ⟨x, rfl⟩; exact ⟨D.ρ₀ a x, (D.aug_act a x).symm⟩) D.f D.span z (D.h0 z hz)
    exact ⟨x, by rw [hx, one_smul]⟩
  · obtain ⟨x, hx⟩ := cl_mem_of_pow (clAct G D.ρ (p + 1)) (LinearMap.range (d G p))
      (by rintro a _ ⟨x, rfl⟩; exact ⟨clAct G D.ρ p a x, clAct_d G D.ρ D.hρ p a x⟩) D.f D.span z (D.hi p z hz)
    exact ⟨x, by rw [hx, one_smul]⟩
end CrystallineSemistableComparison.B.ClD
