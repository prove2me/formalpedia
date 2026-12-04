-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.h0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:11:12.200188+00:00
-- url     : https://prove2.me/submissions/3d67fce2-5167-440f-95cd-35403e6a2f82

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_f4.hex_87.Thm_CrystallineSemistableComparison_B_cl_unif
import Theorems.hex_75.hex_a4.Thm_CrystallineSemistableComparison_B_cl_mm
import Theorems.hex_40.hex_2f.Thm_CrystallineSemistableComparison_B_cl_res
import Theorems.hex_06.hex_e3.Thm_P2M_CrystallineSemistableComparison_B_cl__d_7403dd20d39c
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_80.hex_b9.Thm_CrystallineSemistableComparison_B_ClD_aug_act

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
theorem _root_.solution (z : Cn G 0) (hz : d G 0 z = 0) (k : Fin m) :
    ∃ n : ℕ, clAct G D.ρ 0 (D.f k ^ n) z ∈ LinearMap.range (aug G D.ε) := by
  have hL := cl_res G k
  obtain ⟨y, hy⟩ := hL.2.2.1 (clα G k 0 z) (by rw [clα_d, hz, map_zero])
  rw [one_smul] at hy
  obtain ⟨n, x, hx⟩ := D.surj (sng k) y
  have hx' : D.ρ (sng k) ((∏ j ∈ ({k} : Finset (Fin m)), D.f j) ^ n) y = D.ε (sng k) x := hx
  rw [Finset.prod_singleton] at hx'
  have hw : ∀ s : ComposableArrows (NE m) 0,
      (G.map (leIns k _)).hom ((clAct G D.ρ 0 (D.f k ^ n) z - aug G D.ε x) s) = 0 := by
    intro s
    have h1 : (G.map (leIns k (s.obj (Fin.last 0)))).hom (z s) = (G.map (sngLe k (s.obj (Fin.last 0)))).hom y :=
      (congrFun hy s).symm
    show (G.map (leIns k _)).hom (D.ρ _ (D.f k ^ n) (z s) - D.ε _ x) = 0
    rw [map_sub, D.hρ, h1, ← D.hρ, hx', D.hε, D.hε, sub_self]
  obtain ⟨N2, hN2⟩ := cl_unif (fun (s : ComposableArrows (NE m) 0) N =>
      D.ρ _ (D.f k ^ N) ((clAct G D.ρ 0 (D.f k ^ n) z - aug G D.ε x) s) = 0)
    (fun s a b hab hx => by
      rw [← Nat.sub_add_cancel hab, pow_add, ← cl_mm, hx, map_zero])
    (fun s => D.e2 k _ _ (hw s))
  refine ⟨N2 + n, D.ρ₀ (D.f k ^ N2) x, ?_⟩
  have h3 : clAct G D.ρ 0 (D.f k ^ N2) (clAct G D.ρ 0 (D.f k ^ n) z - aug G D.ε x) = 0 := funext hN2
  rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← map_mul, ← pow_add, D.aug_act] at h3
  exact h3.symm
end CrystallineSemistableComparison.B.ClD
