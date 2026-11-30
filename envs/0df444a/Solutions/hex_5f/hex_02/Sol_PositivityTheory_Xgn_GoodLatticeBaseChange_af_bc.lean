-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.af_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:02:12.452582+00:00
-- url     : https://prove2.me/submissions/1bdb484d-fdc5-434a-81b6-01ec93df5d64

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_5e.hex_b1.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_af
import Theorems.hex_fd.hex_45.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_af_retract
import Theorems.hex_2f.hex_66.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_isBC
import Theorems.hex_ba.hex_2f.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_eq_sum
import Theorems.hex_45.hex_3d.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_linMap_bc
import Theorems.hex_2a.hex_43.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_first_lattice_base_change
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  (R : Subalgebra o Ω) (RC : Subalgebra o C)
variable {F : Type} [Zero F] [Fintype F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (p : ℕ)
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution [One F] (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) (χ : F → Ω) (h0 : χ 0 = 0)
    (h1 : χ 1 = 1) (hS : Summand (D.l1 R p) (LinearMap.range (linMap n χ))) :
    (D.bc RC).af RC p (fun a => algebraMap Ω C (χ a)) = spanOver RC (bcMap Ω C _ '' D.af R p χ) := by
  obtain ⟨π, a1, a2⟩ := af_retract R D p χ h0 h1 hS
  obtain ⟨τ, hτ⟩ : ∃ τ : ((Fin n → F) → C) →ₗ[C] (Fin n → C),
      ∀ v, τ (bcMap Ω C _ v) = bcMap Ω C _ (π v) :=
    ⟨(isBC _).lift (bcMap Ω C _ ∘ₗ π), fun v => (isBC _).lift_eq _ v⟩
  ext w
  rw [mem_af, first_lattice_base_change R RC D p hR]
  constructor
  · intro hw
    have hid : τ (linMap n (fun a => algebraMap Ω C (χ a)) w) = w := by
      have h := eq_sum w (1 : Ω)
      rw [map_one, one_smul] at h
      rw [h, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, linMap_bc, hτ, a1]
    rw [← hid]
    refine map_mem τ ?_ hw
    rintro _ ⟨v, hv, rfl⟩
    rw [hτ]
    exact mem_span ⟨_, a2 v hv, rfl⟩
  · intro hw
    refine map_mem _ ?_ hw
    rintro _ ⟨v, hv, rfl⟩
    rw [linMap_bc]
    exact mem_span ⟨_, hv, rfl⟩
end PositivityTheory.Xgn.GoodLatticeBaseChange
