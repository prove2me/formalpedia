-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.generator_mem_local_lattice_backward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:01.725135+00:00
-- url     : https://prove2.me/submissions/b1e4804e-ca0d-4871-a193-150228cf27d1

import Mathlib
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Theorems.hex_c0.hex_05.Thm_P2M_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc__map_6b8bf643cddf
import Theorems.hex_f1.hex_0a.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xsp_mem_transport
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_dc.hex_db.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_castSucc
import Theorems.hex_f3.hex_9f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_K_loc
import Theorems.hex_20.hex_c0.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_Mfix_le_U
import Theorems.hex_48.hex_9d.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_Mfix_map_loc
import Theorems.hex_6a.hex_d7.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_XLam_le
import Theorems.hex_da.hex_4a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_core
import Theorems.hex_7f.hex_24.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_frameAct_mem
import Theorems.hex_37.hex_43.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_frame_loc
import Theorems.hex_3e.hex_9d.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_gen_mem
import Theorems.hex_4e.hex_5e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_le_locP
import Theorems.hex_3d.hex_81.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_locP_sub_E
import Theorems.hex_9b.hex_25.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_loc_X
import Theorems.hex_2c.hex_31.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_mem_K
import Theorems.hex_2a.hex_47.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_nlam_sub_X
import Theorems.hex_fa.hex_5c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_sat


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
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {F : LFlag S r T} {x y : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
  {ξ ξ' : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (hFl : IsLift Λ F) (hFc : IsFixedConv Λ g F)
    (hxl : IsLift Λ x) (hxc : IsFixedConv Λ g x) (hyc : IsFixedConv Λ g y) (hn : n ∈ NLam Λ F)
    (hm : m ∈ NLam Λ x) (hfr : ∀ a, frame y a = n (m (frame x a))) (hξ : AdmWit Λ g F x ξ)
    (hξ' : AdmWit Λ g F y ξ') (hP : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin (r + 1)) :
    (haveI := P.isPrime; n (gpGen g F x ξ b) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal
      (gpMfix Λ F ⊔ Submodule.span (𝓞 E) (Set.range (gpGen g F y ξ')))) := by
  haveI := P.isPrime
  set N := Submodule.span (𝓞 E) (Set.range (gpGen g F y ξ')) with hNdef
  by_cases hg : (g : E) = 0
  · unfold gpGen
    rw [hg, inv_zero, zero_smul, map_zero]
    exact zero_mem _
  have hNΛ : N ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal Λ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact gp_gen_mem P g hξ' hP a
  have hdec : ∀ a, frame y a = frameAct (frame F) ξ' a + (g : E) • gpGen g F y ξ' a := by
    intro a
    unfold gpGen
    rw [smul_smul, mul_inv_cancel₀ hg, one_smul]
    abel
  have hH : n (frame x b) - frame y b ∈ gpK P.asIdeal (gpMfix Λ F) N (g : E) := by
    have hX : n (m (frame x b) - frame x b) ∈ Xsp y := by
      have hfr' : ∀ a, frame y a = (m.trans n) (frame x a) := fun a => hfr a
      rw [Xsp_mem_transport hfr', LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      exact nlam_maps_X (nlam_inv hm) _ (gp_nlam_sub_X hm b)
    have hd : n (m (frame x b) - frame x b) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ y) :=
      gp_loc_X _ (gp_locΛ_map _ hn.1 (sub_mem (gp_locΛ_map _ hm.1 (gp_frame_loc P g hxl hxc hP b))
        (gp_frame_loc P g hxl hxc hP b))) hX
    have hle := gp_XLam_le P g hyc hP (gpK P.asIdeal (gpMfix Λ F) N (g : E))
      (fun s hs k hk => gp_K_loc _ hs hk) (fun a => by
        rw [← frame_castSucc y a]
        exact (gp_mem_K _).2 ⟨frameAct (frame F) ξ' _, gp_frameAct_mem P g hFl hFc hP ξ' _,
          gpGen g F y ξ' _, gp_le_locP _ _ (Submodule.subset_span ⟨_, rfl⟩), hdec _⟩)
    have h1 := neg_mem (hle hd)
    rw [map_sub, ← hfr b, neg_sub] at h1
    exact h1
  exact gp_core P.asIdeal (M := gpMfix Λ F) (Λ := Λ) (N := N) (U := gpU F) (c := (g : E))
    (gp_sat _ F hFl hFc.2) (gp_Mfix_le_U F hFl) hNΛ (t := n (frame x b))
    (s := n (frameAct (frame F) ξ b)) (t' := frame y b) (s' := frameAct (frame F) ξ' b)
    (v := n (gpGen g F x ξ b)) (w := gpGen g F y ξ' b) (by unfold gpGen; rw [map_smul, map_sub]) (gp_locΛ_map _ hn.1 (gp_gen_mem P g hξ hP b))
    (gp_locP_sub_E _ (gp_Mfix_le_U F hFl) (gp_Mfix_map_loc _ hFl hn (gp_frameAct_mem P g hFl hFc hP ξ b)))
    (gp_frameAct_mem P g hFl hFc hP ξ' b) rfl (Submodule.subset_span ⟨b, rfl⟩) hH
end PI.TermAttrConst.UnitaryGroupMassFormula
