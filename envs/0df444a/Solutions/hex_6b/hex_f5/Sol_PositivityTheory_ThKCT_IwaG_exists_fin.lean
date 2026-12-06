-- Prove2me | solution 1 for PositivityTheory.ThKCT.IwaG.exists_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:15.359641+00:00
-- url     : https://prove2.me/submissions/e5325caf-88a5-41a7-9990-90ca2a931627

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_5e.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaGlob
import Theorems.hex_ea.hex_37.Thm_GlobalTheory_ThK_Dbl_Euler_at_iff
import Theorems.hex_8c.hex_2f.Thm_GlobalTheory_ThK_Dbl_Euler_int_mul_ne
import Theorems.hex_06.hex_e9.Thm_GlobalTheory_ThK_Dbl_Euler_int_prj
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_ThK_Dbl_Euler_mem_loc
import Theorems.hex_34.hex_10.Thm_GlobalTheory_ThK_Dbl_Euler_prj_mem
import Theorems.hex_a9.hex_44.Thm_P2M_PositivityTheory_ThKCT_IwaG_map_one__25f011610a21
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_09.hex_dd.Thm_PositivityTheory_ThKCT_Fr_mat_one
import Theorems.hex_97.hex_8b.Thm_PositivityTheory_ThKCT_IwaG_int_of_KAt
import Theorems.hex_0c.hex_4e.Thm_PositivityTheory_ThKCT_IwaG_piInf_loc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Cut
variable {S R k : Type} [CommRing S] [CommRing R] [Algebra S R] [Fintype k] [DecidableEq k] {e : S}
end Cut
end GlobalTheory.ThK.Dbl.Euler
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Cut
variable {S R k : Type} [CommRing S] [CommRing R] [Algebra S R] [Fintype k] [DecidableEq k] {e : S}
end Cut
end GlobalTheory.ThK.Dbl.Euler
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open PositivityTheory.ThKG.Tow.Levi (hf hf_apply hf_mulVec iso_of_hf exists_move piInf_incl piInf_cA iso_map_piInf exists_lift exists_inf ad_ext)
open PositivityTheory.ThK (latW KAt)
open PositivityTheory.ThKCT.IwaG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n r s : ℕ} {X : Spc F E n} {x : Fin n → E} {v : Pl F}
theorem solution (B : Base F E) (hl : LocIwa σ X x) (S : Finset (Pl F)) :
    ∀ g : UA σ X.J, (∀ v ∉ S, IntAt v g) → ∃ (p : UA σ X.J) (t : (AE F E)ˣ), mat p *ᵥ incV F x = t.1 • incV F x ∧
      (∀ w, (mat p⁻¹).map (piInf (B.emb w)) = 1) ∧ ∀ v, IntAt v (p⁻¹ * g) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun g h => ⟨1, 1, by simp [mat_one], fun w => map_one' _, fun v => by simpa using h v (by simp)⟩
  | insert v S hv ih =>
    intro g h
    have hg : prj v g ∈ UAt σ X (evFin F v) := at_iff.2 (cut_eq.1 (congrArg mat (mem_loc.1 (prj_mem g))))
    obtain ⟨p, hp, k, hk, t, ht, e⟩ := hl v _ hg
    have hp' : p⁻¹ ∈ locGrp σ X v := inv_mem (Subgroup.subset_closure hp)
    obtain ⟨q, t', h1, h2, h3⟩ := ih (p⁻¹ * g) fun u hu => by
      by_cases c : u = v
      · subst c
        rw [← int_prj, map_mul, mem_loc.1 hp', e, inv_mul_cancel_left]
        exact int_of_KAt hk
      · exact (int_mul_ne c hp' g).2 (h u (by simp [c, hu]))
    refine ⟨p * q, t' * t, ?_, fun w => ?_, fun u => by rw [mul_inv_rev, mul_assoc]; exact h3 u⟩
    · rw [mat_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ht, smul_smul, Units.val_mul]
    · rw [mul_inv_rev, mat_mul, Matrix.map_mul, h2, piInf_loc (at_iff.2 (cut_eq.1 (congrArg mat (mem_loc.1 hp')))), mul_one]
