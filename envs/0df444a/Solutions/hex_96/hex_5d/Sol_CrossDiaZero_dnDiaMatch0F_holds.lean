-- Prove2me | solution 1 for CrossDiaZero.dnDiaMatch0F_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:58.81052+00:00
-- url     : https://prove2.me/submissions/30c9f9f4-1a18-4f13-98b9-0684fbcffa94

import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
import Definitions.hex_d7.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Development
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Theorems.hex_f1.hex_6c.Thm_CrossDiaZero_dn_match_one
import Theorems.hex_c9.hex_bd.Thm_CrossDiaZero_dniEquiv_te
import Theorems.hex_03.hex_77.Thm_CrossDiaZero_dni_exists_one
import Theorems.hex_8f.hex_09.Thm_CrossDiaZero_dualSigma_apply
import Theorems.hex_10.hex_7a.Thm_CrossDiaZero_pr_congr
import Theorems.hex_6e.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_class_function
import Theorems.hex_cd.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_lattice_transport
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
namespace CrossDiaZero
theorem _root_.solution (T : Forms0 D u) : DnDiaMatch0F T := by
  intro v v' hvv a k hk δ hδ c γd hγd κd hrel
  obtain ⟨hLc, hLd⟩ := diamond_lattice_transport T v' k δ hδ c ((D.fm u).dil 0 v' a c) γd hγd κd hrel
  obtain ⟨z, hz⟩ := dni_exists_one T v c
  have e : (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1) = z.1 := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hz2 : ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1 ∈ Ld D u 0 (Nat.zero_le _) ((D.fm u).dil 0 v' a c) :=
    dni_mem_of _ (dni_inv_eq γd hLd) z.2
  have hz2' : (D.fm u).fv 0 v ((D.fm u).dil 0 v' a c) (T.lv0.pr v ((D.fm u).dil 0 v' a c) ⟨_, hz2⟩) = 1 :=
    (diamond_class_function T v v' hvv k δ hδ c ((D.fm u).dil 0 v' a c) γd κd hrel z.1 z.2 hz2).trans hz
  have hgz : (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (⟨_, hz2⟩ : ↥(Ld D u 0 (Nat.zero_le _) ((D.fm u).dil 0 v' a c))).1 ∈ Ld D u 0 (Nat.zero_le _) c := by
    show (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1) ∈ _
    rw [e]; exact z.2
  have hgz' : (D.fm u).fv 0 v c (T.lv0.pr v c ⟨_, hgz⟩) = 1 := by
    rw [pr_congr T v c ⟨_, hgz⟩ z e]; exact hz
  have hte := dniEquiv_te T v ((D.fm u).dil 0 v' a c) c γd hLc hLd ⟨_, hz2⟩ hz2' hgz hgz'
  have hne0 : ∀ {c0 : (D.mem u).C.cls 0} (x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c0)),
      x ((D.fm u).te 0 v c0) = 1 → x ≠ 0 := by
    intro c0 x hx h0
    rw [h0, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  choose γ1 η1 κ1 hs1 hr1 hl1 hf1 ht1 using fun x : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) //
    x ((D.fm u).te 0 v c) = 1} => T.down_natural_level_zero v c x.1 (hne0 x.1 x.2)
  choose γ2 η2 κ2 hs2 hr2 hl2 hf2 ht2 using fun x : {x : Module.Dual ((D.mem u).A.Fv v)
    ((D.fm u).lk 0 v ((D.fm u).dil 0 v' a c)) // x ((D.fm u).te 0 v ((D.fm u).dil 0 v' a c)) = 1} =>
    T.down_natural_level_zero v ((D.fm u).dil 0 v' a c) x.1 (hne0 x.1 x.2)
  refine ⟨dualSigma (dniEquiv T v ((D.fm u).dil 0 v' a c) c γd hLc hLd) _ _ hte, η1, η2,
    fun x => ⟨γ1 x, κ1 x, hs1 x, hr1 x, fun h => ?_⟩, fun x => ⟨γ2 x, κ2 x, hs2 x, hr2 x, fun h => ?_⟩, fun x => ?_⟩
  · funext s
    rw [ht1 x h s _ (is_translate_inverse T (γ1 x) s), Units.val_inv_eq_inv_val]
    rfl
  · funext s
    rw [ht2 x h s _ (is_translate_inverse T (γ2 x) s), Units.val_inv_eq_inv_val]
    rfl
  · exact dn_match_one T v v' hvv k δ hδ c _ _ _ γd hγd κd hrel hLc hLd x.1 _
      (fun w => dualSigma_apply _ _ _ hte x w) (γ1 x) (γ2 _) (η1 x) (η2 _) (κ1 x) (κ2 _) (hs1 x) (hs2 _)
      (hr1 x) (hr2 _) (hl1 x) (hl2 _) (hf1 x) (hf2 _)
end CrossDiaZero
