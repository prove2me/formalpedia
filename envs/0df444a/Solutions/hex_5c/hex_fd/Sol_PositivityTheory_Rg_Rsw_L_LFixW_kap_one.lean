-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.kap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:50.103776+00:00
-- url     : https://prove2.me/submissions/a88f20e9-4f3d-49bd-8895-a87bc488a991

import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Theorems.hex_2f.hex_7b.Thm_PositivityTheory_Rg_Rsw_L_LFixW_adj_intS
import Theorems.hex_17.hex_2b.Thm_PositivityTheory_Rg_Rsw_L_LFixW_adj_offS
import Theorems.hex_23.hex_a2.Thm_PositivityTheory_Rg_Rsw_L_LFixW_exists_rat_int
import Theorems.hex_4f.hex_ac.Thm_PositivityTheory_Rg_Rsw_L_LFixW_intOff_iff
import Theorems.hex_0a.hex_91.Thm_PositivityTheory_Rg_Rsw_L_LFixW_intS_mul__0a917c
import Theorems.hex_44.hex_d3.Thm_PositivityTheory_Rg_Rsw_L_LFixW_offS_mul_left
import Theorems.hex_14.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LFixW_offS_mul_right
import Theorems.hex_6f.hex_2c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_offS_trace
import Theorems.hex_21.hex_71.Thm_PositivityTheory_Rg_Rsw_L_LFixW_psi_off


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7} {S : Finset (Pl D)} {e : AE D} {a b : ℕ}
variable {r : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {Q : Matrix (Fin r) (Fin r) D.host.E}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (Q : Matrix (Fin r) (Fin r) D.host.E) (hψ : IsCharAF D.host.F ψ) :
    ∃ S₀ : Finset (Pl D), ∀ S, S₀ ⊆ S → ∀ (n : ℕ) (x z : Mx D r n), IntOff S x → OffM S z →
      kap ψ Q x z = 1 ∧ kap ψ Q z x = 1 := by
  classical
  obtain ⟨S₁, hS₁⟩ := exists_rat_int Q
  obtain ⟨S₂, hS₂⟩ := psi_off hψ
  refine ⟨S₁ ∪ S₂, fun S hS n x z hx hz => ⟨?_, ?_⟩⟩
  · have hQ := hS₁ S (fun v h => hS (Finset.mem_union_left _ h))
    have hx' := (intOff_iff x).1 hx
    refine (hS₂ S (fun v h => hS (Finset.mem_union_right _ h)) _ (offS_trace ?_)).1
    exact offS_mul_left (adj_intS hx') (offS_mul_left hQ hz)
  · have hQ := hS₁ S (fun v h => hS (Finset.mem_union_left _ h))
    have hx' := (intOff_iff x).1 hx
    refine (hS₂ S (fun v h => hS (Finset.mem_union_right _ h)) _ (offS_trace ?_)).1
    exact offS_mul_right (adj_offS hz) (intS_mul hQ hx')
end PositivityTheory.Rg.Rsw.L.LFixW
