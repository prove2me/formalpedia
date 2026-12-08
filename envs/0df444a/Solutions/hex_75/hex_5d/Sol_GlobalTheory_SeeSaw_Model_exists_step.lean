-- Prove2me | solution 1 for GlobalTheory.SeeSaw.Model.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:25:13.481873+00:00
-- url     : https://prove2.me/submissions/9003ddf5-f9f4-4353-b11d-dd8eaf763832

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOMemFinSub
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_dd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthDec
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSpacesIsometricOfRankSignature
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerIsChain
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDatOfTower
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_99.hex_8d.Thm_GlobalTheory_GridWeil_exists_weil
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_HalfPeriodTheta_even_im_hermitian_sub
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_3d.hex_41.Thm_GlobalTheory_Unf_Inhab_even_im_hermitian_sub
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_Unf_Inhab_exists_weil
import Theorems.hex_34.hex_55.Thm_GlobalTheory_Unf_Inhab_nonempty_volM
import Theorems.hex_21.hex_fc.Thm_GlobalTheory_Unf_Inhab_nonempty_volU
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_VacuumMove_even_im_hermitian_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Model
variable {D : D7}
open GlobalTheory.ChainOnto (Com PiLocalization₂)
namespace GlobalTheory.SeeSaw.Model
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {V V₀ W W₀ : HSp D} {a b : ℕ} (dV : HypDec V V₀ a) (dW : HypDec W W₀ b) (ρ σ : ℕ)
    {χV χW : (AE D)ˣ →* Circle} {om : Om V W} (h : IsWeilDatumO ψ V W χV χW om) (vW : Vol W) :
    ∃ s : GlobalTheory.Unf.Step ψ V V₀ W W₀ ρ σ, s.om = om ∧ s.vW.μ = vW.μ ∧ s.vW.𝓕 = vW.𝓕 := by
  obtain ⟨om₀, h₀⟩ := GlobalTheory.Unf.Inhab.exists_weil h.std V₀ W₀ h.hecS h.hecT (resEta_parity h.resS (GlobalTheory.Unf.Inhab.even_im_hermitian_sub dV))
    (resEta_parity h.resT (GlobalTheory.Unf.Inhab.even_im_hermitian_sub dW))
  exact ⟨⟨χV, χW, om, om₀, h, h₀, vW, (GlobalTheory.Unf.Inhab.nonempty_volM D _ _).some, (GlobalTheory.Unf.Inhab.nonempty_volM D _ _).some,
    (GlobalTheory.Unf.Inhab.nonempty_volU D _).some⟩, rfl, rfl, rfl⟩
end GlobalTheory.SeeSaw.Model
