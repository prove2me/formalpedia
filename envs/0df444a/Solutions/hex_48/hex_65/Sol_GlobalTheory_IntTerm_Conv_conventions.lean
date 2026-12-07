-- Prove2me | solution 1 for GlobalTheory.IntTerm.Conv.conventions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:40.562487+00:00
-- url     : https://prove2.me/submissions/510b1820-cbd5-43c1-8762-c337259993b9

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_6e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubMemDifferentIdeal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Theorems.hex_1a.hex_3d.Thm_GlobalTheory_IntTerm_Conv_lattice_unimodular
import Theorems.hex_79.hex_8c.Thm_GlobalTheory_IntTerm_Conv_frameOK
import Theorems.hex_80.hex_84.Thm_GlobalTheory_IntTerm_RecTerm_coMat_fl
import Theorems.hex_5f.hex_9b.Thm_GlobalTheory_IntTerm_RecTerm_isLift_fl
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_IntTerm_Transp_adm
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_9f.hex_f6.Thm_P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions IsDedekindDomain
open Formalism.MainNotions.S (FlagG XS ddS FrameOK)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS XLam IsFixedConv FixedHyp)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm GlobalTheory.IntTerm.Conv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace GlobalTheory.IntTerm.Conv
theorem _root_.solution : ∀ (D : D7) (u u' : D.what₂.Word) (t : RecTerm D u u'),
    Formalism.MainNotions.S.Lat.FixedHyp D t.abelian₂ t.fl ∧ Formalism.MainNotions.S.Lat.IsFixedConv t.abelian₂ (Formalism.MainNotions.S.Lat.gS D) t.fl' ∧
      Formalism.MainNotions.S.FrameOK D t.abelian₂ t.fl' ∧ Formalism.MainNotions.S.Lat.XLam t.abelian₂ t.fl = Formalism.MainNotions.S.XS D t.fl.fl := by
  intro D u u' t
  have h1 : FrameOK D t.abelian₂ t.fl := frameOK (by rw [t.coMat_fl]; exact ⟨isFrame_recFrame D u, t.lat_mem.2⟩)
  have h2 : FrameOK D t.abelian₂ t.fl' := frameOK (by rw [t.coMat_fl']; exact t.adm.1)
  have h3 := lattice_unimodular (S := hS D) t.lat_mem.1
  exact ⟨⟨h3.1, h3.2, t.isLift_fl, h1.1⟩, h2.1, h2, h1.2⟩
end GlobalTheory.IntTerm.Conv
