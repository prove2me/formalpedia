-- Prove2me | solution 1 for GlobalTheory.CovTop.Model.latOver_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:41.742502+00:00
-- url     : https://prove2.me/submissions/61d09d3b-105d-4367-8eed-81826d0dba54

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Core D} {j : ℕ} {Y : Deep T j} {e e' : ℕ} {o o' : ℝ}
namespace GlobalTheory.CovTop.Model
theorem _root_.solution (G : WTZ D.host.E) {B B' : Set (T.R j)} (h : B ⊆ B') : Y.latOver G B ≤ Y.latOver G B' :=
  fun x hx => by
    have h2 : (x : Rul Y.d.Xo₂ Y.d.c₂) ∈ Submodule.span Y.d.c₂.F {g | ∃ f ∈ B, Y.Pull f g} := hx.2
    have h3 : {g | ∃ f ∈ B, Y.Pull f g} ⊆ {g | ∃ f ∈ B', Y.Pull f g} := by
      rintro _ ⟨f, hf, hp⟩; exact ⟨f, h hf, hp⟩
    exact ⟨hx.1, Submodule.span_mono h3 h2⟩
end GlobalTheory.CovTop.Model
