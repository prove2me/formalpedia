-- Prove2me | solution 2 for GlobalTheory.LowRow.adelC_of_innerProductFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:16.788605+00:00
-- url     : https://prove2.me/submissions/dae19a84-8874-40b9-95e8-c6aa5c7512cf

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_90.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelCOfInnerProductFormula
import Theorems.hex_8a.hex_8c.Thm_GlobalTheory_LowRow_exists_isLift_lowC
import Theorems.hex_82.hex_d2.Thm_GlobalTheory_LowRow_form_key_lowC
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_LowRow_scalar_of_form_key_lowC
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LowRow
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.LowRow
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) :
    LiftIsCuspC R F → SourceLevelLawC R F → InnerProductFormulaC R F → FockCoefficientC R F → DeltaNorm D →
      FiniteZetaC R F → LevelIndexNormC R F → MassLower D → FormalDegreeUpperC R F → AdelC R F := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 hR i b hb t ht σ s hσ P hP cμ cη m hm ω hω BW hBW f₀ f hf hpt c hc io hio ν 𝓕 hν I _ y hy
    HV hV
  have hd : IsLiftDataC R F i t σ s P cμ cη m ω BW f₀ f c io := ⟨hR, ht, hσ, hP, hm, hω, hBW, hf, hpt, hc, hio⟩
  exact ⟨exists_isLift_lowC hd hν HV hV h1, fun th hth =>
    scalar_of_form_key_lowC hd hν h3 h4 h5 h6 h7 h8 h9 hb th fun {_ _} hμ {_} hFr {_} hmR v hv U₁ U₂ {_} _ b =>
      form_key_lowC hd hν HV hV hy h2 h3 th hth v hv U₁ U₂ b hμ hFr hmR⟩
end GlobalTheory.LowRow
