-- Prove2me | solution 1 for GlobalTheory.LevelForms.levelW_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:37.251895+00:00
-- url     : https://prove2.me/submissions/bf137fdd-475f-401c-9bc3-a3c1e3be427c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Theorems.hex_ec.hex_69.Thm_GlobalTheory_LevelForms_mem_span_good_iff
import Theorems.hex_6e.hex_00.Thm_GlobalTheory_LevelForms_ws_eq_span
import Theorems.hex_ed.hex_a6.Thm_GlobalTheory_LevelForms_mem_wat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.LevelForms
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.LevelForms
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) (hU : R.LUnif) (hW : R.models_HW)
    (h1 : ∀ i, (R.FW i).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ (R.FW i).eOp (fun g => (idemOf A.X).coeff g) =
      (R.FW i).eOp (fun g => (idemOf A.X).coeff g))
    (h2 : ∀ i g, (R.FW i).eOp (fun g => (idemOf A.X).coeff g) ∘ₗ (R.FW i).ρ g =
      (R.FW i).ρ g ∘ₗ (R.FW i).eOp (fun g => (idemOf A.X).coeff g)) : R.LLevelW F := by
  intro b i σ
  ext x
  rw [ws_eq_span, Submodule.mem_comap, mem_wat_iff R F hU hW]
  exact mem_span_good_iff (R.FW i) σ (R.HW i σ).e (hW i σ).1
    (fun g => postOn _ (actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g))) (hU i σ).2.1 (hU i σ).2.2 _ (h1 i) (h2 i) _ _ x
end GlobalTheory.LevelForms
