-- Prove2me | solution 1 for GlobalTheory.TiedUnif.lUnif_of_rhoGeo_equivAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:54.219574+00:00
-- url     : https://prove2.me/submissions/e60e067d-b4ad-4f0d-bfc3-056759dac631

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_70.hex_67.Thm_Formalism_IndefR_FWT_good_resC
import Theorems.hex_b7.hex_71.Thm_GlobalTheory_TiedUnif_indep_span_of_tie
import Theorems.hex_f5.hex_67.Thm_GlobalTheory_TiedUnif_rhoIs_of_eqAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}
variable {F : Face D A}
theorem solution (t : FWTie T R κ v₀) (hM : R.IsModels) (hG : R.IsGrp F) (hb : BarTie t) (hr : RhoGeo t O)
    (ha : EquivAll T R κ O) (hx : EquivConstExist T R κ O) (hu : JUnif T R κ v₀) : R.LUnif := by
  exact fun i σ =>
  ⟨(indep_span_of_tie t hM.HW hb hu i σ).1, (indep_span_of_tie t hM.HW hb hu i σ).2,
    rhoIs_of_eqAt t hM.HW hM.gW hG.chiW hb hr hu i σ (fun h hV => ha i _ h hV (hx i _ h hV))
      fun h hV => ha i _ (good_resC T h) hV (hx i _ (good_resC T h) hV)⟩
