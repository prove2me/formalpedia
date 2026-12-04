-- Prove2me | solution 1 for GlobalTheory.RationalValues.exists_jV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:16.015104+00:00
-- url     : https://prove2.me/submissions/1c4359e1-2791-4b7f-816c-f0135fa5aa19

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_06.hex_ce.Thm_GlobalTheory_RationalValues_exists_ext_eq
import Theorems.hex_e4.hex_8e.Thm_GlobalTheory_RationalValues_coef_mem
import Theorems.hex_e2.hex_ed.Thm_GlobalTheory_RationalValues_rho_mem
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RationalValues
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
  Formalism.L2.Host Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
set_option maxHeartbeats 1600000
namespace GlobalTheory.RationalValues
theorem _root_.solution (i : Fin D.R.m) (t : T0) {gramR c0R c0L} (hj : R.models_jV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ)
      (fun i τ => Bridge.lamLdef (Vc D i).rank ((i : ℕ) + 1) τ) gramR c0R c0L)
    (x₀ : A.fam.amb.FL i t) (g : Bridge.Gf (Vc D i)) :
    ∃ (k : levJ R i t) (v : VsV D i D.what₂.LL), (R.HV i t).e (jVx R i t x₀) g =
      (((levEnv (Vc D i) (R.βV i) (R.datVt i t)).χ k : ℂˣ) : ℂ) • (c0L i v : (R.cV i).W) := by
  have h0 := congrFun (hj i t x₀) g
  have h1 := coef_mem (hT.coefL i t)
  have h2 := rho_mem (hT.mapL i)
  have h3 := exists_ext_eq (R.B.L i t).pres (c0L i) h1 h2 x₀ g
  exact h3.imp fun k hk => hk.imp fun v hv => h0.trans hv
end GlobalTheory.RationalValues
