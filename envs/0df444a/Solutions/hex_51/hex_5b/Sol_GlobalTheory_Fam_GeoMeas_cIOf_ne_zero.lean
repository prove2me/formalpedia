-- Prove2me | solution 1 for GlobalTheory.Fam.GeoMeas.cIOf_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:49:42.798752+00:00
-- url     : https://prove2.me/submissions/b27dae62-0a57-46c2-a6cc-8f3050a83888

import Mathlib
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks]
  [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (P : LevelP R.Pg D.R.r ℂ) (u : D.what₂.Word) (g : _root_.GlobalTheory.Fam.Geo D)
attribute [instance] ColCh.fin
variable {R g}
namespace GlobalTheory.Fam
namespace GeoMeas
theorem _root_.solution (h : GeoMeas R g) (t : T) (j : ℕ) (hj : j < D.R.m) : cIOf R P g t j ≠ 0 := by
  have hv : volLev R g t j ≠ 0 := fun h0 => by
    rcases Nat.lt_or_ge (j + 1) D.R.m with h1 | h1
    · have := (g.vol (j + 1)).haar
      refine NeZero.ne (g.vol (j + 1)).μ ?_
      rw [h.vol t j h1, h0, mul_zero, ENNReal.ofReal_zero, zero_smul]
    · have := g.volT.haar
      refine NeZero.ne g.volT.μ ?_
      rw [h.volT t, show D.R.m - 1 = j by omega, h0, mul_zero, ENNReal.ofReal_zero, zero_smul]
  have hf : ∀ PP : R.Pg, Finite (kP PP.1) := fun PP => Ideal.finiteQuotientOfFreeOfNeBot _ PP.1.ne_bot
  have hc : Nat.card P.H ≠ 0 := Nat.card_pos.ne'
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hc) (Complex.ofReal_ne_zero.2 (h.κ _).ne')) (Complex.ofReal_ne_zero.2 hv)
end GeoMeas
end GlobalTheory.Fam
