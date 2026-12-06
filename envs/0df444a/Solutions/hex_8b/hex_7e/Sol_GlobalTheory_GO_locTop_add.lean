-- Prove2me | solution 1 for GlobalTheory.GO.locTop_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:18.785064+00:00
-- url     : https://prove2.me/submissions/4e5d9f87-5bc6-4864-9397-8292504dc40a

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwChainWtSharpDivDe
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_TopInv_PhiTop_add
import Theorems.hex_f1.hex_e3.Thm_GlobalTheory_TopInv_ftY_add
import Theorems.hex_26.hex_cc.Thm_GlobalTheory_TopInv_intAt_div_pow_le
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_TopStep_atNL_last
import Theorems.hex_5e.hex_d2.Thm_GlobalTheory_TopStep_castAdd_single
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
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.TopStep
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (JetsRatDeg)
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word}
variable {m2 : ℕ}
open Classical
theorem solution (hm : R.m = m2 + 2) (hc : cst.Ok) {P : rowSG Pr sel mu} (hD : P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) {z : HomE X.E (R.N (m2 + 1)) (R.N R.m)} {y' : Sp X.E (R.N (m2 + 1))}
    (hz : ∀ s l, IntAt P.1 (((qOf P.1 : X.E) ^ cst.B)⁻¹ * z (Pi.single s 1) l))
    (hy' : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 1 else cst.M) * y' i)) :
    locTop Ch sel mu cst m2 P (y + z) y' = locTop Ch sel mu cst m2 P y y' := by
  simp only [← div_eq_inv_mul] at hz
  unfold locTop
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
  refine congrArg₂ (· * ·) (GlobalTheory.TopInv.PhiTop_add mu Ch _ m2 hm P.1 _ _ fun s l => ?_)
    (GlobalTheory.TopInv.ftY_add sel mu cst hc P hD _ _ _ (fun s => ?_) hy')
  · obtain ⟨s, rfl⟩ : ∃ t, s = Fin.castAdd _ t := ⟨⟨s.1, by have := s.2; unfold cOf at this; omega⟩, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, castAdd_single, ← pow_one (qOf P.1 : X.E)]
    exact GlobalTheory.TopInv.intAt_div_pow_le (GlobalTheory.TopInv.qOf_ne P.1) hc.B_pos (hz s _)
  · rw [LinearMap.comp_apply, atNL_last]
    exact hz s _
