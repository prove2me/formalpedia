-- Prove2me | solution 1 for GlobalTheory.ColNorms.IndPres.AA_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:45:12.175815+00:00
-- url     : https://prove2.me/submissions/c83f8e16-66bd-4ed5-9444-0f70701c8a99

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Theorems.hex_a5.hex_d6.Thm_GlobalTheory_ColNorms_IndPres_Sm_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
namespace GlobalTheory.ColNorms.IndPres
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (B : Base D cc dl) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) :
    (ambOf s B χ cD).AA.FG := by
  obtain ⟨d, hd, hint⟩ := D.host.AA0.isFractional
  have hd0 : (d : D.host.E) ≠ 0 := by
    have := nonZeroDivisors.ne_zero hd
    exact fun h => this (Subtype.ext h)
  refine Submodule.FG.of_le (Submodule.fg_span_singleton (s.iE.symm (d : D.host.E))⁻¹) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, -, t, ht, rfl⟩
  obtain ⟨u, hu⟩ := hint t ht
  have hu' : (u : D.host.E) = (d : D.host.E) * t := hu
  have hc : IsIntegral ℤ ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E)) :=
    (RingOfIntegers.isIntegral_coe c).map (IsScalarTower.toAlgHom ℤ D.host.K D.host.E)
  have hi : IsIntegral ℤ (s.iE.symm ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * (u : D.host.E))) :=
    (hc.mul (RingOfIntegers.isIntegral_coe u)).map s.iE.symm.toRingHom.toIntAlgHom
  refine Submodule.mem_span_singleton.2 ⟨⟨_, hi⟩, ?_⟩
  change s.iE.symm _ * _ = _
  rw [← map_inv₀, ← map_mul, hu']
  congr 1
  field_simp
end GlobalTheory.ColNorms.IndPres
