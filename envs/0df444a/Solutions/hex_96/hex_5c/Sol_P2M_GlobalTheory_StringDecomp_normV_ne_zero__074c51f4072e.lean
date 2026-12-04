-- Prove2me | solution 1 for P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:41.630808+00:00
-- url     : https://prove2.me/submissions/fec82b49-b3ce-4b36-b1e6-0f5fe59f2d93

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.StringDecomp
theorem _root_.solution {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) : normV w ≠ 0 := by
  have h := (Ideal.absNorm_eq_zero_iff (I := w.asIdeal)).not.mpr w.ne_bot
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
  exact h
end GlobalTheory.StringDecomp
