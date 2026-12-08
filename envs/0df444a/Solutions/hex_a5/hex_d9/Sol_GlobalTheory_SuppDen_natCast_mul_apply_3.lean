-- Prove2me | solution 3 for GlobalTheory.SuppDen.natCast_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:55.885127+00:00
-- url     : https://prove2.me/submissions/a884dac3-c040-4a04-b3f5-8a86308d5661

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_AdeleDenominators_natCast_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.SuppDen
variable {F : Type} [Field F] [NumberField F]
theorem solution (m : ℕ) (a : FiniteAdeleRing (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    ((m : FiniteAdeleRing (𝓞 F) F) * a) v = (m : v.adicCompletion F) * a v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold v.adicCompletion; first | rfl | simp_all | ring | omega | grind | aesop)
