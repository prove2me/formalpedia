-- Prove2me | solution 2 for GlobalTheory.Ker.DCos.mul_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:53:39.871577+00:00
-- url     : https://prove2.me/submissions/51bdfea3-805c-4ec7-90fa-230df4945030

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_Ker_DCos_tmul_mem
import Theorems.hex_dc.hex_52.Thm_GlobalTheory_Ker_DCos_map_mem_latHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ}
namespace GlobalTheory.Ker.DCos
theorem _root_.solution {L : Set (Fin k → E)} {a : Af F} (ha : a ∈ intAf F)
    {u : Fin k → Af F ⊗[F] E} (hu : u ∈ latHat F E L) :
    (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * u i) ∈ latHat F E L := by
  refine map_mem_latHat ((AddMonoidHom.mulLeft (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E)).compLeft _)
    (fun b hb x hx => ?_) hu
  have : a * b ∈ intAf F := fun v => by rw [map_mul]; exact mul_mem (ha v) (hb v)
  convert tmul_mem this hx using 1
  funext i
  change (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * b ⊗ₜ[F] x i = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end GlobalTheory.Ker.DCos
