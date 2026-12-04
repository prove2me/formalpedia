-- Prove2me | solution 2 for GlobalTheory.Ker.DCos.conj_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:44.696156+00:00
-- url     : https://prove2.me/submissions/93083447-150e-4a8a-ac02-662a71889925

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Theorems.hex_b5.hex_e4.Thm_GlobalTheory_Ker_DCos_tmul_mem
import Theorems.hex_dc.hex_52.Thm_GlobalTheory_Ker_DCos_map_mem_latHat
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL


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
theorem _root_.solution [NumberField E] (σ : E →ₐ[F] E) {u : Fin k → Af F ⊗[F] E}
    (hu : u ∈ latHat F E (stdL E k : Set (Fin k → E))) :
    (fun i => sigR (Af F) σ (u i)) ∈ latHat F E (stdL E k : Set (Fin k → E)) := by
  refine map_mem_latHat ((sigR (Af F) σ).toAddMonoidHom.compLeft _) (fun b hb x hx => ?_) hu
  have hx' : (fun i => σ (x i)) ∈ stdL E k := by
    rw [SetLike.mem_coe] at hx
    rw [SW.Base.mem_stdL] at hx ⊢
    exact fun a => (hx a).map (σ : E →+* E).toIntAlgHom
  exact tmul_mem hb hx'
end GlobalTheory.Ker.DCos
