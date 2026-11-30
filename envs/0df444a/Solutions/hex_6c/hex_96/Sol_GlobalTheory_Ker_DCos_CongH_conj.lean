-- Prove2me | solution 1 for GlobalTheory.Ker.DCos.CongH.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:07.531346+00:00
-- url     : https://prove2.me/submissions/330abedc-65fe-4200-9f2e-b6eacc2adc5f

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {R : Type} [CommRing R] {k : ℕ}
namespace GlobalTheory.Ker.DCos
namespace CongH
theorem _root_.solution {H : AddSubgroup (Fin k → R)} {M : ℕ} {m : Matrix (Fin k) (Fin k) R} (c : R →+* R)
    (hc : ∀ z, c (c z) = z) (hH : ∀ u ∈ H, (fun i => c (u i)) ∈ H) (h : CongH H M m) :
    CongH H M (m.map c) := by
  let cV : (Fin k → R) →+ (Fin k → R) := c.toAddMonoidHom.compLeft _
  have cc : ∀ u, cV (cV u) = u := fun u => funext fun _ => hc _
  have cm : ∀ u, cV (m *ᵥ u) = m.map c *ᵥ cV u := fun u => funext fun i => RingHom.map_mulVec c m u i
  have mem : ∀ {u}, u ∈ H → cV u ∈ H := fun {u} hu => hH u hu
  refine ⟨fun u => ⟨fun hu => ?_, ?_⟩, fun u hu => ?_⟩
  · obtain ⟨u₀, h₀, e⟩ := (h.1 _).1 (mem hu)
    exact ⟨cV u₀, mem h₀, by rw [← cm, ← e, cc]⟩
  · rintro ⟨u₀, h₀, rfl⟩
    have := mem ((h.1 _).2 ⟨_, mem h₀, rfl⟩)
    rwa [cm, cc] at this
  · obtain ⟨u', h', e⟩ := h.2 _ (mem hu)
    refine ⟨cV u', mem h', ?_⟩
    have := congrArg cV e
    rwa [map_sub, cm, cc, map_nsmul] at this
end CongH
end GlobalTheory.Ker.DCos
