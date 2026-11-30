-- Prove2me | solution 1 for LocMassOrdND.into_of_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:50:54.558604+00:00
-- url     : https://prove2.me/submissions/684371d3-71b5-4dfb-b0a0-9948e8235bd1

import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdND
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter LocMassOrdLat LocMassOrdKv
open scoped TensorProduct Pointwise
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
namespace LocMassOrdND
theorem _root_.solution (Λ : Set (Fin n → E)) {m : ℕ} (g : Fin m → Fin n → Fv F v ⊗[F] E)
    (hg : Submodule.span (v.adicCompletionIntegers F) (Set.range g) = latLoc (E := E) v Λ)
    (x : HA (Fv F v) σ J)
    (hx : ∀ a, ((HA.mat (Fv F v) σ J x : GL (Fin n) (Fv F v ⊗[F] E)) :
      Matrix (Fin n) (Fin n) _) *ᵥ g a ∈ latLoc (E := E) v Λ) :
    x ∈ Into σ J v Λ := by
  intro z hz
  rw [← hg] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact hx a
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add y w _ _ h1 h2 =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h1 h2
  | smul c y _ h =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c h
end LocMassOrdND
