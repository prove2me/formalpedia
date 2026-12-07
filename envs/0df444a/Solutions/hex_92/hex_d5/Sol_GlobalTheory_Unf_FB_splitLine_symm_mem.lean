-- Prove2me | solution 1 for GlobalTheory.Unf.FB.splitLine_symm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:21:41.169377+00:00
-- url     : https://prove2.me/submissions/c17c4522-9413-458e-9bfd-d0f4ccf741b5

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFundamentalDomainEqIteratedDecomp
import Definitions.hex_11.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergIntegralFourierBesselBasePointEqPairin
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB
variable {D : D7}
namespace GlobalTheory.Unf.FB
theorem _root_.solution {σ n : ℕ} (L : HSp D) (ζ : Fin L.rank → D.host.E) (i₀ : Fin L.rank)
    (h1 : ∀ i : Fin L.rank, i = i₀) (h0 : ζ i₀ ≠ 0) {p : Mx D σ n × Mx D L.rank n}
    (hp : p ∈ (ratMx D σ n).prod (ratMx D L.rank n)) :
    (splitLine L ζ i₀ h1 h0).symm p ∈ ratMx D (σ + 1) n := by
  obtain ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := hp
  refine ⟨Matrix.of fun i j => Fin.lastCases ((ζ i₀)⁻¹ * g₂ i₀ j) (fun i => g₁ i j) i, ?_⟩
  refine Matrix.ext fun i j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · change incA D (Fin.lastCases (motive := fun _ => D.host.E) ((ζ i₀)⁻¹ * g₂ i₀ j) (fun i => g₁ i j) (Fin.last σ)) =
      Fin.lastCases (motive := fun _ => AE D) (incA D (ζ i₀)⁻¹ * p.2 i₀ j) (fun i => p.1 i j) (Fin.last σ)
    rw [Fin.lastCases_last, Fin.lastCases_last, map_mul, ← hg₂]; rfl
  · change incA D (Fin.lastCases (motive := fun _ => D.host.E) ((ζ i₀)⁻¹ * g₂ i₀ j) (fun i => g₁ i j) (Fin.castSucc i)) =
      Fin.lastCases (motive := fun _ => AE D) (incA D (ζ i₀)⁻¹ * p.2 i₀ j) (fun i => p.1 i j) (Fin.castSucc i)
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, ← hg₁]; rfl
end GlobalTheory.Unf.FB
