-- Prove2me | solution 1 for GlobalTheory.Unf.FB.splitLine_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:21:39.135677+00:00
-- url     : https://prove2.me/submissions/ed1856a7-a66d-48b3-95f2-896dd230cb5d

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFundamentalDomainEqIteratedDecomp
import Definitions.hex_11.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergIntegralFourierBesselBasePointEqPairin
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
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
    (h1 : ∀ i : Fin L.rank, i = i₀) (h0 : ζ i₀ ≠ 0) {b : Mx D (σ + 1) n} (hb : b ∈ ratMx D (σ + 1) n) :
    splitLine L ζ i₀ h1 h0 b ∈ (ratMx D σ n).prod (ratMx D L.rank n) := by
  obtain ⟨g, rfl⟩ := hb
  refine ⟨⟨Matrix.of fun i j => g (Fin.castSucc i) j, rfl⟩, ?_⟩
  change zEll L (σ + 1) ζ ⬝ rat g ∈ ratMx D L.rank n
  refine ratMx_mul ⟨vecMulVec ζ (fun i : Fin (σ + 1) => if i.1 + 1 = σ + 1 then (1 : D.host.E) else 0), ?_⟩ (rat_mem _)
  refine Matrix.ext fun k i => ?_
  change incA D (ζ k * (if i.1 + 1 = σ + 1 then (1 : D.host.E) else 0)) =
    incA D (ζ k) * (if i.1 + 1 = σ + 1 then (1 : AE D) else 0)
  split_ifs
  · rw [mul_one, mul_one]
  · rw [mul_zero, mul_zero, map_zero]
end GlobalTheory.Unf.FB
