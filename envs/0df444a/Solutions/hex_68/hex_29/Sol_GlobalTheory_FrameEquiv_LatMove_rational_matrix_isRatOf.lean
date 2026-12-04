-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.LatMove.rational_matrix_isRatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:33:12.55855+00:00
-- url     : https://prove2.me/submissions/8cf82596-9fed-4855-967a-c13eedbdb21c

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.LatMove
namespace GlobalTheory.FrameEquiv.LatMove
theorem _root_.solution {D : D7} (V : HSp D) (δ : GA D V) (hδ : δ ∈ GQ V) (τ : D.host.E →+* ℂ)
    (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (hθ : Formalism.MainNotions.StandardLattice.IsInfEmb τ θ)
    (δ₁ : GL (Fin V.rank) D.host.E) (h₁ : archM V θ δ = δ₁.1.map τ) : GlobalTheory.Ker.IsRatOf V δ₁ δ := by
  obtain ⟨δ₀, -, he⟩ := hδ
  have he' : ∀ i j, (matHom V δ).1 i j = (1 : AF D.host.F) ⊗ₜ δ₀.1 i j := fun i j =>
    (congrArg (fun x : GL (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E) => x.1 i j) he).symm
  ext i j
  have h₀ : archM V θ δ i j = τ (δ₀.1 i j) := by
    change θ (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E) ((matHom V δ).1 i j)) = _
    rw [he', Algebra.TensorProduct.map_tmul, map_one]
    exact hθ.1 _
  have e : δ₀.1 i j = δ₁.1 i j := τ.injective (by rw [← h₀, h₁]; rfl)
  exact (he' i j).trans (congrArg (fun x => (1 : AF D.host.F) ⊗ₜ[D.host.F] x) e)
end GlobalTheory.FrameEquiv.LatMove
