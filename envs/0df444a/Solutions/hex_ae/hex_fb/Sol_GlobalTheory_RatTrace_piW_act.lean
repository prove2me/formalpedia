-- Prove2me | solution 1 for GlobalTheory.RatTrace.piW_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:06:56.100372+00:00
-- url     : https://prove2.me/submissions/63b64c25-7b6b-4f0a-bcc5-b7bc4f4224b6

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_58.hex_d2.Thm_GlobalTheory_RatTrace_act_eq
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FockCompare_comp_incA
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {g : GA D S} {h : GA D T} {a : Matrix (Fin S.rank) (Fin S.rank) D.host.E}
  {b : Matrix (Fin T.rank) (Fin T.rank) D.host.E} (hg : Formalism.L2.Theta.mt S g = a.map (incA D))
  (hh : Formalism.L2.Theta.mt T h⁻¹ = b.map (incA D))
include hg hh
namespace GlobalTheory.RatTrace
theorem _root_.solution (hθ : IsInfFam θ) (x : WO S T) : piW θ T S (actO S T g⁻¹ h⁻¹ x) =
    actR S T (fun τ => a.map (tauE D τ)) (fun τ => b.map (tauE D τ)) (piW θ T S x) := by
  funext τ
  have hi : ∀ {n : ℕ} (m : Matrix (Fin n) (Fin n) D.host.E),
      (m.map (incA D)).map ((θ τ).comp (infPart D)) = m.map (tauE D τ) := fun m => by
    funext i j
    exact comp_incA hθ τ _
  rw [act_eq hg hh]
  show (HMul.hMul (HMul.hMul (b.map (incA D)) (x : Matrix (Fin T.rank) (Fin S.rank) (AE D))) (a.map (incA D))).map
      ((θ τ).comp (infPart D)) =
    HMul.hMul (HMul.hMul (b.map (tauE D τ)) (x.map ((θ τ).comp (infPart D)))) (a.map (tauE D τ))
  rw [Matrix.map_mul, Matrix.map_mul, hi, hi]
end GlobalTheory.RatTrace
