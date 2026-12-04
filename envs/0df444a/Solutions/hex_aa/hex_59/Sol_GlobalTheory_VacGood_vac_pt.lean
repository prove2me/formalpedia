-- Prove2me | solution 1 for GlobalTheory.VacGood.vac_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:22.355507+00:00
-- url     : https://prove2.me/submissions/048dd297-1724-4550-839b-b0431f537a42

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevelStatement
import Definitions.hex_33.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOperatorFixThetaDatumAwaySplitPlacesStatement
import Definitions.hex_92.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOrientedFiniteFixesFockPolynomialVectoStatement
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Theorems.hex_e5.hex_c8.Thm_GlobalTheory_VacGood_infPart_latO
import Theorems.hex_5c.hex_94.Thm_GlobalTheory_VacGood_half_absorb
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_2c.hex_48.Thm_GlobalTheory_T_heisenbergOperator_fix_thetaDatum_away_splitPlaces
import Theorems.hex_86.hex_b5.Thm_GlobalTheory_T_heisenbergOriented_finite_fixes_fockPolynomialVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacGood
variable {D : D7}
namespace GlobalTheory.VacGood
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hθ : IsInfFam θ) {S T : HSp D} {P : Pl D.host.E}
    {f₀ Φ f : WO S T → ℂ} {E1 : AE D} {Λ : AddSubgroup (WO S T)}
    {sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
    {BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
    (hv : IsVacAt ψ S T P f₀) (ht : IsThetaAt ψ (symplO S T) (heisO ψ S T) E1 Λ 1 f₀ Φ f)
    (hE : ∀ e' f', IsPrimeIdem P e' f' → ∀ x : AE D, f' * x = x → E1 * x = 0 ∧ cA D E1 * x = 0)
    (hth : ∀ φ, IsThetaFunO ψ S T (pureTensorO ψ θ S T sS sT BS BT f φ)) :
    ∀ φ, IsVacAt ψ S T P (pureTensorO ψ θ S T sS sT BS BT f φ) := by
  intro φ
  refine ⟨hth φ, fun e' f' hP u hu hh => ?_⟩
  refine GlobalTheory.T.heisenbergOriented_finite_fixes_fockPolynomialVectors ψ θ S T hθ sS sT BS BT f hth u (infPart_latO hu) ?_ φ
  exact GlobalTheory.T.heisenbergOperator_fix_thetaDatum_away_splitPlaces ψ S T E1 Λ 1 f₀ Φ f ht u (fun i j => hE e' f' hP _ (half_absorb S hP hh i j))
    (hv.2 e' f' hP u hu hh)
end GlobalTheory.VacGood
