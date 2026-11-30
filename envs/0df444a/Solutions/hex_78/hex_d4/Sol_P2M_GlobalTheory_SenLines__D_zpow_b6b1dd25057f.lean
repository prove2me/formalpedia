-- Prove2me | solution 1 for P2M_GlobalTheory_SenLines__D_zpow_b6b1dd25057f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:59:42.167801+00:00
-- url     : https://prove2.me/submissions/ad3c9b31-9220-45a4-acff-a6e8a851612c

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_48.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootCoeffRingOfGood
import Definitions.hex_f3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemXSmulOfProjective
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisAddPiSmul
import Definitions.hex_6a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixFrobenius
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Theorems.hex_f4.hex_98.Thm_P2M_GlobalTheory_SenLines_q__eq_a13a631cb91d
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
open GlobalTheory GlobalTheory.SenLines
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (J : O⟦X⟧ →ₐ[O] O⟦X⟧) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)) (i : ZMod n)
namespace GlobalTheory.SenLines
theorem _root_.solution {g : W.Gam} (hJ : QFrame W g J) (s : (O⟦X⟧)ˣ) (hs : W.γ₀ g (J X) = J X * J s)
    (Qu : W.EEˣ) (hQ : (Qu : W.EE) = algebraMap (LetA O n) W.EE (qΔ W)) (j : ℤ) (x : W.DD T) :
    W.γD T g ((Qu ^ j) • x) = (Qu ^ j) • (cst J ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧) : LetA O n) • W.γD T g x := by
  let φ : O⟦X⟧ →* W.EE := ((algebraMap (LetA O n) W.EE).comp (cst J).toRingHom).toMonoidHom
  let ψ : W.EE →* W.EE := (W.γE g).toRingHom.toMonoidHom
  have h1 : Units.map ψ Qu = Qu * Units.map φ s := by
    apply Units.ext
    change W.γE g Qu = Qu * algebraMap (LetA O n) W.EE (cst J s)
    rw [hQ, W.γE_ext, ← map_mul, qΔ_eq W J hJ]
    congr 1
    exact funext fun _ => hs
  have h2 : Units.map ψ (Qu ^ j) = Qu ^ j * Units.map φ (s ^ j) := by
    rw [map_zpow, map_zpow, h1, mul_zpow]
  have h3 : W.γE g ((Qu ^ j : W.EEˣ) : W.EE) = ((Qu ^ j : W.EEˣ) : W.EE) *
      algebraMap (LetA O n) W.EE (cst J ((s ^ j : (O⟦X⟧)ˣ) : O⟦X⟧)) := congrArg Units.val h2
  rw [Units.smul_def, W.γD_smul, h3, mul_smul, algebraMap_smul, Units.smul_def]
end GlobalTheory.SenLines
